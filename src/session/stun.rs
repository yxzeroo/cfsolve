//! Asks STUN servers how the network sees this machine's UDP sockets, as a browser does when it
//! gathers ICE candidates.

use std::collections::{BTreeMap, BTreeSet};
use std::net::{Ipv4Addr, SocketAddr, SocketAddrV4};
use std::time::{Duration, Instant};

use anyhow::{Context, Result};
use tokio::net::{self, UdpSocket};
use tokio::task::{self, JoinHandle, JoinSet};
use tokio::time;

use crate::browser::Solve;
use crate::http::BrowserClient;
use crate::stage2::probes::ice::{self, Gathered};
use crate::stage2::records::ProbePlan;

/// How long to wait for the servers. Candidates that take longer miss the probe.
const PATIENCE: Duration = Duration::from_millis(700);
/// The delay before a request is sent again.
const RETRY: Duration = Duration::from_millis(250);
/// The magic cookie of RFC 8489.
const COOKIE: [u8; 4] = 0x2112_a442_u32.to_be_bytes();
const HEADER_LENGTH: usize = 20;
const BINDING_REQUEST: [u8; 2] = [0, 1];
const BINDING_SUCCESS: [u8; 2] = [1, 1];
const MAPPED_ADDRESS: u16 = 0x0001;
const XOR_MAPPED_ADDRESS: u16 = 0x0020;

/// The STUN servers the program names for its connection, as `host:port`.
pub(super) fn servers(plan: &ProbePlan) -> Vec<String> {
    let strings = plan.probes().iter().flat_map(|probe| &probe.features);
    let servers: BTreeSet<&str> = strings
        .filter_map(|text| text.strip_prefix("stun:"))
        .collect();
    servers.into_iter().map(str::to_owned).collect()
}

/// The servers programs have named so far.
const USUAL_SERVERS: [&str; 3] = [
    "stun.cloudflare.com:3478",
    "stun.l.google.com:19302",
    "stun1.l.google.com:19302",
];

/// Addresses gathered while the program that asks for them is still on its way.
pub(super) struct StunAhead {
    gathering: JoinHandle<Result<Vec<Gathered>>>,
}

/// Starts to gather addresses from the servers the program will probably name, as many as
/// `solve`'s media connection has host candidates. Returns nothing if it would need none.
///
/// STUN bypasses proxies, so behind one it would report another address than the requests come
/// from.
pub(super) fn gather_ahead(client: &BrowserClient, solve: &Solve) -> Option<StunAhead> {
    let count = ice::hosts(solve.profile.facts.media.as_ref()?);
    if !client.is_direct() || count == 0 {
        return None;
    }
    let servers = USUAL_SERVERS.map(str::to_owned);
    let gathering = task::spawn(async move { gather(&servers, count).await });
    Some(StunAhead { gathering })
}

/// The addresses of `count` sockets as `servers` see them, taken from those gathered `ahead` if
/// they came from the same servers.
pub(super) async fn addresses(
    ahead: Option<StunAhead>,
    servers: &[String],
    count: usize,
) -> Result<Vec<Gathered>> {
    if servers.is_empty() {
        return Ok(Vec::new());
    }
    if let Some(ahead) = ahead
        && servers == USUAL_SERVERS
        && let Ok(gathered) = ahead.gathering.await
    {
        return gathered;
    }
    gather(servers, count).await
}

/// Opens a socket per host candidate and asks `servers` for its address outside the network.
/// Sockets no server answers in time have none, as when a firewall blocks UDP.
async fn gather(servers: &[String], count: usize) -> Result<Vec<Gathered>> {
    let began = Instant::now();
    let mut sockets = Vec::with_capacity(count);
    for _ in 0..count {
        let previous = sockets.last().map(local_port).transpose()?;
        sockets.push(open(previous).await?);
    }
    let deadline = time::Instant::now() + PATIENCE;
    let mut lookups: JoinSet<Option<SocketAddr>> = JoinSet::new();
    for server in servers.iter().cloned() {
        lookups.spawn(async move {
            let mut found = net::lookup_host(server).await.ok()?;
            found.find(SocketAddr::is_ipv4)
        });
    }
    let mut addresses = Vec::new();
    while let Ok(Some(found)) = time::timeout_at(deadline, lookups.join_next()).await {
        addresses.extend(found.ok().flatten());
    }
    let mut asking = JoinSet::new();
    let mut gathered = Vec::with_capacity(count);
    for (index, socket) in sockets.into_iter().enumerate() {
        gathered.push(Gathered {
            port: local_port(&socket)?,
            mapped: None,
        });
        let addresses = addresses.clone();
        asking.spawn(async move {
            // An error, such as an unreachable network, leaves the socket without an address.
            let answered = time::timeout_at(deadline, ask(&socket, &addresses)).await;
            let address = answered.ok()?.ok()?;
            Some((index, (address, began.elapsed())))
        });
    }
    while let Some(answered) = asking.join_next().await {
        if let Some((index, mapped)) = answered.context("a STUN request failed")? {
            gathered[index].mapped = Some(mapped);
        }
    }
    Ok(gathered)
}

/// Opens a socket two ports after `previous`, where Chrome's next socket lands, or anywhere.
async fn open(previous: Option<u16>) -> Result<UdpSocket> {
    if let Some(port) = previous.and_then(|port| port.checked_add(2))
        && let Ok(socket) = UdpSocket::bind((Ipv4Addr::UNSPECIFIED, port)).await
    {
        return Ok(socket);
    }
    UdpSocket::bind((Ipv4Addr::UNSPECIFIED, 0))
        .await
        .context("opening a UDP socket")
}

fn local_port(socket: &UdpSocket) -> Result<u16> {
    Ok(socket
        .local_addr()
        .context("reading a socket's port")?
        .port())
}

/// The address the first of `servers` to answer sees `socket` at.
async fn ask(socket: &UdpSocket, servers: &[SocketAddr]) -> Result<SocketAddrV4> {
    let mut requests = BTreeMap::new();
    for server in servers {
        let mut transaction = [0; 12];
        getrandom::fill(&mut transaction).context("drawing a transaction ID")?;
        requests.insert(*server, request(transaction));
    }
    let mut buffer = [0; 1500];
    loop {
        for (server, request) in &requests {
            socket.send_to(request, server).await?;
        }
        let resend = time::Instant::now() + RETRY;
        while let Ok(received) = time::timeout_at(resend, socket.recv_from(&mut buffer)).await {
            let (length, from) = received?;
            if let Some(request) = requests.get(&from)
                && let Some(address) = mapped_address(request, &buffer[..length])
            {
                return Ok(address);
            }
        }
    }
}

/// A binding request without attributes.
fn request(transaction: [u8; 12]) -> [u8; HEADER_LENGTH] {
    let mut request = [0; HEADER_LENGTH];
    request[..2].copy_from_slice(&BINDING_REQUEST);
    request[4..8].copy_from_slice(&COOKIE);
    request[8..].copy_from_slice(&transaction);
    request
}

/// The IPv4 address `response` reports to `request`'s sender.
fn mapped_address(request: &[u8; HEADER_LENGTH], response: &[u8]) -> Option<SocketAddrV4> {
    let (header, mut attributes) = response.split_at_checked(HEADER_LENGTH)?;
    if header[..2] != BINDING_SUCCESS || header[4..] != request[4..] {
        return None;
    }
    while let Some((head, rest)) = attributes.split_at_checked(4) {
        let kind = u16::from_be_bytes([head[0], head[1]]);
        let length = usize::from(u16::from_be_bytes([head[2], head[3]]));
        let value = rest.get(..length)?;
        // Family 1 is IPv4.
        if let (XOR_MAPPED_ADDRESS | MAPPED_ADDRESS, &[_, 1, high, low, a, b, c, d]) = (kind, value)
        {
            let mask = if kind == XOR_MAPPED_ADDRESS {
                COOKIE
            } else {
                [0; 4]
            };
            let port = u16::from_be_bytes([high ^ mask[0], low ^ mask[1]]);
            let address = [a ^ mask[0], b ^ mask[1], c ^ mask[2], d ^ mask[3]];
            return Some(SocketAddrV4::new(address.into(), port));
        }
        // Attributes are padded to four bytes.
        attributes = rest.get(length.next_multiple_of(4)..)?;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Answers one request with 192.0.2.1:32853, the example address of RFC 5769.
    fn response(request: &[u8]) -> Vec<u8> {
        let mut response = vec![1, 1, 0, 20];
        response.extend(&request[4..HEADER_LENGTH]);
        // An attribute to skip, whose value is padded.
        response.extend([0x80, 0x22, 0, 3, b'a', b'b', b'c', 0]);
        response.extend([0, 0x20, 0, 8, 0, 1, 0xa1, 0x47, 0xe1, 0x12, 0xa6, 0x43]);
        response
    }

    #[test]
    fn reads_the_address_behind_the_cookie() {
        let request = request([7; 12]);
        let expected = "192.0.2.1:32853".parse().unwrap();
        assert_eq!(
            mapped_address(&request, &response(&request)),
            Some(expected)
        );
        let other = super::request([8; 12]);
        assert_eq!(mapped_address(&other, &response(&request)), None);
        assert_eq!(mapped_address(&request, &response(&request)[..30]), None);
    }

    #[tokio::test]
    async fn gathers_an_address_per_socket() {
        let server = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).await.unwrap();
        let address = server.local_addr().unwrap().to_string();
        tokio::spawn(async move {
            let mut buffer = [0; 64];
            loop {
                let (length, from) = server.recv_from(&mut buffer).await.unwrap();
                let answer = response(&buffer[..length]);
                server.send_to(&answer, from).await.unwrap();
            }
        });
        let gathered = gather(&[address], 3).await.unwrap();
        assert_eq!(gathered.len(), 3);
        for socket in &gathered {
            let (mapped, _) = socket.mapped.unwrap();
            assert_eq!(mapped, "192.0.2.1:32853".parse().unwrap());
        }
    }
}
