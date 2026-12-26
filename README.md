# cfsolve

> The update from the archived cfsolve to this version was done entirely by Claude
> Opus 5.6 (xhigh), with zero human work.

cfsolve is a Rust library and command line tool that solves Cloudflare Turnstile
widgets and challenge pages without a headless browser. It returns a Turnstile
token for widgets or a `cf_clearance` cookie for challenge pages.

Turnstile widgets can be solved using the page URL, the sitekey, and optionally the
page's HTML (this should not be required in most cases). Challenge pages require a direct
fetch or the HTML of the page.

This is a fork of [chris124567/cfsolve](https://github.com/chris124567/cfsolve),
updated for Cloudflare's current build and sped up. There is a backup of this repository at
<https://deobf.su/yxzero/cfsolve.git>.

## Browser profiles

cfsolve impersonates a specific browser, described by a profile file. Three are
included:

| Profile | Browser | Status |
| --- | --- | --- |
| `profiles/chrome-159-windows.json` | Chrome 159 on Windows | Works with Cloudflare's build of December 26, 2026 (`17ee31ac63b7`). |
| `profiles/chrome-159-macos.json` | Chrome 159 on macOS (Apple silicon) | Works with the same build. |
| `profiles/safari-26-ios.json` | Safari on iPhone | Out of date: its answers predate this build, so loading it fails with `Error::Config`. It needs a new recording. |

A profile holds the details of the device it was recorded on, such as its
graphics card, fonts, and screen. Sites that use Cloudflare can see that
everyone using the same file has the same device. The Chrome profiles' graphics cards,
screens, processor counts, and memory were changed to common ones after recording. The
time zone is always the one of the computer cfsolve runs on.

Each profile references recorded responses to the challenge's browser checks,
stored as JSON in a directory. Keep each profile with its directory when you
copy. Producing these files requires some manual (or AI) effort though it can
be greatly aided by solving challenges in a real web browser with the proxy
set to the address of a running `capture-proxy`, which records the decoded
payloads sent to Cloudflare. It keeps each widget's session under `sessions/`
and each challenge page's own under `pages/`. Currently only Safari and
Chrome(ium) profile types are supported.

Turn the recordings into a profile's stored answers with the `build_profile`
example. Recordings after `--also` are other sessions on the same device; their
timings and memory use are stored too, so that solves vary as a browser does:

```sh
cargo run --release --example build_profile -- first/capture.json \
  --also second/capture.json third/capture.json > answers.json
```

## Benchmarks

Median time for a whole solve, from starting the program to the token or cookie:

| Page | Before the speedup | Now |
| --- | --- | --- |
| Widget | 6.6 s | **2.6 s** |
| Widget with a checkbox | 8.7 s | **2.9 s** |
| Challenge page, first site | 8.8 s | **3.7 s** |
| Challenge page, second site | not measured | **3.2 s** |

Measured on December 26, 2026, on Windows with a Core i9-13900KF and the Chrome
profile, one solve at a time: five per page before and six now. All 24 of the current
solves succeeded. "Before" is this fork once it worked with the current build, with the
same profile but none of the speed work. Most of the remaining time is spent waiting
for the network, so yours will differ.

## Building

You need the Rust version pinned in `rust-toolchain.toml`, plus CMake, a C/C++
compiler, libclang, and Git (to patch and build BoringSSL).

It builds and solves on Windows and Linux. The code also compiles for Macs with Apple
silicon, but has not been run on one.

```sh
cargo build --release --bin challenge
```

## Command line tool

```sh
./target/release/challenge --page 'https://example.com/login' /tmp/solve \
  --solve --fingerprint profiles/chrome-159-windows.json
```

On success it prints the token (or `cf_clearance=...`) and sends progress
to stderr. The directory argument holds all requests and responses for
debugging, so it must be empty or not exist yet.

If Cloudflare asks for the "Verify you are human" checkbox on a widget, cfsolve
clicks it. On challenge pages Cloudflare rejects most clicks but rarely asks twice, so
there cfsolve starts over once and only clicks if it is asked again. It also starts
over once when a session has a check it cannot answer. A page you fetched yourself
cannot be loaded again, so it gets one attempt. Retry when a solve still fails with
`Error::Rejected`.

By default it solves the first Turnstile widget on the page, or clears
the challenge page. To pick one widget when the page has several, pass its
sitekey, with its action and cData when the site sets them. With `--sitekey`,
it fails on a challenge page.

```sh
./target/release/challenge --page 'https://example.com/login' /tmp/solve \
  --solve --fingerprint profiles/chrome-159-windows.json \
  --sitekey 'SITEKEY' --action 'login' --cdata 'CUSTOM_DATA'
```

If you only have a sitekey, add `--blank-page` and set `--page` to the
site's real URL.

| Option | Description |
| --- | --- |
| `--fingerprint <file>` | Browser profile file to use. Required. |
| `--page <url>` | The page with the widget, or the challenge page. |
| `--solve` | Solve the widget or challenge. Without this, cfsolve stops after sending the widget's first payload. |
| `--sitekey <key>` | Select a widget by sitekey. |
| `--action <value>`, `--cdata <value>` | Override the widget's action and cData. This needs `--sitekey`. |
| `--blank-page` | Skip loading the page. Render the widget on a blank page at the page URL. This needs `--solve` and `--sitekey`. |
| `--proxy <url>` | Send every request through an `http://`, `https://`, `socks5://`, or `socks5h://` proxy. Put credentials in the URL, as in `socks5h://user:password@host:1080`. |
| `--trust-ca <cert.pem>` | Trust this certificate instead of the built-in roots, such as `capture-proxy`'s, to record a solve. |
| `-h`, `--help` | Show help. |

## Library

Add cfsolve as a path dependency and copy its `[patch]` section, since
Cargo only reads patches from the top-level `Cargo.toml`:

```toml
[dependencies]
cfsolve = { path = "/path/to/cfsolve", default-features = false }
tokio = { version = "1", features = ["macros", "rt-multi-thread"] }

[patch.crates-io]
btls-sys = { path = "/path/to/cfsolve/vendor/btls-sys" }
wreq = { path = "/path/to/cfsolve/vendor/wreq" }
http2 = { path = "/path/to/cfsolve/vendor/http2" }
```

`default-features = false` turns off the internal tools so only the solver remains.
Use the Rust version in `rust-toolchain.toml` or newer.

```rust
use cfsolve::{Browser, Options, PageSource, Turnstile};

#[tokio::main]
async fn main() -> Result<(), Box<dyn std::error::Error>> {
    let browser = Browser::read("/path/to/cfsolve/profiles/chrome-159-windows.json")?;
    let options = Options::default();

    let turnstile = Turnstile {
        url: "https://example.com/login".parse()?,
        page: PageSource::Navigate,
        widget: None,
    };
    let token = browser.solve_turnstile(turnstile, &options).await?;
    println!("{token}");

    let cleared = browser.clear(&"https://example.com/".parse()?, &options).await?;
    println!("cf_clearance={}", cleared.clearance);
    println!("{} cookies; protected page: {}", cleared.cookies.len(), cleared.page.url);
    Ok(())
}
```

Load a `Browser` once and share it. Concurrent operations each get their own
connections and cookies.

Send the `cf_clearance` cookie from the same IP address and user agent
as the profile, or Cloudflare will reject it.

### Turnstile with a sitekey or your own HTML

`PageSource::Navigate` fetches the page. With only a URL and sitekey, use
`PageSource::Blank` and specify the widget:

```rust
use cfsolve::{PageSource, Turnstile, Widget};

let turnstile = Turnstile {
    url: "https://example.com/login".parse()?,
    page: PageSource::Blank,
    widget: Some(Widget {
        sitekey: "SITEKEY".into(),
        action: Some("login".into()),
        cdata: None,
    }),
};
let token = browser.solve_turnstile(turnstile, &options).await?;
```

Set `action` and `cdata` to the values the site uses, or `None` when the site
doesn't set them. You can also pass a `Widget` with `PageSource::Navigate` to pick
one widget out of several or to supply one the site adds with JavaScript.

For a page you have already loaded, such as one behind a login, pass its URL and
HTML:

```rust
PageSource::Html {
    html: std::fs::read_to_string("account.html")?,
    referrer_policy: None, // Or the response's Referrer-Policy header.
}
```

The widget runs in a cross-site iframe, so you don't need your login cookies.
With `Html`, `widget: None` solves the first widget on the page, while `Blank`
always needs a `Widget` and renders it on a blank page at the site's URL.

### Challenge pages

`browser.clear(&url, &options)` fetches the page and clears the challenge. The
`Clearance` it returns contains the `cf_clearance` cookie, all cookies for the
page, and the protected page. It fails with `Error::NotChallenged` when there's
no challenge.

If you fetched the challenge page yourself, pass the response as a
`FetchedPage` to `browser.clear_fetched(page, &options)`. Use the same IP and user
agent as the profile.

If you don't know whether a URL shows a widget or a challenge page, use
`browser.solve`, which covers both cases:

```rust
use cfsolve::Outcome;

match browser.solve(&url, &options).await? {
    Outcome::Token(token) => println!("{token}"),
    Outcome::Cleared(cleared) => println!("cf_clearance={}", cleared.clearance),
}
```

### Options

Set a proxy per operation through `Options`, using HTTP, HTTPS, or SOCKS5:

```rust
let options = cfsolve::Options {
    proxy: Some("socks5h://127.0.0.1:1080".into()),
    ..Default::default()
};
```

Without a proxy, cfsolve also asks public STUN servers for this machine's address
over UDP, as a browser's WebRTC does. To save time it asks the servers Cloudflare
usually names, one of Cloudflare's and two of Google's, before the challenge has
named any. With a proxy, from `Options` or the environment, it sends none, because
they would reveal your own address.

Library operations are silent by default. For progress messages and debug files,
implement `Sink` and set `options.sink` to `Some(Arc::new(your_sink))`.

### Timing

A solve reports how long each step takes in the profile's browser, but does not wait
that long. It also requests the widget before the page's scripts ask for it, at the
address they are expected to use, and requests it again if they ask for another. Each
solve keeps its own clock, so concurrent solves do not affect each other's times.

The exception is a checkbox on a challenge page. Cloudflare rejects a click dated in
the future there, so cfsolve waits until real time has caught up.

If Cloudflare starts to reject every solve, check this first: it could compare the
reported times with when the messages arrive.

### Errors

| Error | Cause | Retry? |
| --- | --- | --- |
| `Error::Network` | Connection failed. | Yes |
| `Error::Rejected` | Cloudflare rejected the solution. | Yes |
| `Error::Blocked` | The site returned an error page instead of a challenge. | No |
| `Error::Challenged` | You asked for a Turnstile token but got a challenge page. | Yes, after clearing it |
| `Error::NotChallenged` | You asked for a challenge clearance but there was no challenge. | No |
| `Error::Config` | Invalid profile or options. | No |
| `Error::Sink` | Your `Sink` failed to save a file. | No |
| `Error::Unsupported` | Any other failure, such as a new challenge build or a page with no widget. | No |

## When Cloudflare changes its build

A new build usually shows up as `Error::Unsupported`. These examples work offline on
the files a solve leaves in its directory, and show which part stopped being
understood:

| Example | Shows |
| --- | --- |
| `vm_status <iframe.deobfuscated.js> <response.decoded.txt>` | How much of the script's virtual machine is recognized. |
| `prepare_saved <iframe.deobfuscated.js> <iframe URL>` | What the first payload needs from the script. |
| `analyze_saved <iframe.deobfuscated.js> <response.decoded.txt>` | The probes the first response runs. |
| `decompile <iframe.deobfuscated.js> <response.decoded.txt>` | That program as pseudocode. |
| `stack_check <capture.json>...` | Rebuilt call stacks against those a browser recorded. |

## License

MIT, except for the patched dependencies in `vendor/`, which keep their own
licenses.
