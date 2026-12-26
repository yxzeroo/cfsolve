//! Requests the widget's iframe before the page's scripts have named its address.
//!
//! A browser learns the address from the loader and, on a challenge page, only after the
//! orchestrator's first response. Nearly all of it is known as soon as the page is, so the iframe
//! can load and be deobfuscated meanwhile. If the page then asks for another address, the early
//! response is dropped.
//!
//! Also opens the connection a later probe needs; see [`connect`].

use std::future::Future;
use std::pin::pin;

use anyhow::Result;
use tokio::task;
use url::Url;

use super::Sink;
use super::initial::{self, EmbeddingPage, Fetched};
use super::widget::Expect;
use crate::browser::Page;
use crate::challenge::orchestrator::ChallengePage;
use crate::embedding_page::extra_params;
use crate::embedding_page::page::{Params, RenderedPage};
use crate::http::{BrowserClient, PageDocument};

/// The server of the loader and of the iframe.
const ORIGIN: &str = "https://challenges.cloudflare.com";
/// The route the loader serves nearly every site from.
const USUAL_ROUTE: &str = "g";
/// The sitekey of the widget on Cloudflare's challenge pages.
const CHALLENGE_PAGE_SITEKEY: &str = "0x4AAAAAAADnPIDROrmt1Wwj";
/// The parameter with what a challenge page tells the feedback form. It comes with the
/// orchestrator's first response, and the iframe works without it.
const FEEDBACK: &str = "cpfb";

/// The server a probe's worker fetches from. Nothing else does, so its connection would open only
/// then.
const WORKER_FETCH_ORIGIN: &str = "https://brunhild.challenges.cloudflare.com/";

/// Opens the connection a probe will need while the iframe's scripts are still being read.
pub(super) fn connect(client: &BrowserClient) {
    let client = client.clone();
    let url = Url::parse(WORKER_FETCH_ORIGIN).expect("the origin is a URL");
    task::spawn(async move { client.connect(&url).await });
}

/// A request for a widget's iframe.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct IframeRequest {
    pub url: Url,
    pub referrer: Option<String>,
}

impl IframeRequest {
    /// The request `page` makes for its widget.
    pub(super) fn of(page: &EmbeddingPage) -> Result<Self> {
        let url = extra_params::iframe_url(&page.page, &page.script)?;
        Ok(Self {
            referrer: page.referrer_policy.referrer(&page.page.url, &url),
            url,
        })
    }

    /// The request `document` will probably make for the widget `widget_id`.
    pub(super) fn guess(
        document: &PageDocument,
        page: &Page,
        expect: Expect<'_>,
        widget_id: &str,
    ) -> Option<Self> {
        let (params, route) = match ChallengePage::parse(&document.html, &document.url).ok()? {
            Some(challenge) => (
                Params::on_challenge_page(CHALLENGE_PAGE_SITEKEY, page.layout.prefers_dark),
                challenge.route()?.to_owned(),
            ),
            None => {
                let widget = match expect {
                    Expect::Widget(widget) => widget,
                    Expect::ChallengePage | Expect::Either => None,
                };
                let url = document.url.clone();
                let rendered = RenderedPage::render(&document.html, url, widget_id, widget).ok()?;
                (rendered.params, USUAL_ROUTE.to_owned())
            }
        };
        let url = extra_params::widget_url(&params, widget_id, ORIGIN, &route).ok()?;
        Some(Self {
            referrer: document.referrer_policy.referrer(&document.url, &url),
            url,
        })
    }

    /// Whether the response to this request also answers `actual`.
    fn serves(&self, actual: &Self) -> bool {
        let parameters = |url: &Url| -> Vec<(String, String)> {
            url.query_pairs()
                .into_owned()
                .filter(|(name, _)| name != FEEDBACK)
                .collect()
        };
        self.referrer == actual.referrer
            && self.url.origin() == actual.url.origin()
            && self.url.path() == actual.url.path()
            && parameters(&self.url) == parameters(&actual.url)
    }
}

/// Runs `landing`, which rebuilds the page of `document`, while its iframe loads from the address
/// it will probably ask for. Returns the iframe if it did.
pub(super) async fn load_iframe<L>(
    client: &BrowserClient,
    sink: &dyn Sink,
    guess: Option<IframeRequest>,
    landing: impl Future<Output = Result<L>>,
    embedding_page: impl FnOnce(&L) -> &EmbeddingPage,
) -> Result<(L, Option<Fetched>)> {
    let Some(guess) = guess else {
        return Ok((landing.await?, None));
    };
    let mut landing = pin!(landing);
    let mut loading = pin!(initial::fetch(client, sink, guess.clone()));
    let mut loaded = None;
    let landed = loop {
        tokio::select! {
            // A page that cannot be used ends the solve before anything else is requested.
            biased;
            landed = &mut landing => break landed?,
            iframe = &mut loading, if loaded.is_none() => loaded = Some(iframe),
        }
    };
    if !guess.serves(&IframeRequest::of(embedding_page(&landed))?) {
        sink.progress("The page asks for another iframe than the one requested early");
        return Ok((landed, None));
    }
    let loaded = match loaded {
        Some(loaded) => loaded,
        None => loading.await,
    };
    match loaded {
        Ok(fetched) => Ok((landed, Some(fetched))),
        Err(error) => {
            sink.progress(&format!(
                "Warning: the early iframe failed to load, so it is requested again: {error:#}"
            ));
            Ok((landed, None))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn request(url: &str, referrer: &str) -> IframeRequest {
        IframeRequest {
            url: Url::parse(url).unwrap(),
            referrer: Some(referrer.to_owned()),
        }
    }

    #[test]
    fn an_early_iframe_serves_the_same_widget_whatever_the_feedback() {
        let early = request("https://c.example/f/id/key/dark?lang=auto", "https://a/");
        for (url, referrer, serves) in [
            (
                "https://c.example/f/id/key/dark?lang=auto",
                "https://a/",
                true,
            ),
            (
                "https://c.example/f/id/key/dark?lang=auto&cpfb=token",
                "https://a/",
                true,
            ),
            (
                "https://c.example/f/id/key/light?lang=auto",
                "https://a/",
                false,
            ),
            (
                "https://c.example/f/id/key/dark?lang=de",
                "https://a/",
                false,
            ),
            (
                "https://d.example/f/id/key/dark?lang=auto",
                "https://a/",
                false,
            ),
            (
                "https://c.example/f/id/key/dark?lang=auto",
                "https://b/",
                false,
            ),
        ] {
            assert_eq!(early.serves(&request(url, referrer)), serves, "{url}");
        }
    }
}
