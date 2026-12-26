//! Image load dimensions and the Server-Timing descriptions its response carries.

use anyhow::Result;
use serde::{Deserialize, Serialize};
use url::Url;

use super::platform;
use crate::js::{JsObject, JsValue, Options, json};
use crate::stage2::analysis::recognize::ProbeView;
use crate::stage2::reference;

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Fields {
    pub timestamp_value: String,
    /// The session's option naming the platform segment of the request path.
    pub platform_property: String,
    pub url_path: String,
    /// The Server-Timing metric whose descriptions the probe reports.
    pub metric: String,
}

/// How the image's load ended.
pub struct Measurement {
    /// The dimensions of an image that loaded.
    pub dimensions: Option<Dimensions>,
    /// The name and description of each Server-Timing metric of the response.
    pub metrics: Vec<(String, String)>,
}

/// The probe reports at most this many distinct descriptions, each at most this many UTF-16 code
/// units long.
const DESCRIPTIONS: usize = 4;
const DESCRIPTION_LENGTH: usize = 8192;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dimensions {
    pub width: u32,
    pub height: u32,
}

impl Measurement {
    /// Interprets an image response, reading `body` on success. Reports a load failure if the
    /// body has no recognizable dimensions.
    #[must_use]
    pub fn loaded(body: Option<&[u8]>, metrics: Vec<(String, String)>) -> Self {
        Self {
            dimensions: body.and_then(image_size),
            metrics,
        }
    }
}

/// The width and height a PNG, GIF or WebP header declares.
fn image_size(bytes: &[u8]) -> Option<Dimensions> {
    let big_endian = |at: usize| Some(u32::from_be_bytes(bytes.get(at..at + 4)?.try_into().ok()?));
    let little_endian = |at: usize, length: usize| {
        let mut word = [0; 4];
        word[..length].copy_from_slice(bytes.get(at..at + length)?);
        Some(u32::from_le_bytes(word))
    };
    let (width, height) = if bytes.starts_with(b"\x89PNG\r\n\x1a\n") {
        (big_endian(16)?, big_endian(20)?)
    } else if bytes.starts_with(b"GIF8") {
        (little_endian(6, 2)?, little_endian(8, 2)?)
    } else if bytes.starts_with(b"RIFF") && bytes.get(8..12) == Some(b"WEBP") {
        match bytes.get(12..16)? {
            b"VP8 " => (
                little_endian(26, 2)? & 0x3fff,
                little_endian(28, 2)? & 0x3fff,
            ),
            b"VP8X" => (little_endian(24, 3)? + 1, little_endian(27, 3)? + 1),
            _ => return None,
        }
    } else {
        return None;
    };
    Some(Dimensions { width, height })
}

impl Fields {
    /// Builds the probe resource URL from the platform path, family segment, and resource path.
    pub fn url(&self, options: &Options, input: &JsValue, base: &Url) -> Result<Url> {
        platform::url(
            options,
            &self.platform_property,
            &self.url_path,
            input,
            base,
        )
    }

    /// Builds the image record, with load-error markers in place of missing dimensions.
    #[must_use]
    pub fn collect(&self, input: &Measurement) -> JsObject {
        let (width, height) = match input.dimensions {
            Some(dimensions) => (dimensions.width.to_string(), dimensions.height.to_string()),
            None => (
                reference::IMAGE_LOAD_ERROR.to_owned(),
                reference::IMAGE_LOAD_ERROR.to_owned(),
            ),
        };
        let mut descriptions: Vec<&str> = Vec::new();
        for (name, description) in &input.metrics {
            if descriptions.len() < DESCRIPTIONS
                && *name == self.metric
                && description.encode_utf16().count() <= DESCRIPTION_LENGTH
                && !descriptions.contains(&description.as_str())
            {
                descriptions.push(description);
            }
        }
        let fields = [
            (reference::IMAGE_WIDTH, json!(width)),
            (reference::IMAGE_HEIGHT, json!(height)),
            (reference::IMAGE_TIMESTAMP, json!(self.timestamp_value)),
            (reference::IMAGE_DESCRIPTIONS, json!(descriptions)),
        ];
        JsObject::from_iter(fields.map(|(field, value)| (field.to_owned(), value)))
    }
}

pub(crate) fn recognize(probe: &ProbeView<'_>) -> Option<Fields> {
    let strings = &probe.strings;
    if !(strings.stores_all(&[
        reference::IMAGE_WIDTH,
        reference::IMAGE_HEIGHT,
        reference::IMAGE_TIMESTAMP,
        reference::IMAGE_DESCRIPTIONS,
    ]) && strings.has_all(&[
        "serverTiming",
        "preload",
        reference::IMAGE_METRIC,
        reference::IMAGE_LOAD_ERROR,
        reference::IMAGE_PENDING,
        reference::IMAGE_WORKER_TIMEOUT,
        reference::IMAGE_AWAITING,
    ])) {
        return None;
    }
    Some(Fields {
        timestamp_value: strings.decoded_after(reference::IMAGE_TIMESTAMP)?,
        platform_property: probe.session_name(reference::PLATFORM_OPTION),
        url_path: strings.decoded_starting("/di/")?,
        metric: probe.session_name(reference::IMAGE_METRIC),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_image_dimensions_from_their_headers() {
        let mut png = b"\x89PNG\r\n\x1a\n\0\0\0\rIHDR".to_vec();
        png.extend(300u32.to_be_bytes());
        png.extend(65u32.to_be_bytes());
        let size = Some(Dimensions {
            width: 300,
            height: 65,
        });
        assert_eq!(image_size(&png), size);
        let gif = b"GIF89a\x2c\x01\x41\x00";
        assert_eq!(image_size(gif), size);
        assert_eq!(image_size(b"not an image"), None);
    }

    #[test]
    fn reports_distinct_descriptions_of_its_metric() {
        let fields = Fields {
            timestamp_value: "1".into(),
            platform_property: "p".into(),
            url_path: "/di/".into(),
            metric: "m".into(),
        };
        let metrics = [("m", "a"), ("other", "b"), ("m", "a"), ("m", "c")];
        let metrics = metrics.map(|(name, text)| (name.to_owned(), text.to_owned()));
        let record = fields.collect(&Measurement::loaded(None, metrics.to_vec()));
        assert_eq!(record[reference::IMAGE_DESCRIPTIONS], json!(["a", "c"]));
        assert_eq!(record[reference::IMAGE_WIDTH], reference::IMAGE_LOAD_ERROR);
    }
}
