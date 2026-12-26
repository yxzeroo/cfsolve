//! The machine's decoder of strings a program encodes itself.
//!
//! Programs keep names and markup as base64 text and decode it at run time. Older programs
//! brought their own decoder, which [`crate::vm::encoded_strings`] runs from the listing. Newer
//! machines have one instead: a program calls the factory with the global object and a key, and
//! the decoder it returns with each text.

use oxc::ast::ast::{Function, IdentifierName, Statement};
use oxc::ast_visit::Visit;
use oxc::semantic::ScopeFlags;

use super::copies::Copies;
use super::run::Run;
use crate::vm::extract;
use crate::vm::session::Session;
use crate::vm::value::{Callable, Value};

/// The name listings show the factory under.
pub(crate) const STRING_FACTORY: &str = "strings.decoder";

/// A character code of this value or more follows an escape, as two bytes.
const ESCAPE: u8 = 255;

/// Decodes `text` as a decoder made with `key` does: `atob`s it, unmasks the bytes with the low
/// and high bytes of the key in turn, and reads each as a character, or two after an escape.
pub(crate) fn decode_text(text: &str, key: u16) -> Option<String> {
    let masks = key.to_le_bytes().into_iter().cycle();
    let mut bytes = super::builtin::decode_base64(text)?
        .into_iter()
        .zip(masks)
        .map(|(byte, mask)| byte ^ mask);
    let mut units = Vec::new();
    while let Some(byte) = bytes.next() {
        units.push(if byte == ESCAPE {
            u16::from_le_bytes([bytes.next()?, bytes.next()?])
        } else {
            u16::from(byte)
        });
    }
    String::from_utf16(&units).ok()
}

/// Finds the machine's factory, if the decoders it makes agree with [`decode_text`].
pub(crate) fn string_factory<'ast>(session: &Session<'ast>) -> Option<&'ast Function<'ast>> {
    let mut found = session.functions.values().copied().filter(|function| {
        extract::parameter_count(&function.params) == 2
            && function.body.as_deref().is_some_and(|body| {
                matches!(body.statements.last(), Some(Statement::ReturnStatement(_)))
            })
            && mentions(function, &["atob", "charCodeAt", "fromCharCode"])
            && agrees(session, function)
    });
    let factory = found.next()?;
    found.next().is_none().then_some(factory)
}

/// Whether `function` contains every property name in `names`.
fn mentions(function: &Function<'_>, names: &[&str]) -> bool {
    struct Names<'names> {
        wanted: &'names [&'names str],
        found: Vec<bool>,
    }

    impl<'a> Visit<'a> for Names<'_> {
        fn visit_identifier_name(&mut self, name: &IdentifierName<'a>) {
            if let Some(index) = self.wanted.iter().position(|wanted| name.name == *wanted) {
                self.found[index] = true;
            }
        }
    }

    let mut visitor = Names {
        wanted: names,
        found: vec![false; names.len()],
    };
    visitor.visit_function(function, ScopeFlags::Function);
    visitor.found.into_iter().all(|found| found)
}

/// Compares decoders the script's `factory` makes with [`decode_text`] on short, odd-length,
/// spaced and escaped texts.
fn agrees<'ast>(session: &Session<'ast>, factory: &'ast Function<'ast>) -> bool {
    const KEYS: [u16; 2] = [5445, 63_855];
    const TEXTS: [&str; 5] = [
        "",
        "window",
        "a",
        "getElementsByTagName",
        "x\u{4e2d}\u{ff}y",
    ];
    KEYS.into_iter().all(|key| {
        TEXTS.into_iter().all(|text| {
            let encoded = format!("\u{c}\r\t\n\u{c}{}", encode_text(text, key));
            let mut run = Run::new(session, &[], Vec::new(), Some(Copies::default()));
            let callable = Callable::Script {
                name: None,
                function: factory,
                scope: None,
            };
            let arguments = vec![
                Value::Namespace(std::rc::Rc::default()),
                Value::Number(f64::from(key)),
            ];
            let decoded = run
                .invoke(&callable, Value::Undefined, arguments)
                .and_then(|decoder| {
                    run.apply(decoder, Value::Undefined, vec![Value::string(&encoded)])
                });
            let agrees = decode_text(&encoded, key).as_deref() == Some(text)
                && matches!(decoded, Ok(Value::String(decoded))
                    if decoded.text().as_deref() == Some(text));
            for scope in run.scopes() {
                scope.borrow_mut().variables.clear();
            }
            agrees
        })
    })
}

/// Encodes `text` for [`decode_text`].
fn encode_text(text: &str, key: u16) -> String {
    use base64::Engine;
    use base64::engine::general_purpose::STANDARD;

    let mut bytes = Vec::new();
    for unit in text.encode_utf16() {
        match u8::try_from(unit) {
            Ok(byte) if byte != ESCAPE => bytes.push(byte),
            _ => {
                bytes.push(ESCAPE);
                bytes.extend(unit.to_le_bytes());
            }
        }
    }
    let masks = key.to_le_bytes().into_iter().cycle();
    let masked: Vec<u8> = bytes
        .into_iter()
        .zip(masks)
        .map(|(byte, mask)| byte ^ mask)
        .collect();
    STANDARD.encode(masked)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decodes_what_it_encodes() {
        for text in ["", "window", "\u{ff}", "日本", "a\u{1f600}b"] {
            let encoded = encode_text(text, 0x1234);
            assert_eq!(decode_text(&encoded, 0x1234).as_deref(), Some(text));
        }
        assert_eq!(decode_text("not base64!", 1), None);
    }
}
