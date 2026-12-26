//! JavaScript support shared across the crate: syntax helpers, numeric conversions, value
//! semantics, and the challenge's typed objects.

pub(crate) mod ast;
mod numeric;
mod objects;
mod value;

pub(crate) use numeric::{
    arithmetic, bit_and, bit_not, bit_or, bit_xor, compare, int32, is_integer_operator, shl, shr,
    string_number, uint32, ushr,
};
pub use objects::{Options, Payload, Window};
#[cfg(test)]
pub(crate) use value::stringify_object;
pub(crate) use value::{ErrorValue, from_value, json, number, present, string, truthy};
pub use value::{JsObject, JsValue};
