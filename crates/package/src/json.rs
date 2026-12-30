// SPDX-License-Identifier: MPL-2.0
//! A value of JSON that keeps what the manifest must be refused for. `serde_json::Value`
//! drops all but the last of the fields with one name, and a derived `Deserialize` takes an
//! array for an object and null for a field that is not there.

use std::fmt;

use serde::de::{Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};

use crate::Refusal;

pub(crate) enum Json {
    Number(u64),
    String(String),
    Array(Vec<Json>),
    /// The fields in their order, repeated ones too.
    Object(Vec<(String, Json)>),
    /// What no field that is read can hold: null, true, false and a number that is not
    /// written as an integer from 0 to 2⁶⁴ − 1.
    Other,
}

impl Json {
    /// The value whose text is `b`, all of `b`, in UTF-8. [`Refusal::Manifest`] too, even in
    /// a field that is not read, for what the grammar of JSON allows and `serde_json` does
    /// not take: arrays and objects nested deeper than 127, a number beyond f64, a string
    /// with half of a surrogate pair.
    pub(crate) fn read(b: &[u8]) -> Result<Json, Refusal> {
        // From bytes, `serde_json` would take a string that is not UTF-8 in a place that
        // it skips.
        let text = std::str::from_utf8(b).map_err(|_| Refusal::Manifest)?;
        serde_json::from_str(text).map_err(|_| Refusal::Manifest)
    }

    /// The value of the field `name`, `None` if there is no such field; an error if it is
    /// repeated or this is not an object.
    pub(crate) fn find(&self, name: &str) -> Result<Option<&Json>, Refusal> {
        let mut found = self.object()?.iter().filter(|(n, _)| n == name);
        match (found.next(), found.next()) {
            (first, None) => Ok(first.map(|(_, x)| x)),
            _ => Err(Refusal::Manifest),
        }
    }

    pub(crate) fn field(&self, name: &str) -> Result<&Json, Refusal> {
        self.find(name)?.ok_or(Refusal::Manifest)
    }

    pub(crate) fn number(&self) -> Result<u64, Refusal> {
        match self {
            Json::Number(x) => Ok(*x),
            _ => Err(Refusal::Manifest),
        }
    }

    pub(crate) fn string(&self) -> Result<&str, Refusal> {
        match self {
            Json::String(x) => Ok(x),
            _ => Err(Refusal::Manifest),
        }
    }

    pub(crate) fn array(&self) -> Result<&[Json], Refusal> {
        match self {
            Json::Array(x) => Ok(x),
            _ => Err(Refusal::Manifest),
        }
    }

    pub(crate) fn object(&self) -> Result<&[(String, Json)], Refusal> {
        match self {
            Json::Object(x) => Ok(x),
            _ => Err(Refusal::Manifest),
        }
    }
}

impl<'de> Deserialize<'de> for Json {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        d.deserialize_any(Tree)
    }
}

struct Tree;

impl<'de> Visitor<'de> for Tree {
    type Value = Json;

    /// Only for the message of an error, which [`Json::read`] drops.
    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("a value of JSON")
    }

    fn visit_unit<E>(self) -> Result<Json, E> {
        Ok(Json::Other)
    }

    fn visit_bool<E>(self, _: bool) -> Result<Json, E> {
        Ok(Json::Other)
    }

    fn visit_i64<E>(self, _: i64) -> Result<Json, E> {
        Ok(Json::Other)
    }

    fn visit_f64<E>(self, _: f64) -> Result<Json, E> {
        Ok(Json::Other)
    }

    fn visit_u64<E>(self, x: u64) -> Result<Json, E> {
        Ok(Json::Number(x))
    }

    fn visit_str<E>(self, x: &str) -> Result<Json, E> {
        Ok(Json::String(x.to_owned()))
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut a: A) -> Result<Json, A::Error> {
        let mut items = Vec::new();
        while let Some(x) = a.next_element()? {
            items.push(x);
        }
        Ok(Json::Array(items))
    }

    fn visit_map<A: MapAccess<'de>>(self, mut a: A) -> Result<Json, A::Error> {
        let mut fields = Vec::new();
        while let Some(x) = a.next_entry()? {
            fields.push(x);
        }
        Ok(Json::Object(fields))
    }
}
