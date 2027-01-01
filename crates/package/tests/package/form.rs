// SPDX-License-Identifier: MPL-2.0
//! The refusal `Manifest`: the form of the fields that are read, and nothing about the
//! others.

use idris_package::{Refusal, attribution};
use serde_json::{Value, json};

use crate::{ANCHORS, Book, PDF, TEXT, edited, pair, refusal};

/// Every field that is read, `(object, field)`, except the names in `bases`. `basis` is
/// the one that need not be there.
fn fields() -> Vec<(String, &'static str)> {
    let mut fields = vec![(String::new(), "text_revisions")];
    let mut add = |object: &str, names: &[&'static str]| {
        fields.extend(names.iter().map(|name| (object.to_owned(), *name)));
    };
    add("", &["package", "facsimile_revision", "rights", "bases"]);
    add("/package", &["format", "text_revision", "attribution"]);
    add(PDF, &["path", "bytes", "sha256", "pages"]);
    // A line in the middle, and the last one.
    add(
        "/rights/3",
        &["operation", "decision", "basis", "conditions"],
    );
    add(
        "/rights/10",
        &["operation", "decision", "basis", "conditions"],
    );
    add("/text_revisions/0", &["id"]);
    add(TEXT, &["id", "path", "sha256", "scalars", "page_anchors"]);
    add(ANCHORS, &["status", "method", "reviewer", "spans"]);
    for i in [0, 26] {
        add(
            &format!("{ANCHORS}/spans/{i}"),
            &["page", "start", "end", "label"],
        );
    }
    fields
}

fn kind(x: &Value) -> &'static str {
    match x {
        Value::Null => "null",
        Value::Bool(_) => "bool",
        Value::Number(_) => "number",
        Value::String(_) => "string",
        Value::Array(_) => "array",
        Value::Object(_) => "object",
    }
}

#[test]
fn a_field_that_is_not_there_is_refused() {
    for (object, field) in fields() {
        let book = edited(|b| {
            b.at(&object)
                .as_object_mut()
                .unwrap()
                .remove(field)
                .unwrap();
        });
        let expected = match field {
            "rights" | "basis" => Refusal::Rights,
            "page_anchors" => Refusal::AnchorStatus,
            _ => Refusal::Manifest,
        };
        assert_eq!(refusal(&book), Some(expected), "{object}/{field}");
    }
}

#[test]
fn a_field_of_another_type_is_refused() {
    let others = [
        json!(null),
        json!(true),
        json!(1),
        json!("1"),
        json!([]),
        json!({}),
    ];
    for (object, field) in fields() {
        let mut book = pair();
        let right = book.at(&object)[field].clone();
        for other in others.iter().filter(|x| kind(x) != kind(&right)) {
            book.at(&object)[field] = other.clone();
            let name = format!("{object}/{field} = {other}");
            assert_eq!(refusal(&book), Some(Refusal::Manifest), "{name}");
        }
    }
}

/// `serde` takes such an array for the object when its implementation is derived.
#[test]
fn an_object_as_an_array_of_its_values_is_refused() {
    let book = edited(|b| {
        let attribution = b.at("/package")["attribution"].clone();
        *b.at("/package") = json!([1, "letters", attribution]);
    });
    assert_eq!(refusal(&book), Some(Refusal::Manifest));
    let lists: [(&str, Value); 6] = [
        ("/rights/0", json!(1)),
        ("/rights/0", json!(["discovery", "allow", "B1", []])),
        ("/rights/0/conditions", json!([1])),
        ("/text_revisions/0", json!(["ocr-raw"])),
        (
            "/text_revisions/1/page_anchors/spans/0",
            json!([3, 0, 409, "٢"]),
        ),
        ("/bases", json!([["B1", 1]])),
    ];
    for (at, value) in lists {
        let book = edited(|b| *b.at(at) = value.clone());
        assert_eq!(refusal(&book), Some(Refusal::Manifest), "{at} = {value}");
    }
    assert_eq!(pair().read_as("[]").err(), Some(Refusal::Manifest));
}

#[test]
fn a_number_is_an_integer_from_0_to_2_64() {
    for (object, field) in fields() {
        let mut book = pair();
        if !book.at(&object)[field].is_number() {
            continue;
        }
        let right = book.at(&object)[field].to_string();
        // In the text of the manifest, where each spelling stays as it is.
        book.at(&object)[field] = "HERE".into();
        for wrong in [
            "-1",
            "-0",
            "1.5",
            "18446744073709551616",
            &format!("{right}.0"),
            &format!("{right}e0"),
        ] {
            let json = book.json().replace("\"HERE\"", wrong);
            let name = format!("{object}/{field} = {wrong}");
            assert_eq!(book.read_as(json).err(), Some(Refusal::Manifest), "{name}");
        }
        assert_eq!(
            book.read_as(book.json().replace("\"HERE\"", &right)).err(),
            None
        );
    }
}

/// The text of the manifest where `field` of `object` stands twice, both times right.
fn repeated(book: &mut Book, object: &str, field: &str) -> String {
    let value = book.at(object)[field].clone();
    book.at(object)["HERE"] = value;
    let json = book.json();
    assert_eq!(json.matches("\"HERE\"").count(), 1);
    json.replace("\"HERE\"", &format!("\"{field}\""))
}

#[test]
fn a_repeated_field_is_refused() {
    let named = [("/bases".to_owned(), "B1")];
    for (object, field) in fields().into_iter().chain(named) {
        let mut book = pair();
        let json = repeated(&mut book, &object, field);
        assert_eq!(
            book.read_as(json).err(),
            Some(Refusal::Manifest),
            "{object}/{field}"
        );
    }
}

#[test]
fn what_is_not_read_may_be_anything() {
    let mut book = edited(|b| {
        b.manifest["note"] = json!({"a": [null, -1.5]});
        b.manifest["pair"] = json!(7);
        b.at(PDF)["url"] = json!(null);
        *b.at("/text_revisions/0") = json!({"id": "ocr-raw", "path": 5, "page_anchors": "no"});
    });
    assert_eq!(refusal(&book), None);
    let json = repeated(&mut book, PDF, "url");
    assert_eq!(book.read_as(json).err(), None);
}

#[test]
fn the_package_is_of_format_1_with_an_attribution_of_500_scalars_at_most() {
    for format in [0, 2] {
        let book = edited(|b| b.at("/package")["format"] = format.into());
        assert_eq!(refusal(&book), Some(Refusal::Manifest), "{format}");
    }
    for (len, expected) in [
        (0, Some(Refusal::Manifest)),
        (1, None),
        (500, None),
        (501, Some(Refusal::Manifest)),
    ] {
        let book = edited(|b| b.at("/package")["attribution"] = "م".repeat(len).into());
        assert_eq!(refusal(&book), expected, "{len}");
    }
}

#[test]
fn attribution_is_read_from_the_manifest_alone() {
    let mut book = pair();
    let line = book.at("/package")["attribution"].clone();
    assert_eq!(
        attribution(book.json().as_bytes()),
        Ok(line.as_str().unwrap().to_owned())
    );
    book.at("/package")["attribution"] = "".into();
    assert_eq!(attribution(book.json().as_bytes()), Err(Refusal::Manifest));
    assert_eq!(attribution(b"{"), Err(Refusal::Manifest));
}

#[test]
fn the_package_names_one_text_revision() {
    let absent = edited(|b| b.at("/package")["text_revision"] = "letter".into());
    assert_eq!(refusal(&absent), Some(Refusal::Manifest));
    let same_name = edited(|b| b.at("/text_revisions/0")["id"] = "letters".into());
    assert_eq!(refusal(&same_name), Some(Refusal::Manifest));
    // Two others with one name.
    let others = edited(|b| {
        let other = b.at("/text_revisions/0").clone();
        b.at("/text_revisions").as_array_mut().unwrap().push(other);
    });
    assert_eq!(refusal(&others), Some(Refusal::Manifest));
}

#[test]
fn the_manifest_is_json_in_utf_8() {
    let book = pair();
    let json = book.json();
    for wrong in [
        String::new(),
        json[..json.len() - 1].to_owned(),
        format!("{json}{json}"),
        format!("\u{feff}{json}"),
        json.replacen(':', "=", 1),
    ] {
        assert_eq!(book.read_as(wrong).err(), Some(Refusal::Manifest));
    }
    assert_eq!(book.read_as(format!("\n {json} \n")).err(), None);
    // In a field that is not read.
    let mut bytes = edited(|b| b.manifest["note"] = "HERE".into())
        .json()
        .into_bytes();
    let at = bytes.windows(4).position(|w| w == b"HERE").unwrap();
    bytes[at] = 0xff;
    assert_eq!(book.read_as(bytes).err(), Some(Refusal::Manifest));
}

/// The grammar of JSON has them, the reader does not, not even in a field that is not read.
#[test]
fn a_number_beyond_f64_and_half_of_a_surrogate_pair_are_refused() {
    let book = edited(|b| b.manifest["note"] = "HERE".into());
    for (value, expected) in [
        ("1e308", None),
        ("1e999", Some(Refusal::Manifest)),
        (r#""\ud83d\ude00""#, None),
        (r#""\ud83d""#, Some(Refusal::Manifest)),
    ] {
        let json = book.json().replace("\"HERE\"", value);
        assert_eq!(book.read_as(json).err(), expected, "{value}");
    }
}

/// The stack of the reader is bounded: 126 arrays stand in the object of the manifest, the
/// next one is refused, and so is a megabyte of them.
#[test]
fn deep_nesting_is_refused() {
    let book = edited(|b| b.manifest["note"] = "HERE".into());
    let nested = |depth: usize| {
        let arrays = "[".repeat(depth) + &"]".repeat(depth);
        book.read_as(book.json().replace("\"HERE\"", &arrays)).err()
    };
    assert_eq!(nested(126), None);
    assert_eq!(nested(127), Some(Refusal::Manifest));
    assert_eq!(nested(500_000), Some(Refusal::Manifest));
}
