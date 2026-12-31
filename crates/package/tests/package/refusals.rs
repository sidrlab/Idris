// SPDX-License-Identifier: MPL-2.0
//! The refusals one by one and the order of the checks. `Manifest` is in `form`.

use idris_package::Refusal;
use serde_json::json;

use crate::{ANCHORS, Break, PDF, STORAGE, TEXT, edited, pair, refusal};

const MIB: usize = 1 << 20;

#[test]
fn the_pair_is_read() {
    let mut book = pair();
    let package = book.read().unwrap();
    assert_eq!(package.manifest(), book.json().as_bytes());
    assert_eq!(package.text().as_bytes(), book.file(TEXT));
    assert_eq!(package.pdf(), book.file(PDF));
    assert_eq!(package.anchors().len(), 27);
    assert_eq!(
        package.attribution(),
        "أبو عبد الله محمد بن محمد الصنهاجي (ابن آجروم)، المقدمة الآجرومية، سلسلة متون معهد السنة (٢)، ١٤٤٢، IslamHouse.com، https://islamhouse.com/ar/books/2832482"
    );
}

#[test]
fn a_manifest_of_more_than_1_mib_is_too_large() {
    let book = pair();
    let padded = |len: usize| {
        let json = book.json();
        let spaces = " ".repeat(len - json.len());
        book.read_as(json + &spaces).err()
    };
    assert_eq!(padded(MIB), None);
    assert_eq!(padded(MIB + 1), Some(Refusal::TooLarge));
}

#[test]
fn a_text_of_more_than_4_mib_is_too_large() {
    let long = |len: usize| {
        edited(|b| {
            let mut text = b.file(TEXT).clone();
            text.resize(len, b' ');
            b.replace(TEXT, text);
        })
    };
    assert_eq!(refusal(&long(4 * MIB)), None);
    assert_eq!(refusal(&long(4 * MIB + 1)), Some(Refusal::TooLarge));
}

#[test]
fn a_pdf_of_more_than_64_mib_is_too_large() {
    let long = |len: usize| {
        edited(|b| {
            let mut pdf = b.file(PDF).clone();
            pdf.resize(len, 0);
            b.replace(PDF, pdf);
        })
    };
    assert_eq!(refusal(&long(64 * MIB)), None);
    assert_eq!(refusal(&long(64 * MIB + 1)), Some(Refusal::TooLarge));
    let foreign = edited(|b| b.file(PDF).resize(64 * MIB + 1, 0));
    assert_eq!(
        refusal(&foreign),
        Some(Refusal::TooLarge),
        "before the checksum"
    );
}

#[test]
fn a_path_leads_only_to_a_file_of_the_package() {
    for at in [PDF, TEXT] {
        for path in [
            "",
            "/text.txt",
            "../text.txt",
            "a/../text.txt",
            "..",
            "a..txt",
            "a b.txt",
            "a\\b.txt",
            "C:text.txt",
            "نص.txt",
            "a\n.txt",
        ] {
            let book = edited(|b| b.at(at)["path"] = path.into());
            assert_eq!(refusal(&book), Some(Refusal::Path), "{at} {path:?}");
        }
        let every_sign = "AZ/az/09/a.b_c-d";
        let book = edited(|b| {
            let bytes = b.file(at).clone();
            b.files.insert(every_sign.into(), bytes);
            b.at(at)["path"] = every_sign.into();
        });
        assert_eq!(refusal(&book), None, "{at}");
    }
}

#[test]
fn a_record_of_rights_has_each_operation_once() {
    let cases: [Break<&str>; 5] = [
        ("no record", |b| {
            b.manifest.as_object_mut().unwrap().remove("rights");
        }),
        ("an empty record", |b| *b.at("/rights") = json!([])),
        ("10 operations", |b| {
            b.at("/rights").as_array_mut().unwrap().pop();
        }),
        ("one of them twice, 12 lines", |b| {
            let line = b.at(STORAGE).clone();
            b.at("/rights").as_array_mut().unwrap().push(line);
        }),
        ("one of them twice in the place of another", |b| {
            b.at(STORAGE)["operation"] = "index".into();
        }),
    ];
    for (name, edit) in cases {
        assert_eq!(refusal(&edited(edit)), Some(Refusal::Rights), "{name}");
    }
    let unknown = edited(|b| b.at(STORAGE)["operation"] = "Storage".into());
    assert_eq!(refusal(&unknown), Some(Refusal::Rights));
    let added = edited(|b| {
        let mut line = b.at(STORAGE).clone();
        line["operation"] = "printing".into();
        b.at("/rights").as_array_mut().unwrap().push(line);
    });
    assert_eq!(refusal(&added), Some(Refusal::Rights));
}

#[test]
fn a_line_of_rights_has_known_values_and_a_basis() {
    let line = |field: &'static str, value: serde_json::Value| {
        edited(move |b| b.at(STORAGE)[field] = value)
    };
    for (field, value) in [
        ("decision", json!("maybe")),
        ("decision", json!("Allow")),
        ("conditions", json!(["unchanged", "paid"])),
        ("basis", json!("B2")),
    ] {
        let name = format!("{field} {value}");
        assert_eq!(
            refusal(&line(field, value)),
            Some(Refusal::Rights),
            "{name}"
        );
    }
    let every = json!([
        "attribution",
        "unchanged",
        "no training",
        "original shown unchanged"
    ]);
    assert_eq!(refusal(&line("conditions", every)), None);
}

/// Only Allow needs a basis, but a basis that is named must be one of `bases`.
#[test]
fn a_basis_may_be_absent_unless_the_decision_is_allow() {
    for (decision, absent, foreign) in [
        ("allow", Some(Refusal::Rights), Some(Refusal::Rights)),
        ("deny", None, Some(Refusal::Rights)),
        ("unknown", None, Some(Refusal::Rights)),
    ] {
        let mut book = edited(|b| b.at(STORAGE)["decision"] = decision.into());
        assert_eq!(refusal(&book), None, "{decision}");
        book.at(STORAGE)["basis"] = "B2".into();
        assert_eq!(refusal(&book), foreign, "{decision}, basis B2");
        book.at(STORAGE).as_object_mut().unwrap().remove("basis");
        assert_eq!(refusal(&book), absent, "{decision}, no basis");
    }
}

#[test]
fn a_basis_has_a_number_of_the_table() {
    for number in [0, 2] {
        let used = edited(|b| b.at("/bases")["B1"] = number.into());
        assert_eq!(refusal(&used), Some(Refusal::Rights), "{number}");
        let spare = edited(|b| b.at("/bases")["B2"] = number.into());
        assert_eq!(refusal(&spare), Some(Refusal::Rights), "{number}, not used");
    }
    let second = edited(|b| b.at("/bases")["B2"] = 1.into());
    assert_eq!(refusal(&second), None);
}

#[test]
fn the_anchors_are_verified_by_a_known_method_and_reviewer() {
    let cases: [Break<&str>; 6] = [
        ("raw OCR has no anchors", |b| {
            b.at("/package")["text_revision"] = "ocr-raw".into();
        }),
        ("candidate", |b| {
            b.at(ANCHORS)["status"] = "candidate".into()
        }),
        ("method 0", |b| b.at(ANCHORS)["method"] = 0.into()),
        ("method 2", |b| b.at(ANCHORS)["method"] = 2.into()),
        ("reviewer 0", |b| b.at(ANCHORS)["reviewer"] = 0.into()),
        ("reviewer 2", |b| b.at(ANCHORS)["reviewer"] = 2.into()),
    ];
    for (name, edit) in cases {
        assert_eq!(
            refusal(&edited(edit)),
            Some(Refusal::AnchorStatus),
            "{name}"
        );
    }
}

#[test]
fn a_file_is_there_and_is_the_one_of_the_manifest() {
    for at in [PDF, TEXT] {
        let missing = edited(|b| {
            let path = b.path(at);
            b.files.remove(&path);
        });
        assert_eq!(refusal(&missing), Some(Refusal::Missing), "{at}");
        let changed = edited(|b| *b.file(at).last_mut().unwrap() ^= 1);
        assert_eq!(refusal(&changed), Some(Refusal::Digest), "{at}");
    }
    // The sum of the file itself, but in capital letters.
    let capital = edited(|b| {
        let sum = b.at(TEXT)["sha256"].as_str().unwrap().to_uppercase();
        b.at(TEXT)["sha256"] = sum.into();
    });
    assert_eq!(refusal(&capital), Some(Refusal::Digest));
    let size = edited(|b| b.at(PDF)["bytes"] = 796_189.into());
    assert_eq!(refusal(&size), Some(Refusal::Digest));
}

#[test]
fn the_text_is_utf_8_of_the_declared_length() {
    for scalars in [11_096, 11_098] {
        let book = edited(|b| b.at(TEXT)["scalars"] = scalars.into());
        assert_eq!(refusal(&book), Some(Refusal::Text), "{scalars}");
    }
    let empty = edited(|b| b.replace(TEXT, vec![]));
    assert_eq!(refusal(&empty), Some(Refusal::Text));
    // The number of scalars is right if a wrong byte counts for one.
    let not_utf_8 = edited(|b| {
        let mut text = b.file(TEXT).clone();
        *text.last_mut().unwrap() = 0xff;
        b.replace(TEXT, text);
    });
    assert_eq!(not_utf_8.manifest.pointer(TEXT).unwrap()["scalars"], 11_097);
    assert_eq!(refusal(&not_utf_8), Some(Refusal::Text));
}

/// Page 12 is the tenth span, [4521, 5111), page 29 the last one, [10626, 11097).
#[test]
fn an_anchor_is_inside_the_text_and_the_file() {
    let span = |i: usize, field: &'static str, value: serde_json::Value| {
        edited(move |b| b.at(ANCHORS)["spans"][i][field] = value)
    };
    for (i, field, value) in [
        (9, "end", json!(4521)),
        (9, "end", json!(4520)),
        (9, "start", json!(4520)),
        (10, "start", json!(5110)),
        (26, "end", json!(11_098)),
        (26, "end", json!(u64::MAX)),
        (0, "page", json!(0)),
        (0, "page", json!(31)),
        (0, "page", json!(u64::MAX)),
        (0, "label", json!("٢".repeat(33))),
    ] {
        let name = format!("span {i}, {field} {value}");
        assert_eq!(
            refusal(&span(i, field, value)),
            Some(Refusal::Anchor),
            "{name}"
        );
    }
    for (i, field, value) in [
        // A gap, in the middle and at the end.
        (9, "end", json!(4522)),
        (26, "end", json!(10_627)),
        // The first and the last page; two spans of one page.
        (0, "page", json!(1)),
        (0, "page", json!(30)),
        (0, "page", json!(4)),
        (0, "label", json!("")),
        (0, "label", json!("٢".repeat(32))),
    ] {
        let name = format!("span {i}, {field} {value}");
        assert_eq!(refusal(&span(i, field, value)), None, "{name}");
    }
    let none = edited(|b| b.at(ANCHORS)["spans"] = json!([]));
    assert_eq!(refusal(&none), Some(Refusal::Anchor));
}

/// One break for each check, in the order of the checks; the files have two, as the text
/// goes before the PDF. Of two broken rules the first one answers.
#[test]
fn the_first_broken_rule_answers() {
    let breaks: [Break<Refusal>; 9] = [
        (Refusal::TooLarge, |b| {
            b.at(PDF)["url"] = "x".repeat(MIB).into()
        }),
        (Refusal::Manifest, |b| b.at("/package")["format"] = 2.into()),
        (Refusal::Path, |b| {
            let bytes = b.file(PDF).clone();
            b.files.insert("a b.pdf".into(), bytes);
            b.at(PDF)["path"] = "a b.pdf".into();
        }),
        (Refusal::Rights, |b| {
            b.at(STORAGE)["decision"] = "maybe".into()
        }),
        (Refusal::AnchorStatus, |b| {
            b.at(ANCHORS)["status"] = "candidate".into()
        }),
        (Refusal::Digest, |b| {
            let sum = b.at(TEXT)["sha256"].as_str().unwrap().to_owned();
            b.at(TEXT)["sha256"] = sum.replacen('d', "e", 1).into();
        }),
        (Refusal::Missing, |b| {
            let path = b.path(PDF);
            b.files.remove(&path);
        }),
        (Refusal::Text, |b| b.at(TEXT)["scalars"] = 11_096.into()),
        (Refusal::Anchor, |b| {
            b.at(ANCHORS)["spans"][0]["page"] = 31.into()
        }),
    ];
    for (i, (first, break_first)) in breaks.iter().enumerate() {
        assert_eq!(
            refusal(&edited(break_first)),
            Some(*first),
            "{first:?} alone"
        );
        for (second, break_second) in &breaks[i + 1..] {
            let book = edited(|b| {
                break_first(b);
                break_second(b);
            });
            assert_eq!(refusal(&book), Some(*first), "{first:?} before {second:?}");
        }
    }
}
