// SPDX-License-Identifier: MPL-2.0
//! The closed list Op of A1-r5 Def. 5.1 and its constructor numbers (§15:
//! the byte of a sum constructor is its number in the schema).

use idris_core::Op;

#[test]
fn op_codes_follow_the_order_of_def_5_1() {
    let order = [
        Op::Citation,
        Op::Translation,
        Op::DerivedDisplay,
        Op::ExternalModel,
        Op::Ocr,
        Op::Acquisition,
        Op::Storage,
        Op::Index,
        Op::Discovery,
        Op::RemoteView,
        Op::Export,
        Op::Log,
        Op::Debug,
        Op::Cache,
        Op::Offline,
        Op::Redistribution,
    ];
    for (code, op) in order.into_iter().enumerate() {
        assert_eq!(op.code(), code as u8);
        assert_eq!(Op::from_code(code as u8), Some(op));
    }
    assert_eq!(Op::from_code(16), None);
    assert_eq!(Op::from_code(u8::MAX), None);
}

#[test]
fn release_operations_are_not_protected() {
    // Op = RelOp ⊎ Prot; RelOp = {citation, translation, derived_display}.
    for code in 0..16u8 {
        let op = Op::from_code(code).unwrap();
        let rel = matches!(op, Op::Citation | Op::Translation | Op::DerivedDisplay);
        assert_eq!(op.is_protected(), !rel, "{op:?}");
    }
}
