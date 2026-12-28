// SPDX-License-Identifier: MPL-2.0
//! The examples of docs/specs/evidence-core-examples.md. The answers are those
//! of GateA.admitQ of the accepted Rocq model: tests/model/admit_q_examples.txt,
//! computed by generate.sh from admit_q_examples.v. `phrase` repeats the data
//! of that .v; a line of the .txt holds a request and its answer.

use idris_core::*;
use idris_evidence_core::gate_parts::admit_q;
use idris_evidence_core::*;

use crate::phrase::{Teaching, manifest, policy, printed};
use crate::world::{digest, ev, fac, rev};

#[test]
fn answers_agree_with_the_model() {
    let (m, pi) = (manifest(), policy());
    let mut lines = include_str!("../model/admit_q_examples.txt").lines();
    assert_eq!(lines.next(), Some("G2-G5 accept"));
    let mut cases = 0;
    for line in lines {
        let (request, expected) = line.split_once(" : ").expect("a request and its answer");
        let mut fields = request.split(' ');
        let mut field = |name: &str| {
            let (key, value) = fields.next()?.split_once('=')?;
            assert_eq!(key, name, "{line}");
            (value != "-").then_some(value)
        };
        let number = |x: &str| x.parse::<u64>().expect("a number");
        let t = Time(field("t").map(number).expect("a moment"));
        let sel = field("sel").map(|x| rev(number(x)));
        let s = QuoteItem {
            pid: PropId(1),
            ev: ev(field("ev").map(number).expect("an address")),
            off: field("off").map(number).expect("an offset"),
            len: field("len").map(number).expect("a length"),
            preq: field("fac")
                .map(|x| fac(number(x)))
                .zip(field("fb"))
                .map(|(fac, fb)| PageRequest {
                    fac,
                    fallback: fb == "yes",
                }),
        };
        let c = RequestContext {
            subj: SubjId(1),
            ter: TerrId(1),
            pur: PurpId(1),
            loc: Lang(1),
            sel,
        };
        let answer = admit_q(&Teaching, digest(1), &m, &pi, &c, t, &s);
        assert_eq!(printed(answer), expected, "{request}");
        cases += 1;
    }
    assert_eq!(cases, 25);
}
