// SPDX-License-Identifier: MPL-2.0
//! Recomputes with std every line of vectors.txt, which Rocq computed (Vectors.v): reads the
//! lines, takes operation and arguments, prints them with its own result. ../build.sh
//! compares the two files.

use std::ops::Deref;

fn show(xs: impl IntoIterator<Item = u64>) -> String {
    xs.into_iter().map(|x| format!(" {x}")).collect()
}

fn option(x: Option<String>) -> String {
    x.map_or("none".into(), |x| format!("some{x}"))
}

fn text(n: u64) -> Vec<char> {
    ['é', 'A', '€', '😀'][..n as usize].to_vec()
}

fn array(at: u64, value: u64) -> [u8; 32] {
    let mut bytes: [u8; 32] = std::array::from_fn(|i| i as u8);
    bytes[at as usize] = u8::try_from(value).expect("a byte");
    bytes
}

fn result(op: &str, args: &[u64]) -> String {
    match (op, args) {
        ("checked_add", &[a, b]) => option(a.checked_add(b).map(|x| show([x]))),
        ("u64_as_usize", &[a]) => show([(a as usize) as u64]),
        ("usize_as_u64", &[a]) => show([usize::try_from(a).expect("64 bits") as u64]),
        ("usize_try_from", &[a]) => match usize::try_from(a) {
            Ok(x) => format!("ok{}", show([x as u64])),
            Err(_) => "err".into(),
        },
        ("le_u64", &[a, b]) => (a <= b).to_string(),
        ("eq_u64", &[a, b]) => (a == b).to_string(),
        ("then_some", &[b, x]) => option((b != 0).then_some(x).map(|x| show([x]))),
        ("char", &[n]) => {
            let c = char::from_u32(u32::try_from(n).expect("32 bits"));
            option(c.map(|c| show([u64::from(u32::from(c))])))
        }
        ("deref_len", &[n]) => text(n).deref().len().to_string(),
        ("deref_iter", &[n]) => {
            let v = text(n);
            let mut it = v.deref().iter();
            let mut out = String::from("next");
            for _ in 0..n + 2 {
                match it.next() {
                    Some(c) => out += &show([u64::from(u32::from(*c))]),
                    None => out += " none",
                }
            }
            out
        }
        ("get", &[n, a, b]) => {
            let v = text(n);
            let range = usize::try_from(a).expect("64 bits")..usize::try_from(b).expect("64 bits");
            let y = v.deref().get(range);
            option(y.map(|y| show(y.iter().map(|c| u64::from(u32::from(*c))))))
        }
        ("eq_array", &[i, v, j, w]) => (array(i, v) == array(j, w)).to_string(),
        ("eq_u8", &[a, b]) => {
            let byte = |x| u8::try_from(x).expect("a byte");
            (byte(a) == byte(b)).to_string()
        }
        _ => panic!("unknown operation: {op} {args:?}"),
    }
}

fn main() {
    for line in std::io::stdin().lines() {
        let line = line.expect("a line");
        let (input, _) = line.split_once(" = ").expect("a result");
        let (op, args) = input.split_once(' ').expect("arguments");
        let numbers: Vec<u64> = args.split(' ').map(|x| x.parse().expect("a number")).collect();
        println!("{op} {args} = {}", result(op, &numbers));
    }
}
