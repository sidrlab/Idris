// SPDX-License-Identifier: MPL-2.0
//! Recomputes with std every line of vectors.txt, which Rocq computed (VectorsAdmitQ.v): reads
//! the lines, takes operation and arguments, prints them with its own result. ../build.sh
//! compares the two files. The same as ../../vectors/vectors.rs for the additions of W13.

use std::cmp::Ordering;

fn show(xs: impl IntoIterator<Item = u64>) -> String {
    xs.into_iter().map(|x| format!(" {x}")).collect()
}

fn option(x: Option<String>) -> String {
    x.map_or("none".into(), |x| format!("some{x}"))
}

fn ordering(x: Ordering) -> String {
    match x {
        Ordering::Less => " less",
        Ordering::Equal => " equal",
        Ordering::Greater => " greater",
    }
    .into()
}

fn byte(x: u64) -> u8 {
    u8::try_from(x).expect("a byte")
}

fn array(at: u64, value: u64) -> [u8; 32] {
    let mut bytes: [u8; 32] = std::array::from_fn(|i| i as u8);
    bytes[at as usize] = byte(value);
    bytes
}

fn result(op: &str, args: &[u64]) -> String {
    match (op, args) {
        ("checked_sub", &[a, b]) => option(a.checked_sub(b).map(|x| show([x]))),
        ("lt_u64", &[a, b]) => (a < b).to_string(),
        ("gt_u64", &[a, b]) => (a > b).to_string(),
        ("u64_max", &[]) => show([u64::MAX]),
        ("literal_u8", &[0]) => show([u64::from(0u8)]),
        ("literal_u8", &[15]) => show([u64::from(15u8)]),
        ("literal_u8", &[255]) => show([u64::from(255u8)]),
        ("vec_push", &[n]) => {
            let mut v: Vec<u64> = Vec::new();
            for i in 0..n {
                v.push(i * i);
            }
            format!("len {} of{}", v.len(), show(v))
        }
        ("empty_slice", &[]) => {
            let s: &[char] = &[];
            let first = s.iter().next();
            format!("len {} {}", s.len(), first.map_or(" none", |_| " some"))
        }
        ("cmp_u8", &[a, b]) => ordering(byte(a).cmp(&byte(b))),
        ("partial_cmp_u8", &[a, b]) => option(byte(a).partial_cmp(&byte(b)).map(ordering)),
        ("cmp_array", &[i, v, j, w]) => ordering(array(i, v).cmp(&array(j, w))),
        ("eq_ref_u8", &[a, b]) => {
            let (x, y): (&u8, &u8) = (&byte(a), &byte(b));
            (x == y).to_string()
        }
        ("eq_ref_array", &[i, v, j, w]) => {
            let (x, y): (&[u8; 32], &[u8; 32]) = (&array(i, v), &array(j, w));
            (x == y).to_string()
        }
        _ => panic!("unknown operation: {op} {args:?}"),
    }
}

fn main() {
    for line in std::io::stdin().lines() {
        let line = line.expect("a line");
        let (input, _) = line.split_once(" = ").expect("a result");
        let mut words = input.split(' ');
        let op = words.next().expect("an operation");
        let args: Vec<u64> = words.map(|x| x.parse().expect("a number")).collect();
        println!("{input} = {}", result(op, &args));
    }
}
