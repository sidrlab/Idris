// SPDX-License-Identifier: MPL-2.0
//! Recomputes with std every line of vectors.txt, which Rocq computed (VectorsGateA.v): reads
//! the lines, takes operation and arguments, prints them with its own result. ../build.sh
//! compares the two files. The same as ../../vectors/vectors.rs for the additions of W15.

const TEXT: [char; 4] = ['é', 'A', '€', '😀'];

/// The trait method, as the generic `agree` and `listed` call it.
fn eq<T: PartialEq>(x: T, y: T) -> String {
    PartialEq::eq(&x, &y).to_string()
}

fn scalar(x: u64) -> char {
    let x = u32::try_from(x).expect("32 bits");
    char::from_u32(x).expect("a scalar value")
}

fn boolean(x: u64) -> bool {
    match x {
        0 => false,
        1 => true,
        _ => panic!("not a bool: {x}"),
    }
}

fn result(op: &str, args: &[u64]) -> String {
    match (op, args) {
        ("eq_u64_trait", &[a, b]) => eq(a, b),
        ("eq_char", &[a, b]) => eq(scalar(a), scalar(b)),
        ("eq_bool", &[a, b]) => eq(boolean(a), boolean(b)),
        ("get_index", &[n, i]) => {
            let n = usize::try_from(n).expect("a length");
            let i = usize::try_from(i).expect("64 bits");
            TEXT[..n]
                .get(i)
                .map_or("none".into(), |c| format!("some {}", u32::from(*c)))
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
