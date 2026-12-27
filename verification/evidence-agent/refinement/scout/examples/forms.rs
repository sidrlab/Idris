//! Other forms of a first-match search, to see which of them Aeneas translates.
//! Not a part of the slice: changing `lookup` is the owner's decision.

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Id(pub [u8; 32]);

pub struct Rec {
    pub id: Id,
    pub txt: Vec<char>,
}

pub fn f_for(k: Id, x: &Vec<Rec>) -> Option<&Rec> {
    for e in x.iter() {
        if e.id == k {
            return Some(e);
        }
    }
    None
}

/// The loop of `slice::Iter::find` in std, with the predicate inlined.
pub fn f_while_next(k: Id, x: &Vec<Rec>) -> Option<&Rec> {
    let mut it = x.iter();
    while let Some(e) = it.next() {
        if e.id == k {
            return Some(e);
        }
    }
    None
}

pub fn f_get(k: Id, x: &[Rec]) -> Option<&Rec> {
    let mut i: usize = 0;
    while let Some(e) = x.get(i) {
        if e.id == k {
            return Some(e);
        }
        i = i.checked_add(1)?;
    }
    None
}

pub fn f_position(k: Id, x: &[Rec]) -> Option<&Rec> {
    let i = x.iter().position(|e| e.id == k)?;
    x.get(i)
}

pub fn f_split(k: Id, x: &[Rec]) -> Option<&Rec> {
    match x.split_first() {
        None => None,
        Some((e, r)) => {
            if e.id == k {
                Some(e)
            } else {
                f_split(k, r)
            }
        }
    }
}
