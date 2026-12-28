//! Compare requested and proved obligation names in any order.
//! Pass the requested names, a single -- separator, then the proved names.
//! A missing, duplicate or unexpected name invalidates the result.
#![forbid(unsafe_code)]
use std::collections::BTreeSet;

pub(crate) fn complete(names: impl Iterator<Item = String>) -> bool {
    let mut pending = BTreeSet::new();
    let mut checking = false;
    for name in names {
        if name.is_empty() {
            return false;
        }
        if name == "--" {
            if checking || pending.is_empty() {
                return false;
            }
            checking = true;
        } else if checking {
            if !pending.remove(&name) {
                return false;
            }
        } else if !pending.insert(name) {
            return false;
        }
    }
    checking && pending.is_empty()
}

fn main() {
    if complete(std::env::args().skip(1)) {
        println!("complete");
    } else {
        println!("incomplete");
    }
}
