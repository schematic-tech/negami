//! Rebuild the ordered incidence stream, including all prices, from
//! the two owner registers, the word language and the price data.
//! Only the independent cross-prices modules are used for price lookups.
use std::{
    array::from_fn as arr,
    collections::{HashMap as Map, HashSet as Set},
    fs::{File, read_to_string},
    hash::Hash,
    io::{BufReader, Read, Seek, SeekFrom},
    ops::Range,
    path::Path,
};

type W = u16;
type R = [W; 6];
type S = [R; 2];
type K = [R; 3];
type C = [R; 4];
type J = [R; 5];
type V = i64;
const BL: W = 1296;
const D: V = 199584000000000;
const T: V = 45737200000;
const Q: V = 87041200000;
const B0: V = 85 * D / 1000;
const TOLL: V = 38 * D / 1000;
const L0: V = 2782000000;

fn input(root: &Path, file: &str) -> String {
    read_to_string(root.join(file)).unwrap()
}
fn val<T: Eq + Hash>(m: &Map<T, V>, k: T) -> V {
    m.get(&k).copied().unwrap_or(0)
}
fn add<T: Eq + Hash>(m: &mut Map<T, V>, k: T, v: V) {
    if let Some(old) = m.insert(k, v) {
        assert_eq!(old, v);
    }
}
fn raise<T: Eq + Hash>(m: &mut Map<T, V>, k: T, v: V) {
    let p = m.entry(k).or_default();
    *p = (*p).max(v);
}
fn x([a, b, c, d, e, f]: R) -> R {
    [d, e, f, a, b, c]
}
fn other([u, v, w, l, b]: J) -> J {
    [x(u), b, x(l), x(w), v]
}

// Some of the local inequalities in the independent price verifier
// are separate checks. Here we need only its geometry, tables and defaults.
#[allow(dead_code)]
mod directed {
    use super::*;
    include!("../../cross/prices/geometry.rs");
    include!("../../cross/prices/tables.rs");
    include!("amounts.rs");
    include!("scan.rs");

    pub(super) fn verify(root: &Path, workers: usize) {
        let o = Geo::new(&root.join("base/language-tables"));
        let data = root.join("d");
        let mut q = Tables::read(&o, &data);
        q.arms(&o);
        q.patha(&o);
        q.pathb(&o);
        let slots = register(&o, &q, &data);
        let tape = root.join("arms/audit/high/edges.bin");
        compare(&o, &q, &slots, &tape, workers);
        println!("Independent incidence stream PASS");
    }
}
fn main() {
    let arg: Vec<_> = std::env::args().collect();
    assert_eq!(arg.len(), 3);
    let workers = arg[2].parse::<usize>().unwrap();
    assert!((1..=16).contains(&workers));
    directed::verify(Path::new(&arg[1]), workers);
}
