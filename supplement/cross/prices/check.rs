//! Directed check of the first and D4 price tables.
//! The only geometric input is the regenerated word and window language.
use std::{
    array::from_fn as arr,
    collections::{HashMap as Map, HashSet as Set},
    fs::read_to_string,
    hash::Hash,
    path::Path,
};

// W is a word number, R is a record and S is a step. K is used for
// end keys and other triples. C stores four records in the order
// (u,v,l,r) at a corner or (u,v,w,l) for a single arm. J is a join.
// V represents a signed price in the integer units of the tables.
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
fn add<T: Eq + Hash + std::fmt::Debug>(m: &mut Map<T, V>, k: T, v: V) {
    if let Some(old) = m.insert(k, v) {
        assert_eq!(old, v)
    }
}
fn raise<T: Eq + Hash>(m: &mut Map<T, V>, k: T, v: V) {
    let p = m.entry(k).or_default();
    *p = (*p).max(v)
}
fn x([a, b, c, d, e, f]: R) -> R {
    [d, e, f, a, b, c]
}
fn other([u, v, w, l, b]: J) -> J {
    [x(u), b, x(l), x(w), v]
}

include!("geometry.rs");
include!("tables.rs");
include!("triangles.rs");

fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    assert_eq!(args.len(), 4);
    let data = Path::new(&args[1]);
    let language = Path::new(&args[2]);
    let workers = args[3].parse::<usize>().unwrap();
    assert!(workers > 0);
    let o = Geo::new(language);
    let mut q = Tables::read(&o, data);
    q.guard(&o);
    q.arms(&o);
    q.patha(&o);
    q.pathb(&o);
    q.contacts(&o);
    let z = q.owners(&o, data);
    q.doubly(&o, &z);
    q.lowhigh(&o, &z, data);
    Faces::new(&o, &q, &z).run(&o, &q, workers);
    println!("PASS");
}
