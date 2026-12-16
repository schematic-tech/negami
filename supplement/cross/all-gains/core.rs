// Directed frames and integer table lookups for exhaustive face checks.
// Geometry and the elementary table decoder are adapted from the
// independent cross/prices implementation.
use std::{
    array::from_fn as arr,
    collections::{HashMap as Map, HashSet as Set},
    fs::{File, read_to_string},
    hash::Hash,
    io::{BufRead, BufReader},
    path::Path,
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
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
const U: V = 2395008;
const BETA: V = 15849001;
const LOW: usize = 654907;
const HIGH: usize = 3463089;
const RAW: usize = 28997078;
const SENT: V = 1 << 59;
const EMPTY: V = i64::MAX;
const MAX32: V = i32::MAX as V;

fn input(root: &Path, name: &str) -> String {
    read_to_string(root.join(name)).unwrap()
}
fn lines(root: &Path, name: &str) -> impl Iterator<Item = String> + use<> {
    BufReader::new(File::open(root.join(name)).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn rows(root: &Path, name: &str) -> impl Iterator<Item = Vec<V>> + use<> {
    lines(root, name).map(|s| {
        s.split_ascii_whitespace()
            .map(|x| x.parse().unwrap())
            .collect()
    })
}
fn integers(root: &Path, name: &str, length: usize) -> Vec<V> {
    let v = rows(root, name).map(|r| r[0]).collect::<Vec<_>>();
    assert_eq!(v.len(), length);
    v
}
fn binary(root: &Path, name: &str, bytes: usize) -> Vec<u8> {
    let v = std::fs::read(root.join(name)).unwrap();
    assert_eq!(v.len(), bytes, "length of {name}");
    v
}
fn u32_at(a: &[u8], j: usize) -> usize {
    u32::from_le_bytes(a[4 * j..4 * j + 4].try_into().unwrap()) as usize
}
fn i32_at(a: &[u8], j: usize) -> V {
    i32::from_le_bytes(a[4 * j..4 * j + 4].try_into().unwrap()) as V
}
fn i64_at(a: &[u8], j: usize) -> V {
    V::from_le_bytes(a[8 * j..8 * j + 8].try_into().unwrap())
}
fn rec_at(a: &[u8]) -> R {
    arr(|j| W::from_le_bytes(a[2 * j..2 * j + 2].try_into().unwrap()))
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

fn sweep<const N: usize>(
    jobs: usize,
    n: usize,
    step: usize,
    task: impl Fn(usize, usize, &mut [u64; N]) + Sync,
) -> [u64; N] {
    assert!(jobs > 0 && jobs <= 12 && step > 0);
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        let mut h = vec![];
        for _ in 0..jobs {
            h.push(scope.spawn(|| {
                let mut counts = [0u64; N];
                loop {
                    let start = next.fetch_add(step, Relaxed);
                    if start >= n {
                        break;
                    }
                    task(start, (start + step).min(n), &mut counts);
                }
                counts
            }));
        }
        let mut total = [0u64; N];
        for worker in h {
            for (a, b) in total.iter_mut().zip(worker.join().unwrap()) {
                *a += b
            }
        }
        total
    })
}

#[derive(Copy, Clone)]
struct Slot {
    key: R,
    prev: usize,
    next: usize,
    owner: usize,
    tag: i32,
}
struct Low {
    slots: Vec<Slot>,
    turn: Vec<V>,
    edges: Vec<u8>,
    side: Vec<u8>,
    grant: Vec<u8>,
    fee: Vec<(i32, u32)>,
    gamma: Map<[usize; 3], V>,
    selected: Vec<bool>,
}
impl Low {
    fn new(d: &Path, o: &Geo) -> Self {
        let mut slots = Vec::with_capacity(LOW);
        let selected = rows(d, "selected.txt")
            .map(|a| a[0] as usize)
            .collect::<Set<_>>();
        let mut sel = vec![];
        for (owner, row) in rows(d, "wide.rows").enumerate() {
            let (_, tag, words) = decode(&row);
            let s = o.slots(&words);
            let n = s.len();
            let start = slots.len();
            for (i, key) in s.into_iter().enumerate() {
                slots.push(Slot {
                    key,
                    tag,
                    prev: start + (n + i - 1) % n,
                    next: start + (i + 1) % n,
                    owner,
                });
                sel.push(selected.contains(&owner));
            }
        }
        assert_eq!(slots.len(), LOW);
        let turn = integers(d, "slots.txt", LOW);
        let edges = binary(d, "wide.edges", 12 * (RAW + 2));
        let side = binary(d, "wide.sides", 16 * (RAW + 1));
        let grant = binary(d, "wide.grants", 8 * (RAW + 1));
        let gamma = rows(d, "gamma.txt")
            .map(|r| ([r[0] as usize, r[1] as usize, r[2] as usize], r[3]))
            .collect();
        let mut fees = rows(d, "pairs.txt")
            .map(|v| {
                let z: [V; 5] = v.try_into().unwrap();
                (
                    [z[0] as usize, z[1] as usize, z[2] as usize],
                    (i32::try_from(z[3]).unwrap(), u32::try_from(z[4]).unwrap()),
                )
            })
            .collect::<Map<_, _>>();
        let mut fee = vec![(0i32, 0u32); RAW + 1];
        assert_eq!(arr(|j| u32_at(&edges, j)), [104290, LOW, RAW + 1, 0, 0, 0]);
        for (k, c) in fee.iter_mut().enumerate().skip(1) {
            let [i, j, b] = arr(|t| u32_at(&edges, 3 * (k + 1) + t));
            let f = b / 8;
            assert_eq!(x(slots[i].key), o.act(f, slots[j].key));
            let mask = usize::from(slots[i].key[0] == BL) + 2 * usize::from(slots[i].key[2] == BL);
            assert_eq!(mask, b & 3);
            if i == j {
                assert_eq!(o.inverse(f), f);
            }
            assert_eq!(b & 4 != 0, i == j && f < 48);
            if let Some(p) = fees.remove(&[i, j, f]) {
                *c = p;
            }
            if b & 4 != 0 {
                assert_eq!(c.0, 0);
            }
        }
        assert!(fees.is_empty());
        Self {
            slots,
            turn,
            edges,
            side,
            grant,
            fee,
            gamma,
            selected: sel,
        }
    }
    fn raw(&self, k: usize) -> [usize; 3] {
        arr(|t| u32_at(&self.edges, 3 * (k + 1) + t))
    }
    fn valid(&self, k: usize) -> bool {
        self.field(2 * k) != EMPTY
    }
    fn field(&self, t: usize) -> V {
        i64_at(&self.side, t)
    }
    fn grant(&self, k: usize) -> V {
        i64_at(&self.grant, k)
    }
    fn view(&self, i: usize) -> C {
        let s = self.slots[i];
        let t = self.slots[s.next];
        [
            x(s.key),
            t.key,
            self.slots[s.prev].key,
            self.slots[t.next].key,
        ]
    }
    fn prev(&self, i: usize) -> usize {
        self.slots[i].prev
    }
    fn next(&self, i: usize) -> usize {
        self.slots[i].next
    }
    fn e(&self, i: usize) -> R {
        self.slots[i].key
    }
    fn marked(&self, i: usize) -> bool {
        self.e(i)[2] == BL
    }
    fn tag(&self, i: usize) -> i32 {
        self.slots[i].tag
    }
    fn xd(&self, k: usize, b: usize) -> V {
        let p = self.fee[k].0 as V;
        if b == 0 { p } else { -p }
    }
    fn at_turn(&self, i: usize, b: usize) -> usize {
        if b == 0 { i } else { self.prev(i) }
    }
    fn exposed(&self, i: usize, b: usize) -> usize {
        if b == 0 { self.next(i) } else { self.prev(i) }
    }
    fn tagged(&self, i: usize, b: usize, t: u32) -> V {
        let turn = self.at_turn(i, b);
        if t == 0 {
            return self.turn[turn];
        }
        if b == 0 {
            self.gamma[&[turn, t as usize, 0]]
        } else {
            self.gamma[&[turn, 0, t as usize]]
        }
    }
}
fn decode(a: &[V]) -> (V, i32, Vec<W>) {
    let (s, t) = (a[0], i32::try_from(a[1]).unwrap());
    assert!((13..=53).contains(&a.len()) && a.len() % 2 == 1);
    let v = a[5..]
        .iter()
        .map(|&w| W::try_from(w).unwrap())
        .collect::<Vec<_>>();
    (s, t, v)
}
fn view(s: &[R], i: usize) -> C {
    let n = s.len();
    [x(s[i]), s[(i + 1) % n], s[(i + n - 1) % n], s[(i + 2) % n]]
}
impl Geo {
    fn inverse(&self, h: usize) -> usize {
        self.inv[h % 48] + (h / 48) * 48
    }
    fn act(&self, h: usize, r: R) -> R {
        if h < 48 {
            self.tr(r, h)
        } else {
            self.tr(self.i(r), h - 48)
        }
    }
    fn act_view(&self, h: usize, c: C) -> C {
        let w = if h < 48 { c } else { self.mirror_c(c) };
        w.map(|r| self.tr(r, h % 48))
    }
}
struct Search<'a> {
    o: &'a Geo,
    d: &'a Path,
    low: &'a Low,
    jobs: usize,
}
fn starts<T>(v: &[T], eq: impl Fn(&T, &T) -> bool) -> Vec<usize> {
    let mut a = vec![0];
    for j in 1..v.len() {
        if !eq(&v[j - 1], &v[j]) {
            a.push(j);
        }
    }
    a.push(v.len());
    a
}
