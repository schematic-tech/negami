#![allow(unused)]
//! Boundary requirements for a low run of three with a fourth corner H or E.
//! The four-corner test supplies the opposite nonlow allowance.
thread_local! {static BASE:std::cell::RefCell<String>=std::cell::RefCell::new(String::new());}
fn home(name: &str) -> String {
    BASE.with(|s| format!("{}/{name}", s.borrow()))
}
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs::File,
    io::{BufRead, BufReader},
};
#[path = "../../lib/turns/support.rs"]
mod support;
use support::Dict;
type U = usize;
type E = [u16; 6];
type Rate = (u8, usize);
const UNIT: i128 = 179625600000;
const MULT: i128 = UNIT / 2395008;
const FOOT: usize = 654907;
const BILL: i128 = 2060000;
const ARM: i128 = 103;
const BL: u16 = 1296;
const RAW_EDGES: usize = 28997078;
fn lines(path: &str) -> impl Iterator<Item = String> + use<> {
    BufReader::new(File::open(home(path)).unwrap_or_else(|_| panic!("cannot open {path}")))
        .lines()
        .map(Result::unwrap)
}
fn input(path: &str) -> impl Iterator<Item = Vec<i64>> + use<> {
    lines(path).map(|s| {
        s.split_ascii_whitespace()
            .map(|t| t.parse().unwrap())
            .collect()
    })
}
fn words(x: &str) -> Vec<usize> {
    x.split(|c: char| !c.is_ascii_digit())
        .filter(|s| !s.is_empty())
        .map(|s| s.parse().unwrap())
        .collect()
}
fn to_e(w: &[usize]) -> E {
    assert_eq!(w.len(), 6);
    std::array::from_fn(|i| u16::try_from(w[i]).unwrap())
}
fn load(k: &str, denom: i128) -> impl Iterator<Item = (Rate, i128)> + use<> {
    let mut raw = lines(k);
    let unit = raw.next().unwrap().parse::<i128>().unwrap();
    assert_eq!(unit, denom);
    assert_eq!(UNIT % unit, 0);
    raw.map(move |s| {
        let mut t = s.split_ascii_whitespace();
        let label = t.next().unwrap().as_bytes()[0];
        let id = t.next().unwrap().parse::<usize>().unwrap();
        let v = t.next().unwrap().parse::<i128>().unwrap();
        assert!(t.next().is_none());
        ((label, id), v * (UNIT / unit))
    })
}
trait Decode {
    const LEN: usize;
    fn get(x: &[u8]) -> Self;
}
macro_rules! little {
    ($name:ty) => {
        impl Decode for $name {
            const LEN: usize = std::mem::size_of::<Self>();
            fn get(x: &[u8]) -> Self {
                Self::from_le_bytes(x[..Self::LEN].try_into().unwrap())
            }
        }
    };
}
little!(u16);
little!(u32);
little!(i32);
little!(i64);
little!(i128);
impl<T: Decode, const N: usize> Decode for [T; N] {
    const LEN: usize = T::LEN * N;
    fn get(x: &[u8]) -> Self {
        std::array::from_fn(|i| T::get(&x[T::LEN * i..]))
    }
}
fn read<T: Decode>(k: &str) -> Vec<T> {
    let f = std::fs::read(home(k)).unwrap_or_else(|_| panic!("cannot read {k}"));
    assert_eq!(f.len() % T::LEN, 0);
    f.chunks_exact(T::LEN).map(T::get).collect()
}
struct Qslot {
    i: u32,
    a: E,
    b: E,
    z: i32,
}
impl Decode for Qslot {
    const LEN: usize = 32;
    fn get(x: &[u8]) -> Self {
        Self {
            i: u32::get(x),
            a: E::get(&x[4..]),
            b: E::get(&x[16..]),
            z: i32::get(&x[28..]),
        }
    }
}
struct Nat {
    next: Vec<U>,
    prev: Vec<U>,
    who: Vec<U>,
    q: Vec<bool>,
    selected: Vec<bool>,
}
struct Data {
    a: Nat,
    edges: Vec<[u32; 3]>,
    dir: Vec<[u32; 2]>,
    live: Vec<u8>,
    prod: [[usize; 96]; 96],
    inv: [usize; 96],
    x: Vec<i64>,
    price: Vec<i64>,
    tag: Vec<u32>,
    gamma: HashMap<[u32; 3], i64>,
}
impl Data {
    fn build() -> Self {
        let mut selected = vec![false; 104290];
        for v in input("selected.txt") {
            assert_eq!(v.len(), 1);
            assert!(!std::mem::replace(&mut selected[v[0] as U], true));
        }
        assert_eq!(selected.iter().filter(|&&v| v).count(), 14004);
        let mut a = Nat {
            next: vec![],
            prev: vec![],
            who: vec![],
            q: vec![],
            selected,
        };
        for (k, row) in input("wide.rows").enumerate() {
            let n = (row.len() - 5) / 2;
            assert_eq!(row.len(), 2 * n + 5);
            assert!((4..=24).contains(&n));
            let start = a.q.len();
            for j in 0..n {
                a.next.push(start + (j + 1) % n);
                a.prev.push(start + (j + n - 1) % n);
                a.who.push(k);
                a.q.push(row[6 + 2 * j] == 1296);
            }
        }
        assert_eq!(a.q.len(), FOOT);
        assert_eq!(a.who.last(), Some(&104289));
        let slots = input("slots.txt").map(|v| v[0]).collect::<Vec<_>>();
        assert_eq!(slots.len(), FOOT);
        let gamma = input("gamma.txt")
            .map(|r| ([r[0] as u32, r[1] as u32, r[2] as u32], r[3]))
            .collect();
        let mut pairs = input("pairs.txt")
            .map(|r| ([r[0] as u32, r[1] as u32, r[2] as u32], (r[3], r[4] as u32)))
            .collect::<HashMap<_, _>>();
        let mut matrices = vec![];
        for x in 0..6 {
            for y in 0..6 {
                for z in 0..6 {
                    if x / 2 != y / 2 && y / 2 != z / 2 && z / 2 != x / 2 {
                        matrices.push([x, x ^ 1, y, y ^ 1, z, z ^ 1]);
                    }
                }
            }
        }
        let prod: [[usize; 96]; 96] = std::array::from_fn(|g| {
            std::array::from_fn(|h| {
                let res = matrices[h % 48].map(|j| matrices[g % 48][j]);
                matrices.iter().position(|x| *x == res).unwrap() + 48 * ((g / 48) ^ (h / 48))
            })
        });
        let inv = std::array::from_fn(|g| prod[g].iter().position(|&h| h == 0).unwrap());
        let mut edges = read::<[u32; 3]>("wide.edges");
        assert_eq!(edges.len(), RAW_EDGES + 2);
        edges.remove(0);
        let live = std::fs::read(home("selected.mask")).unwrap();
        assert_eq!(live.len(), edges.len());
        assert_eq!(live[0], 0);
        assert_eq!(live.iter().filter(|&&k| k == 1).count(), 1_159_587);
        assert!(live.iter().all(|&x| x <= 1));
        let mut dir = vec![[0u32; 2]; edges.len()];
        let mut tag = vec![0u32; edges.len()];
        let mut price = vec![0i64; edges.len()];
        for (j, &[i, k, z]) in edges.iter().enumerate().skip(1) {
            let f = z / 8;
            let same = i == k && inv[f as usize] == f as usize;
            let id = 2 * j as u32;
            dir[j] = [id, id + u32::from(!same)];
            if let Some((p, t)) = pairs.remove(&[i, k, f]) {
                price[j] = p;
                tag[j] = t;
            }
            if live[j] != 0 {
                assert!(a.selected[a.who[i as U]] && a.selected[a.who[k as U]]);
            }
        }
        assert!(pairs.is_empty());
        Self {
            a,
            edges,
            dir,
            live,
            prod,
            inv,
            x: slots,
            tag,
            price,
            gamma,
        }
    }
    fn cost(&self, i: u32, [p, q]: [u32; 2]) -> i64 {
        let u = self.tag[(p / 2) as U];
        let v = self.tag[(q / 2) as U];
        if self.a.q[i as U] || u == 0 && v == 0 {
            self.x[i as U]
        } else {
            self.gamma[&[i, u, v]]
        }
    }
    fn mate(&self, p: u32) -> (u32, usize, usize) {
        let k = p as U / 2;
        let side = p as U % 2;

        assert_eq!(self.dir[k][side], p);
        let g = (self.edges[k][2] / 8) as U;
        (
            self.dir[k][1 - side],
            self.edges[k][1 - side] as U,
            if side == 0 { g } else { self.inv[g] },
        )
    }
}
fn sw([a, b, c, d, e, f]: E) -> E {
    [d, e, f, a, b, c]
}
struct Ch {
    d: Dict,
    low: Vec<E>,
}
impl Ch {
    fn build() -> Self {
        let mut d = Dict::new();
        d.inv.push(BL);
        d.rev.push(BL);
        for r in &mut d.maps {
            r.push(BL);
        }
        let mut res = Self { d, low: vec![] };
        for row in input("wide.rows") {
            res.low.extend(res.extract(&row[5..]));
        }
        assert_eq!(res.low.len(), FOOT);
        res
    }
    fn extract(&self, q: &[i64]) -> Vec<E> {
        let n = q.len() / 2;
        let (t, y) = (
            |i: usize| q[2 * (i % n)] as u16,
            |i: usize| q[2 * (i % n) + 1] as u16,
        );
        (0..n)
            .map(|i| {
                [
                    if y(i + n - 1) == BL { BL } else { t(i + n - 1) },
                    t(i),
                    if y(i) == BL { BL } else { t(i + 1) },
                    y(i),
                    self.d.inv[t(i) as U],
                    self.d.inv[y(i + n - 1) as U],
                ]
            })
            .collect()
    }
    fn act(&self, g: usize, mut e: E) -> E {
        if g >= 48 {
            e.swap(0, 2);
            e.swap(3, 5);
            e = e.map(|u| self.d.rev[u as usize]);
        }
        e.map(|u| self.d.maps[g % 48][u as usize])
    }
}
const NONE: E = [BL; 6];
const DEN: i128 = 28_800_000;
const TWICE: i128 = 2 * UNIT;
const SCALE: i128 = TWICE / DEN;
const NEVER: i128 = -(1i128 << 120);
#[derive(Clone, Copy)]
struct Arm {
    center: u32,
    slot: u32,
    band: u32,
    inv: u8,
    low: E,
    ready: [i128; 2],
}
pub struct WPrices {
    arms: Vec<Arm>,
    by: Vec<u32>,
    center: Vec<[i128; 2]>,
    charges: HashMap<[u32; 3], i128>,
    fees: AngleFees,
    marked: Vec<bool>,
    data: Ch,
    bands: Vec<Vec<(E, i64)>>,
    default: Vec<i64>,
}
impl WPrices {
    pub fn load(dir: &str) -> Self {
        BASE.with(|v| *v.borrow_mut() = dir.to_owned());
        let d = Data::build();
        let data = Ch::build();
        let a = &d.a;
        let y = read::<i128>("prices.Y");
        let p = read::<i128>("prices.P");
        let rates = load("duty.txt", DEN).collect::<HashMap<_, _>>();
        let get = |c: u8, k: usize| rates.get(&(c, k)).copied().unwrap_or_default();
        let mut v = vec![0; 2 * FOOT];
        let mut o = vec![0; 2 * FOOT];
        for ((c, i), t) in load("values.txt", DEN) {
            if c == b'V' && i < v.len() {
                v[i] = t;
            }
            if c == b'v' && i < o.len() {
                o[i] = t;
            }
        }
        let fees = AngleFees::load(&d);
        let mut hot = vec![false; a.selected.len()];
        for row in input("statall") {
            hot[row[0] as usize] = true;
        }
        let mut direct = vec![false; FOOT];
        for row in input("active.direct") {
            direct[row[0] as usize] = true;
        }
        let mut marked = vec![false; FOOT];
        let mut charges = HashMap::new();
        for t in input("active.req") {
            let key = t[0] as usize;
            if !(500000000..600000000).contains(&key) {
                continue;
            }
            let addr = [t[5] as u32, t[6] as u32, t[7] as u32];
            marked[addr[0] as usize] = true;
            assert!(
                charges
                    .insert(addr, TWICE * i128::from(t[4]) + 2 * get(b'b', key))
                    .is_none()
            );
        }
        let center = (0..FOOT)
            .map(|i| {
                [
                    2 * y[i] - (BILL + 547) * TWICE,
                    2 * y[i] + (i128::from(d.x[i]) - BILL - 32700000 - 174166) * TWICE,
                ]
            })
            .collect();
        let mut bands = vec![vec![]; 2 * FOOT];
        let mut default = vec![0i64; 2 * FOOT];
        let mut has = vec![false; 2 * FOOT];
        for r in input("bands.txt") {
            let b = 2 * r[0] as usize + r[1] as usize;
            let e = std::array::from_fn(|j| u16::try_from(r[2 + j]).unwrap());
            if e == NONE {
                assert!(!has[b]);
                has[b] = true;
                default[b] = r[8];
            } else {
                bands[b].push((e, r[8]));
            }
        }
        for w in &mut bands {
            w.sort_unstable_by_key(|r| r.0);
            assert!(!w.windows(2).any(|q| q[0].0 == q[1].0));
        }
        let mut by = vec![u32::MAX; 4 * d.edges.len()];
        let list = read::<[u32; 3]>("w248.arms");
        let mut arms = Vec::with_capacity(list.len());
        for [ii, code, side] in list {
            let (i, c, s) = (ii as usize, code as usize, side as usize);
            assert!(s < 2 && a.q[i]);
            let start = d.edges[c / 2][c % 2] as usize;
            assert_eq!(start, if s == 0 { i } else { a.next[i] });
            let (_, j, g) = d.mate(code);
            let up = (g < 48) == (s == 0);
            let u = if up { a.prev[j] } else { a.next[j] };
            let k = if up { u } else { j };
            let band = 2 * u + usize::from(up);
            assert!(a.q[k]);
            let who = a.who[u];
            let active = a.selected[who];
            if active {
                assert!(has[band], "missing band {band}");
            }
            let sign = if (c % 2 == 0 || d.edges[c / 2][2] >= 384) == (s == 0) {
                1i128
            } else {
                -1
            };
            let common = 2 * (y[k] + sign * p[c / 2]) - BILL * UNIT;
            let h = common
                - if hot[who] { get(b'b', u) } else { 0 }
                - if direct[u] {
                    get(b'b', 710000000 + u)
                } else {
                    0
                };
            let mut e = common + TWICE * (i128::from(d.x[k]) + sign * i128::from(d.price[c / 2]))
                - if hot[who] {
                    get(b'e', u)
                } else {
                    1657500 * UNIT
                };
            let level = if active { v[FOOT + u] } else { o[2 * u + 1] };
            e += if up { 2 * level } else { -2 * level };
            let low = sw(data.act(g, data.low[u]));
            let old = std::mem::replace(&mut by[2 * c + s], arms.len() as u32);
            assert_eq!(old, u32::MAX);
            arms.push(Arm {
                center: ii,
                slot: u as u32,
                band: band as u32,
                inv: d.inv[g] as u8,
                low,
                ready: [h, e],
            });
        }
        Self {
            arms,
            by,
            center,
            charges,
            fees,
            marked,
            data,
            bands,
            default,
        }
    }
    #[inline]
    fn read_arm(&self, i: usize, k: usize, t: usize) -> &Arm {
        let a = &self.arms[self.by[2 * k + t] as usize];
        assert_eq!(a.center as usize, i);
        a
    }
    #[inline]
    fn sup(&self, u: &Arm, v: &Arm) -> i64 {
        let id = u.band as usize;
        let w = &self.bands[id];
        if w.is_empty() {
            return self.default[id];
        }
        let record = self.data.act(u.inv as usize, v.low);
        match w.binary_search_by_key(&record, |p| p.0) {
            Ok(j) => w[j].1,
            Err(_) => self.default[id],
        }
    }
    #[inline]
    pub fn targeted(&self, i: usize, p: usize, q: usize) -> bool {
        self.marked[i] && self.charges.contains_key(&[i as u32, p as u32, q as u32])
    }
    #[inline]
    pub fn required(&self, i: usize, p: usize, q: usize, ext: bool) -> i128 {
        let l = self.read_arm(i, p, 0);
        let r = self.read_arm(i, q, 1);
        let e = usize::from(ext);
        let mut amount = self.center[i][e] + l.ready[e] + r.ready[e];
        if ext {
            for arm in [l,r] {
                amount += 2 * self.fees.get(arm.slot as usize, arm.band % 2 == 1, [i,p,q]);
            }
        } else {
            let a = self.sup(l, r);
            let b = self.sup(r, l);
            if a == i64::MIN || b == i64::MIN {
                return NEVER;
            }
            amount += SCALE * (i128::from(a) + i128::from(b));
            if self.marked[i] {
                amount -= self
                    .charges
                    .get(&[i as u32, p as u32, q as u32])
                    .copied()
                    .unwrap_or(0);
            }
        }
        amount
    }
}

include!("fees.rs");
