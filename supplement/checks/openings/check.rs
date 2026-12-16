//! Exact open-face and long-face price checks for the entire low register.
//! The observation catalogue supplies only labels of incident roles and gauges.
//! No stored LP right sides, mixed terms or floating point data are used.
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
    BufReader::new(File::open(path).unwrap_or_else(|_| panic!("cannot open {path}")))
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
    let f = std::fs::read(k).unwrap_or_else(|_| panic!("cannot read {k}"));
    assert_eq!(f.len() % T::LEN, 0);
    f.chunks_exact(T::LEN).map(T::get).collect()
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
        let live = std::fs::read("selected.mask").unwrap();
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
type Label = [usize; 5];
const NONE: E = [BL; 6];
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
#[derive(Clone, Copy, Debug, Default)]
struct Place {
    u: usize,
    v: usize,
    after: bool,
    second: bool,
    chart: usize,
}
fn place(d: &Data, [k, i, p, q, _e]: Label) -> Place {
    let a = &d.a;
    if k == 80 {
        let [u, v, g] = d.edges[i].map(|t| t as U);
        let f = |t: usize, r: usize| {
            if t == r {
                a.next[t]
            } else {
                assert_eq!(a.prev[t], r);
                a.prev[t]
            }
        };
        Place {
            u: f(u, p),
            v: f(v, q),
            after: u != p,
            second: v != q,
            chart: g / 8,
        }
    } else {
        assert_eq!(k, 87);
        let (_, i, g) = d.mate(p as u32);
        let (_, j, h) = d.mate(q as u32);
        Place {
            u: if g < 48 { a.prev[i] } else { a.next[i] },
            v: if h < 48 { a.next[j] } else { a.prev[j] },
            after: g < 48,
            second: h >= 48,
            chart: d.prod[d.inv[g]][h],
        }
    }
}
fn textkey(t: &str) -> Label {
    let mut k = [0; 5];
    k[0] = t.as_bytes()[0] as U;
    for (i, p) in t.split_ascii_whitespace().skip(1).enumerate() {
        k[i + 1] = p.parse().unwrap();
    }
    k
}
fn ilabel(d: &Data, i: usize, mask: usize) -> Label {
    [73, d.a.who[i], i, mask, 0]
}
#[derive(Default)]
struct Coins {
    w: HashMap<Label, i128>,
    z: HashMap<(usize, Label), i128>,
    x: HashMap<(usize, bool, E), i128>,
    y: HashMap<Label, i128>,
    reach: Vec<E>,
}
impl Coins {
    fn init() -> Self {
        let mut c = Self {
            reach: read::<E>("reach.bin"),
            ..Self::default()
        };
        assert_eq!(c.reach[0], NONE);
        let mut amounts = load("wings.txt", DEN)
            .filter(|&((c, _), v)| matches!(c, b'X' | b'Y' | b'W' | b'Z') && v != 0)
            .collect::<HashMap<_, _>>();
        assert!(amounts.values().all(|&p| p > 0));
        for file in ["tt.txt", "exterior.txt"] {
            for l in lines(file) {
                let mut t = l.split_ascii_whitespace();
                let k = t.next().unwrap().as_bytes()[0];
                let i = t.next().unwrap().parse::<usize>().unwrap();
                let Some(v) = amounts.remove(&(k, i)) else {
                    continue;
                };
                match k {
                    b'W' => {
                        let label = textkey(&t.collect::<Vec<_>>().join(" "));
                        assert_eq!(label[0], 80);
                        assert!(c.w.insert(label, v).is_none());
                    }
                    b'Z' => {
                        let u = t.next().unwrap().parse::<usize>().unwrap();
                        let label = textkey(&t.collect::<Vec<_>>().join(" "));
                        assert!(c.z.insert((u, label), v).is_none());
                    }
                    b'X' => {
                        let q = words(&l);
                        let key = (q[1], !l.contains("-1"), to_e(&q[3..]));
                        assert!(c.x.insert(key, v).is_none());
                    }
                    b'Y' => {
                        let q = words(&l);
                        let label = std::array::from_fn(|j| q[1 + j]);
                        assert!(c.y.insert(label, v).is_none());
                    }
                    _ => unreachable!(),
                }
            }
        }
        assert!(amounts.is_empty(), "{:?}", amounts.iter().next());
        c
    }
    fn zfee(&self, slot: usize, after: bool, k: Label) -> i128 {
        self.z
            .get(&(slot * 2 + usize::from(!after), k))
            .copied()
            .unwrap_or(0)
    }
    fn xfee(&self, slot: usize, after: bool, w: E) -> i128 {
        self.x.get(&(slot, after, w)).copied().unwrap_or(0)
    }
    fn cost(&self, d: &Data, ch: &Ch, mut k: Label) -> i128 {
        let mut fee = 0;
        match k[0] {
            73 => {
                let i = k[2];
                if d.a.q[i] {
                    return 0;
                }
                let rec = self.reach[k[4]];
                k[4] = 0;
                for (u, up, bit) in [(i, true, 1), (d.a.next[i], false, 2)] {
                    fee += self.zfee(u, up, k);
                    if k[3] & bit != 0 {
                        fee += self.xfee(u, up, rec);
                    }
                }
            }
            80 => {
                if d.a.q[k[2]] {
                    return 0;
                }
                let Place {
                    u,
                    v,
                    after,
                    second,
                    chart: g,
                } = place(d, k);
                fee += self.zfee(u, after, k) + self.zfee(v, second, k)
                    - self.w.get(&k).copied().unwrap_or(0);
                if k[4] == 3 {
                    fee += self.xfee(u, after, sw(ch.act(g, ch.low[v])))
                        + self.xfee(v, second, sw(ch.act(d.inv[g], ch.low[u])))
                        - self.y.get(&k).copied().unwrap_or(0);
                }
            }
            87 => fee -= self.y.get(&k).copied().unwrap_or(0),
            _ => {}
        };
        fee
    }
}

impl Coins {
    fn verify(&self, d: &Data, ch: &Ch) {
        let a = &d.a;
        let mut tt = HashMap::<(usize, bool, usize), BTreeSet<(Label, E)>>::new();
        let mut ext = HashMap::<(usize, bool), BTreeSet<E>>::new();
        for (&key, _) in &self.w {
            let p = place(d, key);
            assert!(!a.q[key[2]] && matches!(key[4], 0 | 3));
            for (u, side) in [(p.u, !p.after), (p.v, !p.second)] {
                assert!(!a.q[if side { u } else { a.prev[u] }]);
                tt.entry((u, side, key[4] / 3)).or_default();
            }
        }
        for (&key, _) in &self.y {
            let p = place(d, key);
            assert!(key[0] == 80 && !a.q[key[2]] && key[4] == 3 || key[0] == 87 && key[4] == 1);
            for (u, side) in [(p.u, !p.after), (p.v, !p.second)] {
                assert!(!a.q[if side { u } else { a.prev[u] }]);
                ext.entry((u, side)).or_default();
            }
        }
        let mut wanted = vec![false; FOOT];
        for (&(u, _, _), _) in &tt {
            wanted[u] = true;
        }
        for (&(u, _), _) in &ext {
            wanted[u] = true;
        }

        for (k, &[u, v, h]) in d.edges.iter().enumerate().skip(1) {
            let u = u as usize;
            let v = v as usize;
            if d.live[k] == 0 {
                continue;
            }
            for roll in [true, false] {
                let other = roll == (h >= 384);
                let i = if roll { u } else { a.prev[u] };
                let j = if other { v } else { a.prev[v] };
                if a.q[i] {
                    continue;
                }
                let z = if roll { a.next[u] } else { i };
                let r = if other { a.next[v] } else { j };
                if !wanted[z] && !wanted[r] {
                    continue;
                }
                let g = h as U / 8;
                for (key, up, far, t) in [(z, !roll, r, g), (r, !other, z, d.inv[g])] {
                    let obs = sw(ch.act(t, ch.low[far]));
                    for mode in 0..2 {
                        if let Some(w) = tt.get_mut(&(key, up, mode)) {
                            w.insert(([80, k, i, j, 3 * mode], obs));
                        }
                    }
                    if let Some(w) = ext.get_mut(&(key, up)) {
                        w.insert(obs);
                    }
                }
            }
        }
        for (&(u, side, mode), opts) in tt.iter_mut() {
            let i = if side { u } else { a.prev[u] };
            for m in 0..4 {
                if (if side { m & 1 } else { m >> 1 }) == mode {
                    opts.insert((ilabel(d, i, m), NONE));
                }
            }
        }
        let mut obs = vec![false; FOOT];
        for l in lines("levels.txt") {
            let j = l
                .split_ascii_whitespace()
                .nth(1)
                .unwrap()
                .parse::<usize>()
                .unwrap();
            obs[j] = true;
        }
        let mut needs = HashMap::<E, Vec<(usize, bool, usize)>>::new();
        for (&(u, side), opts) in ext.iter_mut() {
            opts.insert(NONE);
            let i = if side { a.next[u] } else { a.prev[u] };
            if !obs[i] {
                continue;
            }
            for h in 0..96 {
                needs
                    .entry(ch.act(d.inv[h], sw(ch.low[i])))
                    .or_default()
                    .push((u, side, h));
            }
        }
        let mut traffic = 0usize;
        for s in input("high.txt") {
            let row = ch.extract(&s[5..]);
            let n = row.len();
            for (k, e) in row.iter().enumerate() {
                if let Some(need) = needs.get(e) {
                    for &(u, side, h) in need {
                        let extra = if side == (h < 48) {
                            (k + 1) % n
                        } else {
                            (k + n - 1) % n
                        };
                        let y = sw(ch.act(h, row[extra]));
                        let z = sw(ch.low[u]);
                        if side {
                            assert_eq!((y[1], y[2], ch.d.inv[y[3] as usize]), (z[0], z[1], z[5]));
                        } else {
                            assert_eq!((y[0], y[1], y[5]), (z[1], z[2], ch.d.inv[z[3] as usize]));
                        }
                        traffic += 1;
                        ext.get_mut(&(u, side)).unwrap().insert(y);
                    }
                }
            }
        }
        let mut tests = 0;
        let mut stopped = 0;
        let mut ties = 0;
        for (&key, &pay) in &self.w {
            let Place {
                u,
                v,
                after,
                second,
                chart: g,
            } = place(d, key);
            let mode = key[4] / 3;
            let base = [sw(ch.low[u]), sw(ch.act(g, ch.low[v]))];
            for &(ak, x1) in &tt[&(u, !after, mode)] {
                for &(bk, x2) in &tt[&(v, !second, mode)] {
                    tests += 1;
                    let mut seen = [BL; 36];
                    let mut feasible = true;
                    for e in base.into_iter().chain([x1, ch.act(g, x2)]) {
                        for &w in &e[..3] {
                            if w != BL {
                                for &(a, b) in &ch.d.words[w as U] {
                                    let t = (a * 6 + b) as usize;
                                    if seen[t] != BL && seen[t] != w {
                                        feasible = false;
                                    }
                                    seen[t] = w;
                                }
                            }
                        }
                    }
                    if feasible {
                        let amount = self.zfee(u, !after, ak) + self.zfee(v, !second, bk);
                        assert!(amount >= pay, "anchor{key:?} {ak:?} {bk:?}");
                        if amount == pay {
                            ties += 1;
                        }
                    } else {
                        stopped += 1;
                    }
                }
            }
        }
        println!(
            "TT {} anchors {} sides {tests} pairs {stopped} incompatible {ties} tight",
            self.w.len(),
            tt.len()
        );
        let tape = Tail::new();
        let mut count = 0;
        let mut excluded = 0;
        let mut tight = 0;
        for (&key, &pay) in &self.y {
            let Place {
                u,
                v,
                after,
                second,
                chart: g,
            } = place(d, key);
            for &p in &ext[&(u, !after)] {
                for &q in &ext[&(v, !second)] {
                    count += 1;
                    let mut path = vec![];
                    if p != NONE {
                        path.push(p);
                    }
                    path.extend([sw(ch.low[u]), sw(ch.act(g, ch.low[v]))]);
                    if q != NONE {
                        path.push(ch.act(g, q));
                    }
                    if after {
                        path.reverse();
                    }
                    let mut word = Vec::with_capacity(6);
                    if path[0][0] != BL {
                        word.push(path[0][0]);
                    }
                    for w in &path {
                        word.push(w[1]);
                    }
                    if path.last().unwrap()[2] != BL {
                        word.push(path.last().unwrap()[2]);
                    }
                    if tape.ok(ch, &word) {
                        let money = self.xfee(u, !after, p) + self.xfee(v, !second, q);
                        assert!(money >= pay, "key {key:?} {p:?} {q:?}");
                        if money == pay {
                            tight += 1;
                        }
                    } else {
                        excluded += 1;
                    }
                }
            }
        }
        println!(
            "exterior {} anchors {} sides {count} pairs {excluded} incompatible {tight} tight. Literal H extensions {traffic}",
            self.y.len(),
            ext.len()
        );
    }
}

#[derive(Default)]
struct Tail(HashMap<u128, Vec<(u64, bool)>>);
impl Tail {
    fn new() -> Self {
        let mut engine = Self::default();
        let mut n = 0;
        for code in 0..7776 {
            let mut vertices = [0usize; 6];
            let mut x = code;
            let mut valid = true;
            for i in 1..6 {
                vertices[i] = x % 6;
                x /= 6;
                if vertices[..i].contains(&vertices[i]) {
                    valid = false;
                    break;
                }
            }
            if !valid {
                continue;
            }
            for mask in 0..64 {
                let mut denied = 0u64;
                let mut valid = true;
                for i in 0..6 {
                    if mask >> i & 1 != 0 {
                        let a = vertices[i];
                        let b = vertices[(i + 1) % 6];
                        if a / 2 == b / 2 {
                            valid = false;
                            break;
                        }
                        denied |= 1 << (6 * a + b);
                        denied |= 1 << (6 * b + a);
                    }
                }
                if !valid {
                    continue;
                }
                n += 1;
                let mut tape = vec![];
                for &a in &vertices {
                    for b in 0..6 {
                        if a / 2 != b / 2 && denied >> (a * 6 + b) & 1 == 0 {
                            tape.push(a as u128 + 1);
                        }
                    }
                }
                for s in 0..tape.len() {
                    let mut k = 0u128;
                    for (j, &c) in tape.iter().cycle().skip(s).take(tape.len()).enumerate() {
                        k = k * 7 + c;
                        if j >= 2 {
                            engine
                                .0
                                .entry(k)
                                .or_default()
                                .push((denied, j + 1 == tape.len()));
                        }
                    }
                }
            }
        }
        assert_eq!(n, 4096);
        engine
    }
    fn match_slice(&self, ch: &Ch, w: &[u16], full: bool) -> bool {
        let mut k = 0u128;
        let mut used = 0u64;
        for &word in w {
            for &(x, y) in &ch.d.words[word as U] {
                let b = 1u64 << (6 * x + y);
                if used & b != 0 {
                    return false;
                }
                used |= b;
                k = k * 7 + x as u128 + 1;
            }
        }
        self.0.get(&k).is_some_and(|opts| {
            opts.iter()
                .any(|&(forbidden, total)| (!full || total) && forbidden & used == 0)
        })
    }
    fn ok(&self, ch: &Ch, w: &[u16]) -> bool {
        if w.len() < 3 || self.match_slice(ch, w, false) {
            return true;
        }
        for p in 4..w.len() {
            if w[p..] == w[..w.len() - p] && self.match_slice(ch, &w[..p], true) {
                return true;
            }
        }
        false
    }
}

include!("../../lib/openings/fees.rs");
include!("fees.rs");
include!("../../lib/openings/mixed.rs");
