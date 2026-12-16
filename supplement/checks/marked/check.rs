// Independent exact check of the marked and long walk bounds.
// The physical triple and four-word projections are inputs.
// No price reader, ring, alignment or arithmetic from the older ledgers.
#[allow(dead_code)]
#[path = "../../lib/quads/pricer.rs"]
mod four;
#[allow(dead_code)]
#[path = "../../lib/triples/pricer.rs"]
mod triple;
use std::{
    collections::{HashMap, HashSet},
    fs::File,
    io::{BufRead, BufReader},
};
type I = i64;
type E = [u16; 6];
type A = [u32; 2];
type J = [u32; 3];
const D: I = 199584000000000;
const T: I = 38 * (D / 1000);
const Z: I = 85 * (D / 1000);
const PENT: I = 389897680506708;
const Q: I = 87041200000;
const BL: u16 = 1296;
const U: I = 2395008;
const LOW: I = -1_000_000_000_000_000_000;
fn lines(dir: &str, name: &str) -> impl Iterator<Item = String> + use<> {
    BufReader::new(File::open(format!("{dir}/{name}")).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn add<K: std::hash::Hash + Eq>(a: &mut HashMap<K, I>, k: K, v: I) {
    if let Some(w) = a.insert(k, v) {
        assert_eq!(w, v)
    }
}
fn x([a, b, c, d, e, f]: E) -> E {
    [d, e, f, a, b, c]
}
struct Data {
    perm: Vec<Vec<u16>>,
    star: Vec<u16>,
    bar: Vec<u16>,
    inverse: [usize; 48],
    pairs: Vec<bool>,
    triples: HashSet<[u16; 3]>,
    fours: HashSet<[u16; 4]>,
}
impl Data {
    fn new() -> Self {
        let mut words = vec![];
        let mut star = vec![];
        for l in
            include_str!("../../generated/dictionary.tsv").lines()
        {
            let mut s = l.split('\t');
            assert_eq!(s.next().unwrap().parse::<usize>().unwrap(), words.len());
            star.push(s.next().unwrap().parse::<u16>().unwrap());
            let d = l.split_once('[').unwrap().1.split_once(']').unwrap().0;
            let w = d
                .bytes()
                .filter(u8::is_ascii_digit)
                .map(|v| v - b'0')
                .collect::<Vec<_>>();
            assert!(w.iter().all(|&v| v < 6) && w.len() % 2 == 0);
            words.push(w.chunks_exact(2).map(|v| [v[0], v[1]]).collect::<Vec<_>>());
        }
        let index = words
            .iter()
            .enumerate()
            .map(|(i, w)| (w.clone(), i as u16))
            .collect::<HashMap<_, _>>();
        assert_eq!((words.len(), index.len()), (1296, 1296));
        let mut bar = vec![];
        for (i, w) in words.iter().enumerate() {
            assert_eq!(
                star[i],
                index[&w.iter().rev().map(|[a, b]| [*b, *a]).collect::<Vec<_>>()]
            );
            bar.push(index[&w.iter().rev().copied().collect::<Vec<_>>()]);
        }
        bar.push(BL);
        star.push(BL);
        let mut perm = vec![];
        for i in 0..6u8 {
            for j in 0..6u8 {
                for k in 0..6u8 {
                    let p = [i, i ^ 1, j, j ^ 1, k, k ^ 1];
                    if p.iter().copied().collect::<HashSet<_>>().len() != 6 {
                        continue;
                    }
                    let mut a = words
                        .iter()
                        .map(|w| {
                            index[&w
                                .iter()
                                .map(|e| e.map(|d| p[d as usize]))
                                .collect::<Vec<_>>()]
                        })
                        .collect::<Vec<_>>();
                    a.push(BL);
                    perm.push(a);
                }
            }
        }
        assert_eq!(perm.len(), 48);
        let inverse = std::array::from_fn(|i| {
            (0..48)
                .find(|&j| (0..1297).all(|t| perm[j][perm[i][t] as usize] as usize == t))
                .unwrap()
        });
        let mut pairs = vec![false; 1296 * 1296];
        let mut triples = HashSet::new();
        let mut fours = HashSet::new();
        for &[a, b, c] in triple::prepare().terms() {
            for v in [[a, b, c], [c, b, a].map(|i| bar[i as usize])] {
                for p in &perm {
                    let t = v.map(|i| p[i as usize]);
                    triples.insert(t);
                    for j in 0..2 {
                        pairs[t[j] as usize * 1296 + t[j + 1] as usize] = true;
                    }
                }
            }
        }
        for &[a, b, c, d] in four::prepare().terms() {
            for v in [[a, b, c, d], [d, c, b, a].map(|i| bar[i as usize])] {
                for p in &perm {
                    let t = v.map(|i| p[i as usize]);
                    fours.insert(t);
                }
            }
        }
        println!(
            "physical {} {} {}",
            pairs.iter().filter(|v| **v).count(),
            triples.len(),
            fours.len()
        );
        assert_eq!(
            (pairs.iter().filter(|v| **v).count(), triples.len()),
            (49560, 1200816)
        );
        Self {
            perm,
            bar,
            star,
            inverse,
            pairs,
            triples,
            fours,
        }
    }
    fn reverse(&self, mut a: E) -> E {
        a.reverse();
        a.map(|i| self.bar[i as usize])
    }
    fn view(&self, e: E, g: usize) -> E {
        let a = if g < 48 { e } else { x(self.reverse(e)) };
        a.map(|k| self.perm[g % 48][k as usize])
    }
    fn ok(&self, u: E, v: E) -> bool {
        let (a, b, c, d) = (u[3], u[4], v[1], v[2]);
        self.pairs[b as usize * 1296 + c as usize]
            && (a == BL || self.triples.contains(&[a, b, c]))
            && (d == BL || self.triples.contains(&[b, c, d]))
    }
    fn triangle(&self, u: E, v: E, w: E) -> bool {
        [(u, v), (v, w), (w, u)].into_iter().all(|(a, b)| {
            let [p, q, r, s] = [a[3], a[4], a[5], b[2]];
            match (p == BL, s == BL) {
                (true, true) => true,
                (true, false) => self.triples.contains(&[q, r, s]),
                (false, true) => self.triples.contains(&[p, q, r]),
                _ => self.fours.contains(&[p, q, r, s]),
            }
        })
    }
    fn images(&self, [u, v]: [E; 2]) -> impl Iterator<Item = [E; 2]> + '_ {
        [[u, v], [self.reverse(v), self.reverse(u)]]
            .into_iter()
            .flat_map(move |a| (0..48).map(move |g| a.map(|e| self.view(e, g))))
    }
    fn join_images(&self, [u, v, w]: [E; 3]) -> impl Iterator<Item = [E; 3]> + '_ {
        [[u, v, w], [u, w, v].map(|e| self.reverse(e))]
            .into_iter()
            .flat_map(move |a| (0..48).map(move |g| a.map(|e| self.view(e, g))))
    }
    fn step(&self, w: &[u16], k: usize) -> E {
        let n = w.len() / 2;
        let l = (k + n - 1) % n;
        let r = (k + 1) % n;
        let b = w[2 * k];
        [
            if w[2 * l + 1] == BL { BL } else { w[2 * l] },
            b,
            if w[2 * k + 1] == BL { BL } else { w[2 * r] },
            w[2 * k + 1],
            self.star[b as usize],
            self.star[w[2 * l + 1] as usize],
        ]
    }
}
#[derive(Default)]
struct Set {
    words: Vec<E>,
    ids: HashMap<E, u32>,
    rev: Vec<u32>,
}
impl Set {
    fn id(&mut self, e: E) -> u32 {
        let n = self.words.len() as u32;
        *self.ids.entry(e).or_insert_with(|| {
            self.words.push(e);
            n
        })
    }
    fn at(&self, e: E) -> u32 {
        self.ids[&e]
    }
}
#[derive(Clone, Copy)]
struct Edge {
    p: u32,
    orbit: u32,
    cost: I,
}
#[derive(Default)]
struct Graph {
    cost: HashMap<A, I>,
    root: HashMap<J, I>,
    poles: Vec<A>,
    directed: Vec<A>,
    from: Vec<Vec<Edge>>,
    to: Vec<Vec<Edge>>,
}
impl Graph {
    fn init(d: &Data, s: &mut Set, step: &[([E; 2], I)], root: &[([E; 3], I)]) -> Self {
        let mut z = Self::default();
        let mut orbit = HashMap::<A, u32>::new();
        for &([u, v], c) in step {
            assert!(u[0] == BL && v[0] == BL && d.ok(u, v));
            assert!(!z.cost.contains_key(&[s.id(u), s.id(v)]));
            z.poles.push([s.id(u), s.id(v)]);
            for q in [[u, v], [d.reverse(v), d.reverse(u)]] {
                let key = q.map(|e| s.id(e));
                if orbit.contains_key(&key) {
                    continue;
                }
                let id = z.directed.len() as u32;
                z.directed.push(key);
                for p in &d.perm {
                    let a = q.map(|e| s.id(e.map(|i| p[i as usize])));
                    if let Some(g) = orbit.insert(a, id) {
                        assert_eq!(g, id);
                    }
                    add(&mut z.cost, a, c);
                }
            }
        }
        z.from.resize(s.words.len(), vec![]);
        z.to.resize(s.words.len(), vec![]);
        for (a, &c) in &z.cost {
            let [u, v] = *a;
            let j = orbit[a];
            z.from[u as usize].push(Edge {
                p: v,
                orbit: j,
                cost: c,
            });
            z.to[v as usize].push(Edge {
                p: u,
                orbit: j,
                cost: c,
            });
        }
        for &([u, v, w], c) in root {
            for t in d.join_images([u, v, w]) {
                let key = t.map(|e| s.at(e));
                assert!(
                    z.cost.contains_key(&[key[2], key[0]])
                        && z.cost.contains_key(&[key[0], key[1]])
                );
                add(&mut z.root, key, c)
            }
        }
        println!(
            "orbits {} {} literal steps {} joins {}",
            z.poles.len(),
            z.directed.len(),
            z.cost.len(),
            z.root.len()
        );
        z
    }
    fn outgoing(&self, i: u32) -> &[Edge] {
        self.from.get(i as usize).map(Vec::as_slice).unwrap_or(&[])
    }
    fn incoming(&self, i: u32) -> &[Edge] {
        self.to.get(i as usize).map(Vec::as_slice).unwrap_or(&[])
    }
    fn join(&self, w: u32, u: u32, v: u32) -> I {
        self.root.get(&[u, v, w]).copied().unwrap_or(0)
    }
    fn total<const N: usize>(&self, a: [u32; N]) -> I {
        (0..N)
            .map(|j| {
                let u = a[j];
                let v = a[(j + 1) % N];
                let w = a[(j + N - 1) % N];
                self.cost[&[u, v]] + self.join(w, u, v)
            })
            .sum()
    }
}
fn parse<const N: usize>(v: &mut std::str::SplitWhitespace) -> [E; N] {
    std::array::from_fn(|_| std::array::from_fn(|_| v.next().unwrap().parse().unwrap()))
}
struct Prices {
    data: Data,
    ids: Set,
    old: Graph,
    new: Graph,
    h0: HashMap<A, I>,
    p1: Vec<I>,
    p2: Vec<I>,
    returns: HashMap<A, I>,
}
impl Prices {
    fn read(dir: &str) -> Self {
        let d = Data::new();
        let mut s = Set::default();
        let mut base = vec![];
        let mut root = vec![];
        for row in lines(dir, "fees") {
            let mut v = row.split_whitespace();
            let tag = v.next().unwrap();
            let c = v.next().unwrap().parse::<I>().unwrap();
            match tag {
                "Q" => {
                    assert!(c <= 3 * D / 4);
                    base.push((parse(&mut v), c));
                }
                "Z" => {
                    assert!(c >= 0);
                    root.push((parse(&mut v), c));
                }
                _ => continue,
            }
            assert!(v.next().is_none());
        }
        assert_eq!((base.len(), root.len()), (46541, 25572));
        let old = Graph::init(&d, &mut s, &base, &root);
        assert_eq!(old.directed.len(), 92896);
        let mut active = HashSet::new();
        let mut rows = 0;
        for row in lines(dir, "active") {
            rows += 1;
            let w = row
                .split_whitespace()
                .skip(2)
                .map(|j| j.parse::<u16>().unwrap())
                .collect::<Vec<_>>();
            assert!(w.len() % 2 == 0 && (8..=48).contains(&w.len()));
            for i in 0..w.len() / 2 {
                if w[2 * i + 1] == BL {
                    active.insert([x(d.step(&w, i)), d.step(&w, (i + 1) % (w.len() / 2))]);
                }
            }
        }
        let mut n = HashMap::new();
        let mut r = vec![];
        let mut h0 = HashMap::new();
        let mut count = [0; 4];
        for file in ["marks", "roles", "extra"] {
            for row in lines(dir, file) {
                let mut v = row.split_whitespace();
                let tag = v.next().unwrap();
                let c = v.next().unwrap().parse::<I>().unwrap();
                match tag {
                    "Q" => {
                        assert!(c <= T);
                        let a = parse(&mut v);
                        assert!(n.insert(d.images(a).min().unwrap(), c).is_none());
                        count[0] += 1;
                    }
                    "R" => {
                        assert!(c <= Z);
                        r.push((parse(&mut v), c));
                        count[1] += 1;
                    }
                    "B" => {
                        assert!(c >= 0);
                        for a in d.images(parse(&mut v)) {
                            add(&mut h0, a.map(|e| s.id(e)), c);
                        }
                        count[2] += 1;
                    }
                    "D" => {
                        assert!(c >= 0);
                        let _ = parse::<1>(&mut v);
                        count[3] += 1;
                    }
                    "V" => continue,
                    _ => panic!(),
                }
                assert!(v.next().is_none());
            }
        }
        let mut act = active
            .into_iter()
            .map(|a| d.images(a).min().unwrap())
            .collect::<Vec<_>>();
        act.sort_unstable();
        act.dedup();
        assert!(n.keys().all(|k| act.binary_search(k).is_ok()));
        assert_eq!(
            (rows, act.len(), count),
            (176942, 15961, [4988, 47680, 663, 11])
        );
        let active = act
            .iter()
            .map(|a| (*a, n.get(a).copied().unwrap_or(0)))
            .collect::<Vec<_>>();
        let new = Graph::init(&d, &mut s, &active, &r);
        s.rev = s.words.iter().map(|e| s.at(d.reverse(*e))).collect();
        println!(
            "active owners {} D4 Q,R,B,D {:?} maxima {} {}",
            rows,
            count,
            n.values().max().unwrap(),
            r.iter().map(|a| a.1).max().unwrap()
        );
        Self {
            data: d,
            ids: s,
            old,
            new,
            h0,
            p1: vec![],
            p2: vec![],
            returns: HashMap::new(),
        }
    }
}
impl Prices {
    fn walk(&mut self) {
        let h = &self.old;
        let n = h.directed.len();
        let mut edges = vec![];
        let mut first = vec![0; n];
        for (k, &[a, b]) in h.directed.iter().enumerate() {
            let p = h.cost[&[a, b]];
            for e in h.outgoing(b) {
                let f = p + e.cost + h.join(a, b, e.p);
                first[k] = first[k].max(f);
                edges.push((k as u32, e.orbit, 2 * f - p - e.cost));
            }
        }
        for i in 0..self.ids.words.len() {
            let mut p = 0;
            let mut q = 0;
            for e in h.outgoing(i as u32) {
                p = p.max(e.cost);
                q = q.max(first[e.orbit as usize]);
            }
            self.p1.push(p);
            self.p2.push(q.max(p));
        }
        println!(
            "walk joins {} p1,p2 {},{}",
            edges.len(),
            self.p1.iter().max().unwrap(),
            self.p2.iter().max().unwrap()
        );
        let m = 9 * D / 8;
        let mut p = vec![0i64; n];
        for step in 0..16 {
            let mut v = p.clone();
            for &(a, b, c) in &edges {
                let fee = if step < 3 { 0 } else { m };
                let i = a as usize;
                v[i] = v[i].max(c - fee + p[b as usize]);
            }
            if step < 3 {
                println!(
                    "up to {} joins, doubled {}",
                    step + 1,
                    v.iter().max().unwrap()
                );
                assert!(v.iter().all(|&z| z <= 2 * PENT));
            }
            if step == 2 {
                v.fill(0);
            }
            p = v;
        }
        assert!(p.iter().all(|&z| (0..=2 * m).contains(&z)));
        assert!(
            edges
                .iter()
                .all(|&(a, b, c)| c <= m + p[a as usize] - p[b as usize])
        );
        println!("long potential max {}", p.iter().max().unwrap());
    }
    fn halves(&self, u: u32, v: u32) -> I {
        let i = self.ids.rev[u as usize] as usize;
        let j = v as usize;
        (self.p2[i].max(self.p2[j]).max(self.p1[i] + self.p1[j]) + 1) / 2
    }
    fn faces(&mut self) {
        let h = &self.old;
        let d = &self.data;
        let s = &self.ids;
        let mut cold = [0u64; 6];
        let mut m4 = LOW;
        let mut m5 = LOW;
        let mut ext = HashMap::<[E; 2], I>::new();
        // Anchor the middle step of a path of length three. Reflection
        // and reversal preserve the cost, including both interior joins.
        for &[u, v] in &h.poles {
            let b = h.cost[&[u, v]];
            let after = h
                .outgoing(v)
                .iter()
                .map(|e| (e.p, e.cost + h.join(u, v, e.p)))
                .collect::<Vec<_>>();
            for e in h.incoming(u) {
                let w = e.p;
                let base = e.cost + b + h.join(w, u, v);
                let we = s.words[w as usize];
                for &(a, r) in &after {
                    cold[0] += 1;
                    let ae = s.words[a as usize];
                    if !d.ok(ae, we) {
                        continue;
                    }
                    let p = base + r;
                    if let Some(&b) = h.cost.get(&[a, w]) {
                        cold[1] += 1;
                        let z = p + b + h.join(v, a, w) + h.join(a, w, u);
                        assert!(z <= 0);
                        m4 = m4.max(z);
                    } else if p > self.halves(a, w) {
                        cold[2] += 1;
                        let key = d.images([ae, we]).min().unwrap();
                        let fee = ext.entry(key).or_insert(0);
                        *fee = (*fee).max(p);
                    }
                }
            }
        }
        assert_eq!((cold[0], m4, ext.len()), (295857271, 0, 19340));
        for (&a, &b) in &ext {
            for key in d.images(a) {
                add(&mut self.returns, key.map(|e| s.at(e)), b);
            }
        }
        // Enumerate every directed step class at a large internal
        // join and all matching images of the other steps.
        for &[u, v] in &h.directed {
            let b = h.cost[&[u, v]];
            for e in h.incoming(u) {
                let w = e.p;
                if e.cost + b + 2 * h.join(w, u, v) < 3 * D / 4 {
                    continue;
                }
                cold[3] += 1;
                for f in h.outgoing(v) {
                    let a = f.p;
                    cold[4] += 1;
                    for g in h.outgoing(a) {
                        if !h.cost.contains_key(&[g.p, w]) {
                            continue;
                        }
                        cold[5] += 1;
                        let z = h.total([w, u, v, a, g.p]);
                        assert!(z <= PENT);
                        m5 = m5.max(z);
                    }
                }
            }
        }
        assert_eq!(m5, PENT);
        println!(
            "U480 paths4 and pentagons {cold:?} maxima {m4} {m5} extra {} literal {}",
            ext.len(),
            self.returns.len()
        );
    }
    fn amount(&self, u: u32, v: u32) -> I {
        self.old.cost.get(&[u, v]).copied().unwrap_or_else(|| {
            -self
                .halves(u, v)
                .max(self.returns.get(&[u, v]).copied().unwrap_or(0))
        })
    }
    fn quad(&self, z: [u32; 4], hot: [bool; 4]) -> I {
        let mut a = 0;
        for k in 0..4 {
            let w = z[(k + 3) % 4];
            let u = z[k];
            let v = z[(k + 1) % 4];
            a += self.amount(u, v) + self.old.join(w, u, v);
            a += if hot[k] {
                self.new.cost[&[u, v]]
            } else {
                -T - self.h0.get(&[u, v]).copied().unwrap_or(0)
            };
            if hot[k] && hot[(k + 3) % 4] {
                a += self.new.join(w, u, v);
            }
        }
        a
    }
    fn enhanced(&self) {
        let mut hist = [0u64; 5];
        let mut peaks = [LOW; 3];
        let h = &self.new;
        // Two consecutive active corners. Fix the first in a directed
        // signed orbit and complete either neighbouring record in literal order.
        for &[w, u] in &h.directed {
            let p = h.cost[&[w, u]];
            for e in h.outgoing(u) {
                let v = e.p;
                hist[0] += 1;
                let increase = p + e.cost + h.join(w, u, v) - 2 * T;
                // In every case the initial sum is at most zero.
                if increase <= 0 {
                    continue;
                }
                hist[1] += 1;
                let old = self.amount(w, u) + self.amount(u, v) + self.old.join(w, u, v);
                let mut hi = old
                    - (self.p2[self.ids.rev[v as usize] as usize] + 1) / 2
                    - (self.p2[w as usize] + 1) / 2;
                for q in self.old.outgoing(v).iter().chain(self.old.incoming(w)) {
                    let a = q.p;
                    let ok = |i: u32, j: u32| {
                        self.data
                            .ok(self.ids.words[i as usize], self.ids.words[j as usize])
                    };
                    if !ok(v, a) || !ok(a, w) {
                        continue;
                    }
                    let complete = old
                        + self.amount(v, a)
                        + self.amount(a, w)
                        + self.old.join(u, v, a)
                        + self.old.join(v, a, w)
                        + self.old.join(a, w, u);
                    assert!(complete <= 0);
                    hi = hi.max(complete);
                }
                let amt = hi.min(0) + increase;
                assert!(amt <= Q);
                peaks[0] = peaks[0].max(amt);
            }
        }
        // The third active corner fixes both exposed records of the fourth.
        for &[u, v] in &h.poles {
            for prev in h.incoming(u) {
                for next in h.outgoing(v) {
                    hist[2] += 1;
                    let w = prev.p;
                    let a = next.p;
                    if !self
                        .data
                        .ok(self.ids.words[a as usize], self.ids.words[w as usize])
                    {
                        continue;
                    }
                    for m in 0..2 {
                        if m == 1 && !h.cost.contains_key(&[a, w]) {
                            continue;
                        }
                        hist[3 + m] += 1;
                        let z = self.quad([w, u, v, a], [true, true, true, m == 1]);
                        assert!(z <= Q);
                        peaks[1 + m] = peaks[1 + m].max(z);
                    }
                }
            }
        }
        println!("D4 walks {hist:?} maxima {peaks:?}");
        assert_eq!(peaks, [87040978967, 87040978968, 87040978968]);
    }
}
include!("mixed.rs");
#[cfg(ledger_probe)]
include!(env!("LEDGER_PROBE"));
fn main() {
    let dir = std::env::args().nth(1).unwrap();
    let mut p = Prices::read(&dir);
    p.walk();
    p.faces();
    p.enhanced();
    p.mixed(&dir);
    #[cfg(ledger_probe)]
    inspection::compare(&p, &dir);
    println!("PASS");
}
