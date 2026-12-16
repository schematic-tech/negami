//! Independent marked quadrangle test for dynamic angular prices.
//! Adapted from owner-low-rings-curvature-independent-marked by dec_m4.
//! The local steps come directly from the initial and D4 integer price tables.
//! The four-step closure uses two consecutive pairs of transitions.
#[allow(dead_code, unused_imports)]
#[path = "../../lib/turns/support.rs"]
mod support;
use std::{collections::HashMap, fs::File};
type U = usize;
use std::collections::HashSet;
use std::io::{BufRead, BufReader};
use support::{Dict, N};
type E = [u16; 6];
type Pair = [E; 2];

type Owner = Vec<[u16; 2]>;
const BL: u16 = N as u16;
const DEN: i64 = 199584000000000;

fn x([a, b, c, d, e, f]: E) -> E {
    [d, e, f, a, b, c]
}
fn lines(path: &str) -> impl Iterator<Item = String> + use<> {
    BufReader::new(File::open(path).unwrap())
        .lines()
        .map(Result::unwrap)
}
struct Frames {
    d: Dict,
    best: Vec<Vec<usize>>,
}
impl Frames {
    fn new() -> Self {
        let mut d = Dict::new();
        let best = (0..N)
            .map(|t| {
                let b = d.rep(t as u16);
                (0..48).filter(|&i| d.maps[i][t] == b).collect()
            })
            .collect();
        d.inv.push(BL);
        d.rev.push(BL);
        d.swp.push(BL);
        for map in &mut d.maps {
            map.push(BL);
        }
        Self { d, best }
    }
    fn h(&self, [a, b, c, d, e, f]: E) -> E {
        [c, b, a, f, e, d].map(|t| self.d.rev[t as usize])
    }
    fn r(&self, e: E) -> E {
        x(self.h(e))
    }
    fn norm<const K: usize>(&self, k: [E; K]) -> [E; K] {
        let j = if k[0][0] == BL { k[0][1] } else { k[0][0] };
        self.best[j as usize]
            .iter()
            .map(|&i| k.map(|p| p.map(|t| self.d.maps[i][t as usize])))
            .min()
            .unwrap()
    }
    fn edge(&self, e: E) -> E {
        self.norm([e]).min(self.norm([self.h(e)]))[0]
    }
    fn pair(&self, u: E, v: E) -> Pair {
        self.norm([u, v]).min(self.norm([self.r(v), self.r(u)]))
    }
    fn ring(&self, t: &Owner) -> Vec<E> {
        let n = t.len();
        assert!((4..=24).contains(&n));
        (0..n)
            .map(|i| {
                let [a, p] = t[(i + n - 1) % n];
                let [b, q] = t[i];
                let c = t[(i + 1) % n][0];
                [
                    if p == BL { BL } else { a },
                    b,
                    if q == BL { BL } else { c },
                    q,
                    self.d.inv[b as usize],
                    self.d.inv[p as usize],
                ]
            })
            .collect()
    }
}
fn parse(it: std::str::SplitAsciiWhitespace) -> Owner {
    let mut t = Vec::with_capacity(8);
    let mut it = it.map(|q| q.parse::<u16>().unwrap());
    while let Some(v) = it.next() {
        t.push([v, it.next().unwrap()]);
    }
    t
}

type K = [E; 3];
fn get<T: std::hash::Hash + Eq>(m: &HashMap<T, i64>, k: T) -> i64 {
    m.get(&k).copied().unwrap_or_default()
}
fn high<T: std::hash::Hash + Eq>(m: &mut HashMap<T, i64>, k: T, c: i64) {
    let e = m.entry(k).or_insert(0);
    *e = (*e).max(c);
}
fn parsek<const K: usize>(a: &mut std::str::SplitAsciiWhitespace) -> [E; K] {
    std::array::from_fn(|_| std::array::from_fn(|_| a.next().unwrap().parse().unwrap()))
}
struct Group {
    f: Frames,
    p: [[u8; 96]; 96],
    inv: [u8; 96],
}
impl Group {
    fn new() -> Self {
        let f = Frames::new();
        let mut inv = [0; 96];
        let mut p = [[0; 96]; 96];
        for i in 0..48 {
            for j in 0..48 {
                let a = (0..48)
                    .find(|&k| {
                        (0..N).all(|w| f.d.maps[i][f.d.maps[j][w] as usize] == f.d.maps[k][w])
                    })
                    .unwrap();
                for h in 0..2 {
                    for r in 0..2 {
                        p[i + h * 48][j + r * 48] = (a + 48 * (h ^ r)) as u8;
                    }
                }
                if a == 0 {
                    inv[i] = j as u8;
                    inv[i + 48] = j as u8 + 48;
                }
            }
        }
        Self { f, p, inv }
    }
    fn app(&self, t: E, g: u8) -> E {
        let t = if g >= 48 { self.f.h(t) } else { t };
        t.map(|w| self.f.d.maps[(g % 48) as U][w as U])
    }
    fn options(&self, t: E, mirror: bool) -> (E, Vec<u8>) {
        let mut r = vec![];
        let e = if mirror {
            self.f.edge(t)
        } else {
            self.f.norm([t])[0]
        };
        for h in 0..=usize::from(mirror) {
            let z = if h == 0 { t } else { self.f.h(t) };
            let b = if z[0] == BL { z[1] } else { z[0] };
            for &q in &self.f.best[b as U] {
                let g = (h * 48 + q) as u8;
                if self.app(t, g) == e {
                    r.push(g);
                }
            }
        }
        assert!(!r.is_empty());
        (e, r)
    }
    fn role(&self, [a, b, c]: K) -> K {
        self.f
            .norm([a, b, c])
            .min(self.f.norm([a, c, b].map(|q| self.f.r(q))))
    }
    fn slot(&self, [a, b, c]: K) -> K {
        self.f
            .norm([a, b, c])
            .min(self.f.norm([a, c, b].map(|q| self.f.h(q))))
    }
}
#[derive(Default)]
struct Fees {
    p: HashMap<K, i64>,
    cap: HashMap<E, i64>,
    q: HashMap<Pair, i64>,
    z: HashMap<K, i64>,
    one: HashMap<E, i64>,
    two: HashMap<E, i64>,
    outgoing: HashMap<E, Vec<(E, i64)>>,
    incoming: HashMap<E, Vec<(E, i64)>>,
    n: HashMap<Pair, i64>,
    v: HashMap<K, i64>,
    r: HashMap<K, i64>,
    d: HashMap<E, i64>,
    h: HashMap<Pair, i64>,
}
const L: i64 = 2782000000;
const Q: i64 = 87041200000;
const MU: i64 = 2395008;
const LIMIT: i64 = 30 * MU;
const TOLL: i64 = 38 * (DEN / 1000);
impl Fees {
    fn new(f: &Group, base: &str, folder: &str) -> Self {
        let mut a = Self::default();
        for l in lines(base) {
            let mut t = l.split_ascii_whitespace();
            let tag = t.next().unwrap();
            let v = t.next().unwrap().parse::<i64>().unwrap();
            match tag {
                "P" => {
                    let k = parsek::<3>(&mut t);
                    assert!(a.p.insert(f.slot(k), v).is_none());
                    high(&mut a.cap, f.f.edge(x(k[0])), v);
                }
                "Q" => {
                    let [u, w] = parsek::<2>(&mut t);
                    assert!(a.q.insert(f.f.pair(u, w), v).is_none());
                }
                "Z" => {
                    assert!(a.z.insert(f.role(parsek(&mut t)), v).is_none());
                }
                _ => (),
            }
        }
        for file in ["marks", "roles", "extra"] {
            for l in lines(&format!("{folder}/{file}")) {
                let mut t = l.split_ascii_whitespace();
                let tag = t.next().unwrap();
                let v = t.next().unwrap().parse::<i64>().unwrap();
                match tag {
                    "D" => {
                        let [e] = parsek::<1>(&mut t);
                        assert!(a.d.insert(f.f.edge(e), v).is_none());
                    }
                    "B" | "Q" => {
                        let [u, w] = parsek::<2>(&mut t);
                        let m = if tag == "B" { &mut a.h } else { &mut a.n };
                        assert!(m.insert(f.f.pair(u, w), v).is_none());
                    }
                    "V" => {
                        let k = f.f.norm(parsek(&mut t));
                        assert!(a.v.insert(k, v).is_none());
                    }
                    "R" => {
                        let k = f.role(parsek(&mut t));
                        assert!(a.r.insert(k, v).is_none());
                    }
                    _ => panic!(),
                }
            }
        }
        // Compute the length-one and length-two maxima by fixing the middle
        // record and including all its possible stabilizer images.
        let mut from = HashMap::<E, Vec<(E, i64)>>::new();
        let mut into = HashMap::<E, Vec<(E, i64)>>::new();
        for (&[s, t], &w) in &a.q {
            for [e, b] in [[s, t], [f.f.r(t), f.f.r(s)]] {
                let (k, ms) = f.options(e, false);
                high(&mut a.one, k, w);
                for g in ms {
                    from.entry(k).or_default().push((f.app(b, g), w));
                }
                let (k, ms) = f.options(b, false);
                for g in ms {
                    into.entry(k).or_default().push((f.app(e, g), w));
                }
            }
        }
        for l in from.values_mut().chain(into.values_mut()) {
            l.sort_unstable();
            l.dedup();
        }
        a.two = a.one.clone();
        let mut tot = 0usize;
        for (&u, b) in &from {
            if let Some(a0) = into.get(&u) {
                for &(s, r) in a0 {
                    let k = f.f.norm([s])[0];
                    for &(t, w) in b {
                        let z = get(&a.z, f.role([u, t, s]));
                        high(&mut a.two, k, r + w + z);
                        tot += 1;
                    }
                }
            }
        }
        a.outgoing = from;
        a.incoming = into;
        println!(
            "initial Q{} P{} Z{} ordered 2-steps {tot}, D4 Q{} V{} R{} D{} B{}",
            a.q.len(),
            a.p.len(),
            a.z.len(),
            a.n.len(),
            a.v.len(),
            a.r.len(),
            a.d.len(),
            a.h.len()
        );
        a
    }
    fn corner(&self, f: &Group, u: E, v: E, active: bool) -> i64 {
        let h = f.f.pair(u, v);
        let paid = if active {
            get(&self.n, h)
        } else {
            -TOLL - get(&self.h, h)
        };
        // At a missing physical step use the full return bound. The step
        // itself comes from a screened physical owner, so its pair and
        // flanking triple tests are automatic.
        let old = self.q.get(&h).copied().unwrap_or_else(|| {
            let a = f.f.norm([v])[0];
            let b = f.f.norm([f.f.r(u)])[0];
            let mut charge = (get(&self.two, a)
                .max(get(&self.two, b))
                .max(get(&self.one, a) + get(&self.one, b))
                + 1)
                / 2;
            let (_, g) = f.options(v, false);
            let (z, h) = f.options(u, false);
            let gi = f.inv[g[0] as U];
            let hi = f.inv[h[0] as U];
            for &(s0, left) in self.outgoing.get(&a).into_iter().flatten() {
                let s = f.app(s0, gi);
                for &(t0, right) in self.incoming.get(&z).into_iter().flatten() {
                    let t = f.app(t0, hi);
                    if let Some(&mid) = self.q.get(&f.f.pair(s, t)) {
                        charge = charge.max(
                            left + mid
                                + right
                                + get(&self.z, f.role([s, t, v]))
                                + get(&self.z, f.role([t, u, s])),
                        );
                    }
                }
            }
            -charge
        });
        old + paid
    }
    fn port(&self, f: &Group, [e, l, r]: K, active: bool) -> i64 {
        let k = f.slot([e, l, r]);
        let p = self
            .p
            .get(&k)
            .copied()
            .unwrap_or(-get(&self.cap, f.f.edge(e)));
        -p + if active {
            L / 2
                + get(&self.v, f.f.norm([x(e), r, l]))
                + get(&self.v, f.f.norm([f.f.r(e), f.f.h(l), f.f.h(r)]))
        } else {
            2 * get(&self.d, f.f.edge(e))
        }
    }
}
#[derive(Clone, Copy, Default)]
struct Site {
    e: E,
    prev: U,
    next: U,
    active: bool,
    w: i64,
    ix: U,
}
fn load_data(
    f: &Group,
    roster: &str,
    prices: &str,
) -> (Vec<Site>, Vec<U>, HashMap<(U, U, u8), i64>) {
    let mut weights = lines(&format!("{prices}/slots.txt")).map(|l| {
        let mut t = l.split_ascii_whitespace();
        let x = t.next().unwrap().parse::<i64>().unwrap();
        let _z = t.next().unwrap().parse::<i64>().unwrap();
        assert!(t.next().is_none());
        x
    });
    let mut sites = vec![];
    let mut who = vec![];
    let mut count = 0;
    let mut mx = i64::MIN;
    for l in lines(roster) {
        let mut t = l.split_ascii_whitespace();
        let s = t.next().unwrap().parse::<i64>().unwrap();
        let act = t.next().unwrap().parse::<i64>().unwrap() >= 0;
        t.next();
        t.next();
        t.next();
        let a = parse(t);
        let v = f.f.ring(&a);
        let d = v.len();
        assert!(s < 9650000 * MU * d as i64);
        let head = sites.len();
        for i in 0..d {
            let e = v[i];
            let w = weights.next().unwrap();
            let ix = if e[2] == BL {
                mx = mx.max(w);
                who.push(head + i);
                who.len() - 1
            } else {
                usize::MAX
            };
            sites.push(Site {
                e,
                prev: head + (i + d - 1) % d,
                next: head + (i + 1) % d,
                active: act,
                w,
                ix,
            });
        }
        count += 1;
    }
    assert!(weights.next().is_none());
    assert_eq!(count, 104290);
    let mut h = HashMap::new();
    let mut peak = 0i64;
    for l in lines(&format!("{prices}/pairs.txt")) {
        let mut t = l.split_ascii_whitespace();
        let i = t.next().unwrap().parse::<U>().unwrap();
        let j = t.next().unwrap().parse::<U>().unwrap();
        let g = t.next().unwrap().parse::<u8>().unwrap();
        let p = t.next().unwrap().parse::<i64>().unwrap();
        let _label = t.next().unwrap().parse::<i64>().unwrap();
        assert!(t.next().is_none());
        let z = sites[i].e;
        assert!((i, j, g) <= (j, i, f.inv[g as U]));
        assert_eq!(x(z), f.app(sites[j].e, g));
        if i == j && g == f.inv[g as U] && g < 48 {
            assert_eq!(p, 0);
        }
        if z[0] == BL || z[2] == BL {
            peak = peak.max(p.abs());
        }
        assert!(h.insert((i, j, g), p).is_none());
    }
    assert_eq!(sites.len(), 654907);
    println!(
        "entries {count}, all slots {}, marked corners {}, sparse pairs {}, peak x {mx} |p| {peak}",
        sites.len(),
        who.len(),
        h.len()
    );
    (sites, who, h)
}

#[allow(dead_code, unused_imports)]
#[path = "../../lib/quads/pricer.rs"]
mod four;
struct Fit {
    four: HashSet<[u16; 4]>,
    three: HashSet<[u16; 3]>,
}
impl Fit {
    fn new() -> Self {
        Self {
            four: four::prepare().terms().iter().copied().collect(),
            three: support::pricer::prepare().terms().iter().copied().collect(),
        }
    }
    fn norm<const K: usize>(f: &Frames, a: [u16; K]) -> [u16; K] {
        let b = std::array::from_fn(|i| f.d.rev[a[K - 1 - i] as U]);
        let mut k = [BL; K];
        for e in [a, b] {
            for &g in &f.best[e[0] as U] {
                k = k.min(e.map(|j| f.d.maps[g][j as U]));
            }
        }
        k
    }
    fn matches(&self, f: &Frames, u: E, v: E) -> bool {
        let x = u[3];
        let y = u[4];
        let z = u[5];
        let w = v[2];
        if x == BL && w == BL {
            return true;
        }
        if x == BL {
            return self.three.contains(&Self::norm(f, [y, z, w]));
        }
        if w == BL {
            return self.three.contains(&Self::norm(f, [x, y, z]));
        }
        self.four.contains(&Self::norm(f, [x, y, z, w]))
    }
    fn tr(&self, f: &Frames, [u, v, w]: K) -> bool {
        u[0] == BL || self.matches(f, u, v) && self.matches(f, v, w) && self.matches(f, w, u)
    }
}
#[derive(Default, Clone, Copy, Debug)]
struct Arc {
    cost: i64,
    dst: u32,
    g: u8,
}
fn build(
    f: &Group,
    s: &[Site],
    list: &[U],
    h: &HashMap<(U, U, u8), i64>,
    q: &Fees,
) -> (Vec<Vec<Arc>>, Vec<Vec<Arc>>) {
    let fit = Fit::new();
    println!("fit {} {}", fit.four.len(), fit.three.len());
    let mut inc = vec![vec![]; list.len() * 2];
    let mut out = inc.clone();
    let mut k = HashMap::<E, Vec<(U, u8)>>::new();
    let mut base = vec![0i64; s.len()];
    let mut ports = base.clone();
    for &i in list {
        let u = x(s[i].e);
        let v = s[s[i].next].e;
        assert!(f.f.d.has[u[4] as U * N + v[4] as U]);
        if u[3] != BL {
            assert!(fit.three.contains(&Fit::norm(&f.f, [u[3], u[4], v[1]])));
        }
        if v[2] != BL {
            assert!(fit.three.contains(&Fit::norm(&f.f, [u[4], v[1], v[2]])));
        }
        base[i] = q.corner(f, x(s[i].e), s[s[i].next].e, s[i].active);
    }
    for (i, y) in s.iter().enumerate() {
        if y.e[0] != BL && y.e[2] != BL {
            continue;
        }
        let (e, gs) = f.options(y.e, true);
        for g in gs {
            k.entry(e).or_default().push((i, g));
        }
        if y.e[0] == BL && y.e[2] == BL {
            ports[i] = q.port(f, [y.e, s[y.prev].e, s[y.next].e], y.active);
        }
    }
    let mut cnt = [0u64; 6];
    let mut mincredit = i64::MAX;
    let mut maxarc = i64::MIN;
    let mut direct_self = 0usize;
    let mut fixed_self = 0usize;
    let mut classes = [0usize; 4];
    for (i, src) in s.iter().enumerate() {
        let e = src.e;
        if e[0] != BL && e[2] != BL {
            continue;
        }
        let u = x(e);
        let (norm, gs) = f.options(u, true);
        let back = f.inv[gs[0] as U];
        let Some(menu) = k.get(&norm) else { continue };
        let l = s[src.prev].e;
        let v = s[src.next].e;
        for &(j, r) in menu {
            let g = f.p[back as U][r as U];
            let a = s[j];
            assert_eq!(f.app(a.e, g), u);
            cnt[0] += 1;
            let b = f.app(s[if g < 48 { a.prev } else { a.next }].e, g);
            let c = f.app(s[if g < 48 { a.next } else { a.prev }].e, g);
            let right = [u, v, x(b)];
            let left = [e, c, x(l)];
            if !fit.tr(&f.f, right) || !fit.tr(&f.f, left) {
                continue;
            }
            cnt[1] += 1;
            let w = (i, j, g);
            let y = (j, i, f.inv[g as U]);
            let flags = (e[0] == BL) as usize + 2 * (e[2] == BL) as usize;
            if w <= y {
                classes[flags] += 1;
            }
            if w == y {
                fixed_self += 1;
                if g < 48 {
                    assert_eq!(flags, 3);
                    direct_self += 1;
                }
            }
            let mut theta = get(h, w.min(y));
            if w > y && g < 48 {
                theta = -theta;
            }
            let both = a.active && src.active;
            let amount = |key: K| {
                if key[0][0] != BL {
                    return 0;
                }
                let r = f.role(key);
                get(&q.z, r) + if both { get(&q.r, r) } else { 0 }
            };
            let cr = amount(right);
            let cl = amount(left);
            let mut credit = 0;
            if e[0] == BL && e[2] == BL {
                credit = ports[i] + ports[j] + cl + cr;
                mincredit = mincredit.min(credit);
                assert!(credit >= 0, "negative qq {credit} {i} {j} {g}");
                cnt[2] += 1;
                if both {
                    cnt[3] += 1;
                }
            }
            // Native positive traversal of a corner exits its second slot
            // on that slot's preceding side. Reflection exchanges these sides.
            for rev in [false, true] {
                let a0 = if rev { i } else { src.prev };
                if s[a0].ix == usize::MAX {
                    continue;
                }
                let flip = rev ^ (g >= 48);
                let b0 = if flip { a.prev } else { j };
                assert_ne!(s[b0].ix, usize::MAX);
                let from = s[a0].ix * 2 + rev as usize;
                let to = s[b0].ix * 2 + flip as usize;
                let cost = (s[a0].w + if rev { theta } else { -theta }) * MU
                    + 12 * (base[a0] + if rev { cr } else { cl })
                    - 6 * credit;
                maxarc = maxarc.max(cost);
                out[from].push(Arc {
                    cost,
                    dst: to as u32,
                    g,
                });
                inc[to].push(Arc {
                    cost,
                    dst: from as u32,
                    g: f.inv[g as U],
                });
                cnt[4] += 1;
                if theta != 0 {
                    cnt[5] += 1;
                }
            }
        }
    }
    println!(
        "mates, admitted, QQ, hotQQ, arcs, h-arcs {cnt:?} mincredit {mincredit} maxarc {maxarc}"
    );
    println!("contact classes {classes:?}, fixed {fixed_self}, direct fixed {direct_self}");
    (out, inc)
}
fn scan(f: &Group, list: &[U], out: &[Vec<Arc>], inc: &[Vec<Arc>]) {
    // The initial chart is fixed by the common signed relabelling and
    // reflection. Require the root to be a least native corner index.
    // Store the largest first-half sum per midpoint and group product.
    let mut buf = vec![(i64::MIN, 0u32, 0u8, 0u8); list.len() * 96];
    let mut touched = vec![];
    let mut m = 0usize;
    let mut n = 0usize;
    let mut count = 0usize;
    let mut path = [0; 8];
    let mut worst = i64::MIN;
    for src in 0..list.len() {
        let root = 2 * src;
        for &a in &out[root] {
            if (a.dst as usize) < root {
                continue;
            }
            for &b in &out[a.dst as usize] {
                if (b.dst as usize) < root {
                    continue;
                }
                let g = f.p[a.g as usize][b.g as usize];
                let z = b.dst as usize / 2 * 96 + g as usize;
                let r = &mut buf[z];
                if r.0 == i64::MIN {
                    touched.push(z);
                }
                let value = a.cost + b.cost;
                if value > r.0 {
                    *r = (value, a.dst, a.g, b.g);
                }
                m += 1;
            }
        }
        for &d in &inc[root] {
            if (d.dst as usize) < root {
                continue;
            }
            for &c in &inc[d.dst as usize] {
                if (c.dst as usize) < root {
                    continue;
                }
                let g = f.p[d.g as usize][c.g as usize];
                let r = buf[c.dst as usize / 2 * 96 + g as usize];
                n += 1;
                if r.0 != i64::MIN {
                    let v = r.0 + d.cost + c.cost - 12 * Q;
                    count += 1;
                    if v > worst {
                        worst = v;
                        path = [
                            root,
                            r.1 as U,
                            c.dst as U,
                            d.dst as U,
                            r.2 as U,
                            r.3 as U,
                            f.inv[c.g as U] as U,
                            f.inv[d.g as U] as U,
                        ];
                    }
                }
            }
        }
        for z in touched.drain(..) {
            buf[z].0 = i64::MIN;
        }
    }
    println!(
        "half paths {m} {n}, completions {count} worst {worst} limit {} path {path:?}",
        LIMIT
    );
    println!(
        "corners {:?}",
        [0, 1, 2, 3].map(|i| (list[path[i] / 2], path[i] % 2))
    );
    assert!(worst <= LIMIT && count > 0);
}
fn main() {
    let a = std::env::args().collect::<Vec<_>>();
    let f = Group::new();
    let (s, w, h) = load_data(&f, &a[1], &a[2]);
    let q = Fees::new(&f, &a[3], &a[4]);
    let (out, inc) = build(&f, &s, &w, &h, &q);
    scan(&f, &w, &out, &inc);
    println!("PASS");
}
