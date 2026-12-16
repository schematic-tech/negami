//! Alternative single-record bounds and price construction from the projected checker.
//! Here these functions are used in the anchored traversal and key comparisons.
#[allow(dead_code)]
#[path = "../../lib/quads/pricer.rs"]
mod four;
#[path = "../../lib/turns/support.rs"]
mod support;
use std::{
    collections::{HashMap, HashSet},
    fs::read_to_string,
};
use support::{pricer, Dict, N};
type E = [u16; 6];
type K = [E; 3];
type Pair = [E; 2];
type State = [u16; 3];
const BL: u16 = N as u16;
const INF: i64 = i64::MAX / 32;
fn x([a, t, c, y, s, z]: E) -> E {
    [y, s, z, a, t, c]
}
struct Frames {
    d: Dict,
    best: Vec<Vec<usize>>,
    fit: HashSet<State>,
    four: HashSet<[u16; 4]>,
    cand: Vec<Vec<u16>>,
}
impl Frames {
    fn new(p: &pricer::Pricer) -> Self {
        let mut d = Dict::new();
        let mut fit = HashSet::new();
        for &[a, t, c] in p.terms() {
            for b in [[a, t, c], [c, t, a].map(|x| d.rev[x as usize])] {
                for m in &d.maps {
                    fit.insert(b.map(|x| m[x as usize]));
                }
            }
        }
        let mut cand = vec![vec![]; N * N];
        for i in 0..N {
            for j in 0..N {
                if !d.has[i * N + d.inv[j] as usize] {
                    continue;
                }
                let out = &mut cand[i * N + j];
                for &v in &d.arcs[d.inv[j] as usize] {
                    if d.has[v as usize * N + i] {
                        out.push(v);
                    }
                }
                out.push(BL);
            }
        }
        let best = (0..N)
            .map(|i| {
                let r = d.rep(i as u16);
                (0..48).filter(|&j| d.maps[j][i] == r).collect()
            })
            .collect();
        d.rev.push(BL);
        d.swp.push(BL);
        d.inv.push(BL);
        for m in &mut d.maps {
            m.push(BL);
        }
        assert_eq!(fit.len(), 1_200_816);
        Self {
            d,
            best,
            fit,
            cand,
            four: four::prepare().terms().iter().copied().collect(),
        }
    }
    fn dkey(&self, [u, v, l, r]: [E; 4]) -> [E; 4] {
        self.joint([u, v, l, r])
            .min(self.joint([self.r(v), self.r(u), self.h(r), self.h(l)]))
    }
    fn orient(&self, e: E, j: usize) -> E {
        e.map(|k| self.d.maps[j][k as usize])
    }
    fn index(&self, e: E) -> usize {
        usize::from(if e[0] == BL { e[1] } else { e[0] })
    }
    fn possible_t(&self, [u, v]: Pair) -> bool {
        let [a, b, c, d] = [u[3], u[4], u[5], v[2]];
        if a == BL || d == BL {
            return (a == BL || self.fit.contains(&[a, b, c]))
                && (d == BL || self.fit.contains(&[b, c, d]));
        }
        let canon = self
            .norm([a, b, c, d])
            .min(self.norm([d, c, b, a].map(|w| self.d.rev[w as usize])));
        self.four.contains(&canon)
    }
    fn possible_q(&self, [u, v]: Pair) -> bool {
        self.d.has[u[4] as usize * N + v[4] as usize]
            && (u[3] == BL || self.fit.contains(&[u[3], u[4], v[1]]))
            && (v[2] == BL || self.fit.contains(&[u[4], v[1], v[2]]))
    }
    fn slots(&self, a: u16, t: u16) -> &[u16] {
        let v = &self.cand[a as usize * N + t as usize];
        assert!(!v.is_empty());
        v
    }
    fn e(&self, [a, t, c]: State, y: u16, z: u16) -> Option<E> {
        let r = self.d.inv[t as usize];
        let s = self.d.inv[y as usize];
        if y < BL && z < BL && !self.fit.contains(&[z, r, s]) {
            return None;
        }
        Some([
            if y == BL { BL } else { a },
            t,
            if z == BL { BL } else { c },
            z,
            r,
            s,
        ])
    }
    fn h(&self, [a, t, c, y, s, z]: E) -> E {
        [c, t, a, z, s, y].map(|w| self.d.rev[w as usize])
    }
    fn r(&self, e: E) -> E {
        self.h(x(e))
    }
    fn norm<const L: usize>(&self, e: [u16; L]) -> [u16; L] {
        self.best[if e[0] == BL { e[1] } else { e[0] } as usize]
            .iter()
            .map(|&j| e.map(|w| self.d.maps[j][w as usize]))
            .min()
            .unwrap()
    }
    fn edge(&self, e: E) -> E {
        self.norm(e).min(self.norm(self.h(e)))
    }
    fn joint<const L: usize>(&self, u: [E; L]) -> [E; L] {
        let e = u[0];
        self.best[if e[0] == BL { e[1] } else { e[0] } as usize]
            .iter()
            .map(|&j| u.map(|a| a.map(|w| self.d.maps[j][w as usize])))
            .min()
            .unwrap()
    }
    fn spoke(&self, [e, l, r]: K) -> K {
        self.joint([e, l, r])
            .min(self.joint([self.h(e), self.h(r), self.h(l)]))
    }
    fn pair(&self, [u, v]: Pair) -> Pair {
        self.joint([u, v]).min(self.joint([self.r(v), self.r(u)]))
    }
}
fn plus<T: std::hash::Hash + Eq>(map: &mut HashMap<T, i64>, k: T, w: i64) {
    let v = map.entry(k).or_default();
    *v = (*v).max(w);
}
fn half(w: i64) -> i64 {
    (w.max(0) + 1) / 2
}
struct Table {
    tau: i64,
    den: i64,
    high: i64,
    centers: HashSet<E>,
    duty: HashMap<[E; 4], i64>,
    limits: HashMap<Pair, i64>,
    pay: HashMap<E, i64>,
    p: HashMap<K, i64>,
    default: HashMap<E, i64>,
    floor: HashMap<E, i64>,
    list: HashMap<Pair, i64>,
    forced: HashMap<Pair, i64>,
    phi: HashMap<E, [i64; 3]>,

    reserve: HashMap<E, i64>,
}
impl Table {
    fn new(f: &Frames, base: &str, path: &str, mul: i64) -> Self {
        let old = read_to_string(base).unwrap();
        let mut oldl = old.lines();
        assert_eq!(mul, 27720);
        let den = oldl.next().unwrap().parse::<i64>().unwrap() * mul;
        assert!(den == 7200000000 * mul);
        let high = 470 * (den / 1000);
        let mut pay = HashMap::new();
        let contact = |tab: &mut HashMap<E, i64>, e: E, w: i64| {
            for (z, t) in [(e, w), (x(e), -w)] {
                if let Some(v) = tab.insert(f.edge(z), t) {
                    assert_eq!(v, t);
                }
            }
        };
        for l in oldl {
            let mut it = l.split_whitespace().map(|s| s.parse::<i64>().unwrap());
            let k = std::array::from_fn(|_| u16::try_from(it.next().unwrap()).unwrap());
            let v = it.next().unwrap() * mul;
            assert!(it.next().is_none());
            contact(&mut pay, k, v);
        }
        let mut p = HashMap::new();
        let mut default = HashMap::new();
        let mut floor = HashMap::new();
        let mut list = HashMap::new();
        let mut fvalues = HashMap::new();
        let mut zvalues = HashMap::new();
        let mut jvalues = HashMap::new();
        let mut lvalues = HashMap::new();
        let sid = |[u, v, w]: K| f.joint([u, v, w]).min(f.joint([f.r(v), f.r(u), f.r(w)]));
        let id = |[u, v, w]: K| f.joint([u, v, w]).min(f.joint([f.r(u), f.r(w), f.r(v)]));
        let mut extra = HashMap::new();
        for l in read_to_string(path).unwrap().lines() {
            let mut it = l.split_whitespace();
            let tag = it.next().unwrap();
            let w = it.next().unwrap().parse::<i64>().unwrap();
            let mut read = || std::array::from_fn(|_| it.next().unwrap().parse::<u16>().unwrap());
            match tag {
                "E" => contact(&mut extra, read(), w),
                "A" | "Q" => {
                    let pair = f.pair([read(), read()]);
                    assert_eq!(tag == "Q", pair[0][0] == BL);
                    if tag == "Q" {
                        assert!(w.abs() < 4 * den);
                    } else {
                        assert!((-high..=2 * high).contains(&w));
                    }
                    if let Some(v) = list.insert(pair, w) {
                        assert_eq!(w, v);
                    }
                }
                "F" => {
                    let k = [read(), read(), read()];
                    assert!(w >= 0);
                    if let Some(v) = fvalues.insert(id(k), w) {
                        assert_eq!(v, w);
                    }
                }
                "Z" => {
                    let k = [read(), read(), read()];
                    assert!(w >= 0);
                    if let Some(v) = zvalues.insert(id(k), w) {
                        assert_eq!(v, w);
                    }
                }
                "J" => {
                    let k = [read(), read(), read()];
                    assert!(w >= 0);
                    if let Some(v) = jvalues.insert(sid(k), w) {
                        assert_eq!(v, w);
                    }
                }
                "L" => {
                    let k = [read(), read(), read(), read()];
                    assert!(w >= 0);
                    if let Some(v) = lvalues.insert(f.joint(k), w) {
                        assert_eq!(v, w);
                    }
                }
                "P" => {
                    let k = [read(), read(), read()];

                    plus(&mut default, f.edge(x(k[0])), w);
                    plus(&mut floor, f.edge(k[0]), -w);
                    if let Some(v) = p.insert(f.spoke(k), w) {
                        assert_eq!(w, v);
                    }
                }
                _ => panic!(),
            }
            assert!(it.next().is_none());
        }
        for (e, v) in extra {
            *pay.entry(e).or_default() += v;
        }
        for (&e, &w) in &default {
            plus(&mut floor, e, w);
        }
        let mut grouped = HashMap::<K, Vec<(E, i64)>>::new();
        for (&[u, v, w, l], &c) in &lvalues {
            assert!(c <= jvalues.get(&sid([u, v, w])).copied().unwrap_or(0));
            grouped.entry([u, v, w]).or_default().push((l, c));
        }
        let mut duty = HashMap::new();
        let mut limits = HashMap::new();
        let mut attempts = 0;
        for (&[u, v, w], p0) in &grouped {
            let a = [f.r(v), f.r(u), f.r(w)];
            let b = f.joint(a);
            let Some(p1) = grouped.get(&b) else {
                continue;
            };
            let baseline = jvalues[&sid([u, v, w])];
            for j in 0..48 {
                if b.map(|e| f.orient(e, j)) != a {
                    continue;
                }
                for &(l, h) in p0 {
                    for &(t, i) in p1 {
                        attempts += 1;
                        let diff = h + i - baseline;
                        if diff <= 0 {
                            continue;
                        }
                        let r = f.h(f.orient(t, j));
                        let k = f.dkey([u, v, l, r]);
                        plus(&mut duty, k, diff);
                        plus(&mut limits, f.pair([u, v]), diff);
                    }
                }
            }
        }
        println!(
            "J {} L {} matched {attempts} D {} projected {}",
            jvalues.len(),
            lvalues.len(),
            duty.len(),
            limits.len()
        );
        drop(lvalues);
        drop(jvalues);
        drop(grouped);
        // Carry both endpoints in a common frame of the middle record.
        let mut starting = HashMap::<E, Vec<(E, i64)>>::new();
        let mut ending = HashMap::<E, Vec<(E, i64)>>::new();
        for (&[u, v], &w) in &list {
            for [a, b] in [[u, v], [f.r(v), f.r(u)]] {
                let x = f.norm(a);
                let y = f.norm(b);
                let act = |s: E, j: usize| s.map(|k| f.d.maps[j][k as usize]);
                for &j in &f.best[f.index(a)] {
                    if act(a, j) == x {
                        starting.entry(x).or_default().push((act(b, j), w));
                    }
                }
                for &j in &f.best[f.index(b)] {
                    if act(b, j) == y {
                        ending.entry(y).or_default().push((act(a, j), w));
                    }
                }
            }
        }
        for v in starting.values_mut().chain(ending.values_mut()) {
            v.sort_unstable();
            v.dedup();
        }
        let mut forced = HashMap::new();
        let mut paths2 = 0u64;
        let mut peak = 0;
        for (&u, known) in &starting {
            if u[0] == BL {
                continue;
            }
            for &(v, p) in known {
                for &(w, r) in ending.get(&u).into_iter().flatten() {
                    let k = f.pair([v, w]);
                    if list.contains_key(&k) || !f.possible_t(k) {
                        continue;
                    }
                    let loss = p + r + fvalues.get(&id([u, v, w])).copied().unwrap_or_default();
                    paths2 += 1;
                    peak = peak.max(loss);
                    assert!(loss <= high);
                    if loss > 0 {
                        plus(&mut forced, k, loss);
                    }
                }
            }
        }
        println!("T pairs with missing third {paths2} maximum {peak}");

        drop(fvalues);
        let mut phi = HashMap::<E, [i64; 3]>::new();
        let mut reserve = HashMap::new();
        for (&[u, v], &w) in &list {
            let a = w - limits.get(&[u, v]).copied().unwrap_or(0);
            for [_x, y] in [[u, v], [f.r(v), f.r(u)]] {
                plus(&mut reserve, f.norm(y), half(-a));
            }
        }
        let mut n2 = 0u64;
        for (&v, roles) in &starting {
            for &(w, b) in roles {
                let fee = phi.entry(v).or_default();
                fee[0] = fee[0].max(b);
                fee[1] = fee[1].max(b);
                if v[0] != BL {
                    continue;
                }
                for &(u, a) in ending.get(&v).into_iter().flatten() {
                    let diff = a + b + zvalues.get(&id([v, w, u])).copied().unwrap_or(0);
                    let fee = phi.entry(f.norm(u)).or_default();
                    fee[1] = fee[1].max(diff);
                    n2 += 1;
                }
            }
        }
        let mut n3 = [0u64; 5];
        let mut top3 = 0;
        for (&v, exits) in &starting {
            if v[0] != BL {
                continue;
            }
            for &(w, b) in exits {
                if [v, w] > f.joint([f.r(w), f.r(v)]) {
                    continue;
                }
                let end = f.norm(w);
                let Some(tail) = starting.get(&end) else {
                    continue;
                };
                let h = (0..48).find(|&j| f.orient(end, j) == w).unwrap();
                let mut candidates = vec![];
                for &(y, c) in tail {
                    let z = f.orient(y, h);
                    let amount = c + zvalues.get(&id([w, z, v])).copied().unwrap_or(0);
                    let bound = phi.get(&f.norm(f.r(z))).copied().unwrap_or_default();
                    candidates.push((amount, z, bound));
                }
                candidates.sort_unstable_by_key(|v| -v.0);
                for &(u, a) in ending.get(&v).into_iter().flatten() {
                    let start = a + b + zvalues.get(&id([v, w, u])).copied().unwrap_or(0);
                    let ba = phi[&f.norm(u)];
                    let threshold = half(ba[1]);
                    for &(c, z, bz) in &candidates {
                        let gain = start + c;
                        if gain <= threshold {
                            break;
                        }
                        n3[0] += 1;
                        if gain <= half(bz[1].max(ba[0] + bz[0])) {
                            continue;
                        }
                        n3[1] += 1;
                        if !f.possible_q([z, u]) {
                            continue;
                        }
                        n3[2] += 1;
                        let k = f.pair([z, u]);
                        if list.contains_key(&k) {
                            continue;
                        }
                        n3[3] += 1;
                        if gain > forced.get(&k).copied().unwrap_or(0) {
                            forced.insert(k, gain);
                            n3[4] += 1;
                        }
                        top3 = top3.max(gain);
                    }
                }
            }
        }
        println!("Q joins {n2} paths {:?} peak {top3}", &n3[..4]);
        for (&u, step) in &phi {
            plus(
                &mut reserve,
                u,
                half(if u[0] == BL { step[1] } else { step[0] }),
            );
        }
        for (&[x, y], &w) in &forced {
            plus(&mut reserve, f.norm(f.r(x)), half(w));
            plus(&mut reserve, f.norm(y), half(w));
        }
        drop(starting);
        drop(ending);
        drop(zvalues);
        println!(
            "D {den} E {} P {} A+Q {} forced {} projected starts {}",
            pay.len(),
            p.len(),
            list.len(),
            forced.len(),
            phi.len()
        );

        let centers = p.keys().map(|k| f.edge(k[0])).collect();
        Self {
            den,
            high,
            tau: den / 1000 * 85,
            centers,
            duty,
            limits,
            pay,
            p,
            default,
            floor,
            list,
            forced,
            phi,
            reserve,
        }
    }
    fn role(&self, f: &Frames, [u, v]: Pair) -> i64 {
        let k = f.pair([u, v]);
        if let Some(&w) = self.list.get(&k) {
            return w - self.limits.get(&k).copied().unwrap_or(0);
        }
        let a = f.norm(f.r(u));
        let b = f.norm(v);
        let s = self.phi.get(&a).copied().unwrap_or_default();
        let t = self.phi.get(&b).copied().unwrap_or_default();
        let path = self.forced.get(&k).copied().unwrap_or(0);
        -if u[0] == BL {
            path.max(half(s[1].max(t[1]).max(s[0] + t[0])))
        } else {
            self.forced
                .get(&k)
                .copied()
                .unwrap_or(0)
                .max(half(s[0].max(t[0])))
                .min(self.high)
        }
    }
    fn term(&self, f: &Frames, e: E) -> i64 {
        let i = f.edge(e);
        let a = self.reserve.get(&f.norm(e)).copied().unwrap_or(0);
        let b = self.reserve.get(&f.norm(f.h(e))).copied().unwrap_or(0);
        (4 + i64::from(e[0] == BL) + i64::from(e[2] == BL)) * (self.den / 2)
            + self.pay.get(&i).copied().unwrap_or(0)
            - self.tau
            - self.floor.get(&i).copied().unwrap_or(0)
            - a
            - b
    }
    fn restore(&self, f: &Frames, e: E, t: E) -> i64 {
        let a = self.reserve.get(&f.norm(f.h(e))).copied().unwrap_or(0);
        let b = self.reserve.get(&f.norm(t)).copied().unwrap_or(0);
        let v = a + b + self.role(f, [x(e), t]);
        assert!(v >= 0);
        v
    }
    fn difference(&self, f: &Frames, t: &[E]) -> i64 {
        let n = t.len();
        let mut gain = 0;
        for j in 0..n {
            let i = (j + n - 1) % n;
            let l = t[(i + n - 1) % n];
            let r = t[(j + 1) % n];
            let u = x(t[i]);
            let v = t[j];
            if u[0] == BL {
                continue;
            }
            let Some(&a) = self.limits.get(&f.pair([u, v])) else {
                continue;
            };
            let v = self.duty.get(&f.dkey([u, v, l, r])).copied().unwrap_or(0);
            assert!(v <= a);
            gain += a - v;
        }
        gain
    }
    fn center(&self, f: &Frames, k: K) -> i64 {
        let i = f.edge(k[0]);
        if !self.centers.contains(&i) {
            return 0;
        }
        let v = self.floor.get(&i).copied().unwrap_or(0);
        let w = v + self
            .p
            .get(&f.spoke(k))
            .copied()
            .unwrap_or_else(|| -self.default.get(&i).copied().unwrap_or(0));
        assert!(w >= 0);
        w
    }
}

type Owner = [u16; 48];
fn owner(g: &Frames, t: &[u16], y: &[u16]) -> Owner {
    let mut best = [u16::MAX; 48];
    let n = t.len();
    for rev in [false, true] {
        for i in 0..n {
            let a = if rev { g.d.rev[t[i] as usize] } else { t[i] };
            for &id in &g.best[a as usize] {
                let m = &g.d.maps[id];
                if m[a as usize] > best[0] {
                    break;
                }
                let mut v = [u16::MAX; 48];
                for j in 0..n {
                    let k = if rev { (i + n - j) % n } else { (i + j) % n };
                    let (u, r) = if rev {
                        (g.d.rev[t[k] as usize], g.d.swp[y[(k + n - 1) % n] as usize])
                    } else {
                        (t[k], y[k])
                    };
                    v[2 * j] = m[u as usize];
                    v[2 * j + 1] = m[r as usize];
                }
                best = best.min(v);
            }
        }
    }
    best
}

include!("anchors.rs");
include!("compare.rs");
