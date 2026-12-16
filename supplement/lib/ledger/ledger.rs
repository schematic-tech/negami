//! The signed prices through ID28, adapted from the existing correction
//! verifier. Reuse the exact U480 defaults and the same orientation rules.
//! This module computes the directed side amounts before the mixed-face corrections.
#![allow(dead_code)]
const TAU: i64 = 85 * D / 1000;
const D: i64 = 199584000000000;
const H: i64 = 93804480000000;
#[path = "../../lib/quads/pricer.rs"]
#[allow(dead_code)]
pub(super) mod four;
#[allow(dead_code)]
#[path = "../../lib/turns/support.rs"]
mod support;
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader};
use support::{Dict, N, pricer};
type Key = [u16; 6];

type W = u16;
type K = usize;
type I = i64;
const INF: I = 1 << 59;
fn assoc<const L: usize>(q: [W; L], p: &[W]) -> [W; L] {
    q.map(|i| p[i as K])
}
fn ex([a, t, c, x, u, v]: Key) -> Key {
    [x, u, v, a, t, c]
}
fn tri([a, b, c]: [W; 3]) -> u64 {
    a as u64 * 1296 * 1296 + b as u64 * 1296 + c as u64
}
struct Map {
    d: Dict,
    best: Vec<Vec<K>>,
    slots: Vec<Vec<W>>,
    tri: HashSet<u64>,
}
impl Map {
    fn new() -> Self {
        let d = Dict::new();
        let o = pricer::prepare();
        let mut pairs = vec![false; N * N];
        let mut set = HashSet::new();
        let mut succ = vec![vec![]; N];
        for &[a, b, c] in o.terms() {
            for t in [[a, b, c], [c, b, a].map(|k| d.rev[k as K])] {
                for p in &d.maps {
                    let v = assoc(t, p);
                    set.insert(tri(v));
                    let j = v[0] as K * N + v[1] as K;
                    if !pairs[j] {
                        pairs[j] = true;
                        succ[v[0] as K].push(v[1]);
                    }
                }
            }
        }
        for t in &mut succ {
            t.sort_unstable();
        }
        assert_eq!(set.len(), 1200816);
        assert_eq!(pairs.iter().filter(|&&x| x).count(), 49560);
        let mut slots = vec![vec![]; N * N];
        let mut total = 0;
        for (id, &ok) in pairs.iter().enumerate() {
            if !ok {
                continue;
            }
            let [a, b] = [id / N, id % N].map(|i| d.inv[i]);
            for &u in &succ[b as K] {
                let x = d.inv[u as K];
                if pairs[x as K * N + a as K] {
                    slots[id].push(x);
                    total += 1;
                }
            }
        }
        assert_eq!(total, 219384);
        assert!(slots.iter().all(|q| q.len() <= 96));
        let best = (0..N)
            .map(|i| {
                let z = d.rep(i as W);
                (0..48).filter(|&j| d.maps[j][i] == z).collect()
            })
            .collect();
        println!("raw triple {} slot total {total}", set.len());
        Self {
            d,
            best,
            slots,
            tri: set,
        }
    }
    fn options(&self, t: W, u: W) -> &[W] {
        &self.slots[t as K * N + u as K]
    }

    fn frames(&self, p: [W; 4]) -> ([W; 4], Vec<(K, bool)>) {
        let mut best = [W::MAX; 4];
        let mut ops = vec![];
        let [a, b, c, h] = p;
        for (r, rev) in [(p, false), ([h, c, b, a].map(|x| self.d.rev[x as K]), true)] {
            for &i in &self.best[r[0] as K] {
                let z = assoc(r, &self.d.maps[i]);
                if z < best {
                    best = z;
                    ops.clear();
                }
                if z == best {
                    ops.push((i, rev));
                }
            }
        }
        (best, ops)
    }
}

const BL: W = N as u16;
const VOID: Key = [BL; 6];
type WK = [Key; 3];
fn act(m: &Map, x: Key, g: usize) -> Key {
    x.map(|i| if i == BL { BL } else { m.d.maps[g][i as usize] })
}
fn flip(d: &Dict, [a, b, c, f, g, h]: Key) -> Key {
    [c, b, a, h, g, f].map(|j| if j == BL { BL } else { d.rev[j as usize] })
}
fn first(x: Key) -> usize {
    (if x[0] == BL { x[1] } else { x[0] }) as usize
}
fn sg(m: &Map, x: Key) -> Key {
    m.best[first(x)]
        .iter()
        .map(|&i| act(m, x, i))
        .min()
        .unwrap()
}
fn nx(m: &Map, x: Key) -> Key {
    sg(m, x).min(sg(m, flip(&m.d, x)))
}
fn name(m: &Map, [e, l, r]: WK) -> WK {
    [[e, l, r], [e, r, l].map(|x| flip(&m.d, x))]
        .into_iter()
        .flat_map(|k| {
            m.best[first(k[0])]
                .iter()
                .map(move |&g| k.map(|x| act(m, x, g)))
        })
        .min()
        .unwrap()
}
fn rev(m: &Map, e: Key) -> Key {
    flip(&m.d, ex(e))
}
type Angle = [Key; 2];
fn refl(m: &Map, [u, v]: Angle) -> Angle {
    [rev(m, v), rev(m, u)]
}
fn angle(m: &Map, p: Angle) -> Angle {
    [p, refl(m, p)]
        .into_iter()
        .flat_map(|k| {
            m.best[first(k[0])]
                .iter()
                .map(move |&g| k.map(|x| act(m, x, g)))
        })
        .min()
        .unwrap()
}
fn get<W: Eq + std::hash::Hash>(t: &HashMap<W, I>, x: W) -> I {
    t.get(&x).copied().unwrap_or(0)
}
fn high<W: Eq + std::hash::Hash>(t: &mut HashMap<W, I>, x: W, c: I) {
    if c > 0 {
        let v = t.entry(x).or_default();
        *v = (*v).max(c);
    }
}
fn half(x: I) -> I {
    (x + 1).div_euclid(2)
}
fn scalar(m: &Map, q: &mut HashMap<Key, I>, e: Key, v: I) {
    for (k, x) in [(e, v), (ex(e), -v)] {
        if let Some(old) = q.insert(nx(m, k), x) {
            assert_eq!(old, x);
        }
    }
}
fn fields<const N: usize>(f: &mut std::str::SplitAsciiWhitespace<'_>) -> [u16; N] {
    std::array::from_fn(|_| f.next().unwrap().parse().unwrap())
}
struct Terms {
    ff: HashMap<WK, I>,
    zz: HashMap<WK, I>,
    jj: HashMap<WK, I>,
    alpha: HashMap<Bill, I>,
    owe: HashMap<Bill, I>,
    second: HashMap<Key, I>,
    ded: HashMap<Angle, I>,
    den: I,
    tcap: I,
    qcap: I,
    price: HashMap<Key, I>,
    amount: HashMap<Angle, I>,
    extra: HashMap<Angle, I>,
    p: HashMap<WK, I>,
    limit: HashMap<Key, I>,
    reserve: HashMap<Key, I>,
}
fn rooted(m: &Map, [u, v, w]: WK) -> WK {
    [[u, v, w], [rev(m, v), rev(m, u), rev(m, w)]]
        .into_iter()
        .flat_map(|p| {
            m.best[first(p[0])]
                .iter()
                .map(move |&j| p.map(|v| act(m, v, j)))
        })
        .min()
        .unwrap()
}
fn possible(m: &Map, fit: &HashSet<[W; 4]>, a: Key, b: Key) -> bool {
    if a[3] != BL && b[2] != BL {
        return fit.contains(&m.frames([a[3], a[4], a[5], b[2]]).0);
    }
    if a[3] != BL {
        return m.tri.contains(&tri([a[3], a[4], a[5]]));
    }
    if b[2] != BL {
        return m.tri.contains(&tri([a[4], a[5], b[2]]));
    }
    true
}
impl Terms {
    fn read(m: &Map, old: &str, path: &str) -> Self {
        let mut price = HashMap::new();
        let mut shifts = HashMap::new();
        let mut amount = HashMap::new();
        let mut zmap = HashMap::new();
        let mut rights = HashMap::new();
        let mut arms = HashMap::<Bill, I>::new();
        let mut tags = HashMap::<WK, I>::new();
        let mut p = HashMap::new();
        let mut reverse = HashMap::new();
        let mut f = BufReader::new(File::open(old).unwrap()).lines();
        assert_eq!(f.next().unwrap().unwrap().parse::<I>().unwrap() * 27720, D);
        for s in f {
            let s = s.unwrap();
            let mut i = s.split_ascii_whitespace();
            let k = fields::<6>(&mut i);
            let v = i.next().unwrap().parse::<I>().unwrap();
            scalar(m, &mut price, k, v * 27720);
        }
        let mut counts = [0usize; 7];
        for s in BufReader::new(File::open(path).unwrap()).lines() {
            let s = s.unwrap();
            let mut i = s.split_ascii_whitespace();
            let h = i.next().unwrap();
            let v = i.next().unwrap().parse::<I>().unwrap();
            assert!((-5 * D..=5 * D).contains(&v));
            let mut next = || {
                let k = fields::<6>(&mut i);
                assert!(k[1] < BL && k[4] == m.d.inv[k[1] as usize]);
                assert_eq!(k[2] == BL, k[3] == BL);
                assert_eq!(k[0] == BL, k[5] == BL);
                k
            };
            match h {
                "A" | "Q" => {
                    let k = angle(m, [next(), next()]);
                    let mark = h == "Q";
                    assert_eq!(k[0][0] == BL, mark);
                    assert_eq!(k[1][0] == BL, mark);
                    if mark {
                        assert!(v <= 3 * D / 4);
                        counts[1] += 1;
                    } else {
                        assert!((-H..=2 * H).contains(&v));
                        counts[0] += 1;
                    }
                    assert!(amount.insert(k, v).is_none());
                }
                "L" => {
                    let k = armkey(m, [next(), next(), next(), next()]);
                    assert!(v > 0 && arms.insert(k, v).is_none());
                    counts[2] += 1;
                }
                "J" => {
                    let k = rooted(m, [next(), next(), next()]);
                    assert!(v >= 0 && tags.insert(k, v).is_none());
                    counts[3] += 1;
                }
                "F" | "Z" => {
                    let k = roleq(m, [next(), next(), next()]);
                    assert!(v > 0);
                    let mark = h == "Z";
                    assert_eq!(k[0][0] == BL, mark);
                    let table = if mark {
                        counts[4] += 1;
                        &mut zmap
                    } else {
                        counts[5] += 1;
                        &mut rights
                    };
                    assert!(table.insert(k, v).is_none());
                }
                "P" => {
                    let k = name(m, [next(), next(), next()]);
                    assert!(p.insert(k, v).is_none());
                    high(&mut reverse, nx(m, ex(k[0])), v);
                }
                "E" => {
                    let x = next();
                    scalar(m, &mut shifts, x, v);
                    counts[6] += 1;
                }
                _ => panic!(),
            }
            assert!(i.next().is_none());
        }
        for (k, v) in shifts {
            *price.entry(k).or_default() += v;
        }
        for (&k, &v) in &price {
            assert_eq!(v, -get(&price, nx(m, ex(k))));
        }
        println!(
            "A Q L J Z F E {counts:?} signed {} joint {}",
            price.len(),
            p.len()
        );
        for &[u, v, w] in rights.keys() {
            assert!(
                amount.contains_key(&angle(m, [w, u])) && amount.contains_key(&angle(m, [u, v]))
            );
        }
        for &[u, v, w] in tags.keys() {
            assert!(fullslot(u) && fullslot(v) && w[0] != BL);
            for h in [[u, v], [v, w], [w, u]] {
                assert!(amount.contains_key(&angle(m, h)));
            }
        }
        let mut equal = 0;
        for (&[u, v, w, _], &a) in &arms {
            let y = tags[&rooted(m, [u, v, w])];
            assert!(a <= y);
            equal += usize::from(a == y);
        }
        println!("arm ceiling ties {equal}");

        let mut extra = HashMap::new();
        let mut next = HashMap::<Key, Vec<(Key, I)>>::new();
        let mut firsts = HashMap::new();
        for (&k, &z) in &amount {
            if k[0][0] == BL {
                continue;
            }
            for [x, y] in [k, refl(m, k)] {
                let a = sg(m, x);
                high(&mut firsts, a, z);
                for &i in &m.best[first(x)] {
                    if act(m, x, i) == a {
                        next.entry(a).or_default().push((act(m, y, i), z));
                    }
                }
            }
        }
        for v in next.values_mut() {
            v.sort_unstable();
            v.dedup();
        }
        let mut count = 0;
        let mut meet = 0;
        let mut ties = 0;
        let mut peak = 0;
        let fit = four::prepare()
            .terms()
            .iter()
            .copied()
            .collect::<HashSet<_>>();
        for (&k, &z) in &amount {
            if k[0][0] == BL {
                continue;
            }
            for [x, y] in [k, refl(m, k)] {
                let v = sg(m, y);
                let Some(row) = next.get(&v) else {
                    continue;
                };
                let g = *m.best[first(y)]
                    .iter()
                    .find(|&&i| act(m, y, i) == v)
                    .unwrap();
                let u = act(m, x, g);
                for &(w, c) in row {
                    count += 1;
                    let key = angle(m, [w, u]);
                    if let Some(&a) = amount.get(&key) {
                        let mut sum = z + c + a;
                        for t in [[u, v, w], [v, w, u], [w, u, v]] {
                            sum += get(&rights, roleq(m, t)) + get(&tags, rooted(m, t));
                        }
                        assert!(sum <= 0, "triangle {sum}");
                        meet += 1;
                        ties += usize::from(sum == 0);
                        continue;
                    }
                    if !possible(m, &fit, w, u) {
                        continue;
                    }
                    let b = z + c + get(&rights, roleq(m, [v, w, u]));
                    peak = peak.max(b);
                    if b <= 0 {
                        continue;
                    }
                    let border = half(get(&firsts, sg(m, u)).max(get(&firsts, sg(m, rev(m, w)))));
                    if b > border {
                        let a = extra.entry(key).or_insert(0);
                        *a = (*a).min(-b);
                    }
                }
            }
        }
        assert!(peak <= H);
        println!(
            "T walks {count} returns {meet} ties {ties} open peak {peak} extra {}",
            extra.len()
        );
        let (owe, sup) = armcharges(m, &arms, &tags);
        let mut terms = Self {
            ff: rights,
            zz: zmap.clone(),
            jj: tags,
            alpha: arms,
            owe,
            den: D,
            tcap: H,
            qcap: 57 * D / 20,
            price,
            amount,
            extra,
            p,
            limit: reverse,
            reserve: HashMap::new(),
            second: HashMap::new(),
            ded: HashMap::new(),
        };
        qresolve(m, &mut terms, zmap);
        prepaid(m, &mut terms);
        for (k, b) in sup {
            *terms.ded.entry(k).or_default() += b;
            *terms.amount.get_mut(&k).unwrap() -= b;
        }
        terms
    }
}
type Bill = [Key; 4];
fn rbill(m: &Map, [l, u, v, r]: Bill) -> Bill {
    [
        [l, u, v, r],
        [flip(&m.d, r), rev(m, v), rev(m, u), flip(&m.d, l)],
    ]
    .into_iter()
    .flat_map(|p| {
        m.best[first(p[1])]
            .iter()
            .map(move |&j| p.map(|x| act(m, x, j)))
    })
    .min()
    .unwrap()
}
fn armkey(m: &Map, x: Bill) -> Bill {
    m.best[first(x[0])]
        .iter()
        .map(|&j| x.map(|a| act(m, a, j)))
        .min()
        .unwrap()
}
fn armcharges(
    m: &Map,
    arms: &HashMap<Bill, I>,
    tags: &HashMap<WK, I>,
) -> (HashMap<Bill, I>, HashMap<Angle, I>) {
    let mut by = HashMap::<WK, Vec<(Key, I)>>::new();
    let mut inverse = vec![];
    for p in &m.d.maps {
        inverse.push(
            m.d.maps
                .iter()
                .position(|g| (0..N).all(|i| p[g[i] as usize] as usize == i))
                .unwrap(),
        );
    }
    for (&[u, v, w, l], &a) in arms {
        let k = [u, v, w];
        for &g in &m.best[first(u)] {
            if k.map(|x| act(m, x, g)) == k {
                by.entry(k).or_default().push((act(m, l, g), a));
            }
        }
    }
    for v in by.values_mut() {
        v.sort_by_key(|x| -x.1);
    }
    let mut owe = HashMap::new();
    let mut fee = HashMap::new();
    let mut pairs = 0;
    for (&t, &z) in tags {
        let [u, v, w] = t;
        let Some(lhs) = by.get(&t) else {
            continue;
        };
        let r = [rev(m, v), rev(m, u), rev(m, w)];
        let &g = m.best[first(r[0])]
            .iter()
            .min_by_key(|&&j| r.map(|x| act(m, x, j)))
            .unwrap();
        let Some(rhs) = by.get(&r.map(|x| act(m, x, g))) else {
            continue;
        };
        for &(l, a) in lhs {
            if a + rhs[0].1 <= z {
                break;
            }
            for &(b, h) in rhs {
                if a + h <= z {
                    break;
                }
                pairs += 1;
                let res = a + h - z;
                let r = flip(&m.d, act(m, b, inverse[g]));
                high(&mut owe, rbill(m, [l, u, v, r]), res);
                high(&mut fee, angle(m, [u, v]), res);
            }
        }
    }
    println!(
        "arm costs {} tags {} pairs {} owe {} fees {}",
        arms.len(),
        tags.len(),
        pairs,
        owe.len(),
        fee.len()
    );
    (owe, fee)
}

fn directangle(m: &Map, p: Angle) -> Angle {
    m.best[first(p[0])]
        .iter()
        .map(|&j| p.map(|x| act(m, x, j)))
        .min()
        .unwrap()
}
fn roleq(m: &Map, [a, b, c]: WK) -> WK {
    [[a, b, c], [a, c, b].map(|e| rev(m, e))]
        .into_iter()
        .flat_map(|p| {
            m.best[first(p[0])]
                .iter()
                .map(move |&j| p.map(|v| act(m, v, j)))
        })
        .min()
        .unwrap()
}
fn prepaid(m: &Map, q: &mut Terms) {
    let mut loss = HashMap::new();
    for (&[e, l, r], &v) in &q.p {
        let due = -v - get(&q.limit, nx(m, e));
        if due <= 0 {
            continue;
        }
        let a = directangle(m, [ex(e), r]);
        let b = directangle(m, refl(m, [ex(l), e]));
        assert!(q.amount.contains_key(&angle(m, a)) && q.amount.contains_key(&angle(m, b)));
        high(&mut loss, a, half(due));
        high(&mut loss, b, half(due));
    }
    for (&k, a) in &mut q.amount {
        let p = get(&loss, directangle(m, k)) + get(&loss, directangle(m, refl(m, k)));
        if p > 0 {
            q.ded.insert(k, p);
            *a -= p;
        }
    }
    q.reserve = q.limit.clone();
    println!(
        "endpoint restore {} affected fees {}",
        loss.len(),
        q.ded.len()
    );
}
fn qresolve(m: &Map, q: &mut Terms, zmap: HashMap<WK, I>) {
    let mut preds = HashMap::<Key, Vec<(Key, I)>>::new();
    let mut next = HashMap::<Angle, I>::new();
    let mut firsts = HashMap::new();
    let mut mirror = vec![];
    for p in &m.d.maps {
        mirror.push(
            m.d.maps
                .iter()
                .position(|g| (0..N).all(|i| p[g[i] as usize] as usize == i))
                .unwrap(),
        );
    }
    for (&k, &w) in &q.amount {
        if k[0][0] != BL {
            continue;
        }
        for [x, y] in [k, refl(m, k)] {
            let h = sg(m, x);
            high(&mut firsts, h, w);
            let a = sg(m, y);
            let tag = directangle(m, [x, y]);
            next.insert(tag, w);
            for &j in &m.best[first(y)] {
                if act(m, y, j) == a {
                    preds.entry(a).or_default().push((act(m, x, j), w));
                }
            }
        }
    }
    for p in preds.values_mut() {
        p.sort_unstable();
        p.dedup();
    }
    let mut second = firsts.clone();
    let mut starts = HashMap::<Angle, Vec<(Key, Key, I)>>::new();
    let mut count = 0u64;
    for (&[x, y], &c) in &next {
        let mut v = vec![];
        for &(u, b) in preds.get(&x).into_iter().flatten() {
            count += 1;
            let h = get(&zmap, roleq(m, [x, y, u]));
            let r = sg(m, u);
            high(&mut second, r, b + c + h);
            v.push((u, r, b + h));
        }
        starts.insert([x, y], v);
    }
    println!("Q exact two-step paths {count}");
    let mut counts = [0u64; 6];
    let old = q.extra.len();
    for (&k, v) in &starts {
        let across = refl(m, k);
        let back = directangle(m, across);
        if back < k {
            continue;
        }
        let j = *m.best[first(across[0])]
            .iter()
            .find(|&&i| across.map(|e| act(m, e, i)) == back)
            .unwrap();
        let c = next[&k];
        let mut end = vec![];
        for &(a, h, w) in &starts[&back] {
            let z = rev(m, act(m, a, mirror[j]));
            end.push((z, w, get(&second, h), get(&firsts, h)));
        }
        for &(u, x, a) in v {
            let l = get(&firsts, x);
            let t = get(&second, x);
            for &(z, b, d, f) in &end {
                counts[0] += 1;
                let fee = c + a + b;
                if fee <= 0 {
                    continue;
                }
                if !m.d.has[z[4] as usize * N + u[4] as usize] {
                    continue;
                }
                counts[1] += 1;
                if z[3] != BL && !m.tri.contains(&tri([z[3], z[4], u[1]])) {
                    continue;
                }
                if u[2] != BL && !m.tri.contains(&tri([z[4], u[1], u[2]])) {
                    continue;
                }
                counts[2] += 1;
                let base = half((l + f).max(t).max(d));
                if fee <= base {
                    continue;
                }
                counts[3] += 1;
                let key = angle(m, [z, u]);
                if q.amount.contains_key(&key) {
                    counts[4] += 1;
                    continue;
                }
                let x = q.extra.entry(key).or_default();
                if *x > -fee {
                    counts[5] += 1;
                    *x = -fee;
                }
            }
        }
    }
    println!(
        "Q actual paths {:?} extra {}",
        &counts[..5],
        q.extra.len() - old
    );
    q.second = second;
}

struct Path {
    id: HashMap<Key, u32>,
    keys: Vec<Key>,
    inverse: Vec<u32>,
    first: Vec<I>,
    second: Vec<I>,
    debit: Vec<I>,
    tcap: I,
    qcap: I,
}
impl Path {
    fn build(m: &Map, q: &Terms) -> Self {
        let mut id = HashMap::new();
        let mut keys = Vec::new();
        for &k in q.amount.keys() {
            for x in k.into_iter().chain(refl(m, k)) {
                let y = sg(m, x);
                id.entry(y).or_insert_with(|| {
                    let i = keys.len();
                    keys.push(y);
                    i as u32
                });
            }
        }
        for &k in q.extra.keys() {
            for x in k.into_iter().chain(refl(m, k)) {
                let y = sg(m, x);
                id.entry(y).or_insert_with(|| {
                    let i = keys.len();
                    keys.push(y);
                    i as u32
                });
            }
        }
        let n = keys.len();
        let nil = n as u32;
        let mut inv = keys
            .iter()
            .map(|&x| id[&sg(m, rev(m, x))])
            .collect::<Vec<_>>();
        inv.push(nil);
        let mut adj = vec![HashMap::<u32, I>::new(); n + 1];
        let mut debit = vec![0i64; n + 1];
        for (&k, &a) in &q.amount {
            for [u, v] in [k, refl(m, k)] {
                let i = id[&sg(m, u)];
                let j = id[&sg(m, v)];
                let value = a + get(&q.ded, k);
                let e = adj[i as usize].entry(j).or_insert(value);
                *e = (*e).max(value);
                debit[j as usize] = debit[j as usize].max(half(-a));
            }
        }
        for (&k, &a) in &q.extra {
            for [_, v] in [k, refl(m, k)] {
                let i = id[&sg(m, v)] as usize;
                debit[i] = debit[i].max(half(-a));
            }
        }
        let adj = adj
            .into_iter()
            .map(|row| {
                let mut v = row.into_iter().collect::<Vec<_>>();
                v.sort_unstable();
                v
            })
            .collect::<Vec<_>>();
        let mut bounds = vec![vec![0; n + 1]];
        for _ in 0..3 {
            let previous = bounds.last().unwrap();
            let mut best = previous.clone();
            for (i, row) in adj.iter().enumerate() {
                for &(j, a) in row {
                    best[i] = best[i].max(a + previous[j as usize]);
                }
            }
            bounds.push(best);
        }

        for i in 0..n {
            let tri = keys[i][0] != BL;
            let amount = if tri {
                bounds[1][i]
            } else {
                get(&q.second, keys[i]).max(bounds[1][i])
            };
            if !tri {
                bounds[2][i] = amount;
            }
            debit[i] = debit[i].max(half(amount));
        }
        println!("normalized angular states {n}");
        Self {
            id,
            keys,
            inverse: inv,
            first: bounds[1].clone(),
            second: bounds[2].clone(),
            debit,
            tcap: q.tcap,
            qcap: q.qcap,
        }
    }
    fn locate(&self, m: &Map, k: Key) -> u32 {
        self.id
            .get(&sg(m, k))
            .copied()
            .unwrap_or(self.keys.len() as u32)
    }
    #[inline]
    fn omitted(&self, u: u32, v: u32, tri: bool) -> I {
        let y = v as usize;
        let z = self.inverse[u as usize] as usize;
        let a = self.first[y];
        let b = self.first[z];
        let cap = if tri { self.tcap } else { self.qcap };
        let k = if tri {
            half(a.max(b))
        } else {
            half((a + b).max(self.second[y]).max(self.second[z]))
        };
        assert!(k <= cap);
        -k
    }
}
fn fullslot(e: Key) -> bool {
    e[0] != BL && e[2] != BL
}
fn wings(d: &Dict, t: &[W], y: &[W]) -> Vec<WK> {
    let n = t.len();
    let mut e = [VOID; 24];
    let inv = |x: W| if x == BL { BL } else { d.inv[x as K] };
    for i in 0..n {
        let p = (i + n - 1) % n;
        e[i] = [
            if y[p] == BL { BL } else { t[p] },
            t[i],
            if y[i] == BL { BL } else { t[(i + 1) % n] },
            y[i],
            d.inv[t[i] as K],
            inv(y[p]),
        ];
    }
    (0..n)
        .map(|i| {
            let p = (i + n - 1) % n;
            [e[i], e[p], e[(i + 1) % n]]
        })
        .collect()
}
type Joint = [Key; 5];
type JointId = (Joint, u32, u32);
fn richer(m: &Map, [u, v, w, l, r]: Joint, x: u32, y: u32) -> JointId {
    let direct = [u, v, w, l, r];
    let mirror = [
        rev(m, u),
        rev(m, w),
        rev(m, v),
        flip(&m.d, r),
        flip(&m.d, l),
    ];
    let s = |x: Joint| {
        m.best[first(x[0])]
            .iter()
            .map(|&g| x.map(|e| act(m, e, g)))
            .min()
            .unwrap()
    };
    (s(direct), x, y).min((s(mirror), y, x))
}
fn opposite([u, v, w, l, r]: Joint) -> Joint {
    [ex(u), r, ex(l), ex(w), v]
}
fn stem(m: &Map, p: WK) -> WK {
    m.best[first(p[0])]
        .iter()
        .map(|&g| p.map(|e| act(m, e, g)))
        .min()
        .unwrap()
}
fn other(m: &Map, u: Key, w: Key, c: Key) -> WK {
    stem(m, [rev(m, u), rev(m, w), flip(&m.d, c)])
}
const TOLL: I = 38 * D / 1000;
const TLOSS: I = 45737200000;
const QLOSS: I = 87041200000;
#[derive(Default)]
struct Offers {
    d1: HashMap<Key, I>,
    b1: HashMap<Angle, I>,
    e: HashMap<Key, I>,
    g: HashMap<Key, I>,
    h: HashMap<(Bill, u32), I>,
    q: HashMap<Angle, I>,
    y: HashMap<Angle, I>,
    v: HashMap<WK, I>,
    r: HashMap<WK, I>,
    p: HashMap<JointId, I>,
}
type Active = HashMap<Vec<W>, (I, u32)>;
fn input(folder: &str, s: &str) -> std::io::Lines<BufReader<File>> {
    BufReader::new(File::open(format!("{folder}/{s}")).unwrap()).lines()
}
impl Offers {
    fn read(m: &Map, folder: &str) -> Self {
        let mut f = Self::default();
        for file in ["owners", "angles", "marks", "roles", "skew", "extra"] {
            let mut n = 0;
            for row in input(folder, file) {
                let line = row.unwrap();
                let mut a = line.split_ascii_whitespace();
                let tag = a.next().unwrap();
                let b = a.next().unwrap().parse::<I>().unwrap();
                assert!((-5 * D..=5 * D).contains(&b));
                n += 1;
                let next = |j: &mut std::str::SplitAsciiWhitespace| {
                    let k = fields::<6>(j);
                    assert!(k[1] < BL && k[4] == m.d.inv[k[1] as K]);
                    k
                };
                match tag {
                    "D" => {
                        let key = nx(m, next(&mut a));
                        assert!(f.d1.insert(key, b).is_none());
                    }
                    "B" => {
                        let k = angle(m, [next(&mut a), next(&mut a)]);
                        assert!(f.b1.insert(k, b).is_none());
                    }
                    "E" => scalar(m, &mut f.e, next(&mut a), b),
                    "G" => {
                        let e = next(&mut a);
                        for (k, x) in [(e, b), (flip(&m.d, e), -b)] {
                            if let Some(old) = f.g.insert(sg(m, k), x) {
                                assert_eq!(old, x);
                            }
                        }
                    }
                    "Q" | "Y" => {
                        let key = angle(m, std::array::from_fn(|_| next(&mut a)));
                        assert_eq!(key[0][0] == BL, tag == "Q");
                        if tag == "Y" {
                            assert!(b >= 0);
                            assert!(f.y.insert(key, b).is_none());
                        } else {
                            assert!(b <= TOLL);
                            assert!(f.q.insert(key, b).is_none());
                        }
                    }
                    "V" => {
                        let key = stem(m, std::array::from_fn(|_| next(&mut a)));
                        assert!(key[0][2] == BL);
                        assert!(f.v.insert(key, b).is_none());
                    }
                    "R" => {
                        let key = roleq(m, std::array::from_fn(|_| next(&mut a)));
                        assert!(b <= TAU);
                        assert!(f.r.insert(key, b).is_none());
                    }
                    "H" => {
                        let t = a.next().unwrap().parse::<u32>().unwrap();
                        let key = rbill(m, std::array::from_fn(|_| next(&mut a)));
                        assert!(f.h.insert((key, t), b).is_none());
                    }
                    "P" => {
                        let [t, s] =
                            std::array::from_fn(|_| a.next().unwrap().parse::<u32>().unwrap());
                        let key = std::array::from_fn(|_| next(&mut a));
                        for (k, x) in [
                            (richer(m, key, t, s), b),
                            (richer(m, opposite(key), s, t), -b),
                        ] {
                            if let Some(old) = f.p.insert(k, x) {
                                assert_eq!(x, old);
                            }
                        }
                    }
                    _ => panic!("unknown {tag}"),
                }
                assert!(a.next().is_none());
            }
            println!("input {file} lines {n}");
        }
        f
    }
}
fn base_step(m: &Map, q: &Terms, path: &Path, u: Key, v: Key) -> I {
    let h = angle(m, [u, v]);
    let a = q
        .amount
        .get(&h)
        .or_else(|| q.extra.get(&h))
        .copied()
        .unwrap_or_else(|| path.omitted(path.locate(m, u), path.locate(m, v), u[0] != BL));
    a + get(&q.ded, h)
}

const PL: i64 = 2782000000;

pub fn evaluate(
    dir: &str,
    rows: &[super::Owner],
    edges: &[[u32; 3]],
    jobs: usize,
) -> Vec<[i64; 3]> {
    let m = &Map::new();
    let q = &Terms::read(
        m,
        "supplement/certificate/initial/prices.txt",
        &format!("{dir}/initial.txt"),
    );
    let path = &Path::build(m, q);
    let f = &Offers::read(m, dir);
    let fit = &four::prepare()
        .terms()
        .iter()
        .copied()
        .collect::<HashSet<_>>();
    let d = &m.d;
    let mut tags = vec![];
    let mut arms = vec![];
    let mut dues = vec![];
    let mut alpha = vec![];
    let mut prev = vec![];
    for owner in rows {
        let desired = owner.shift;
        let hot = owner.tag;
        let n = owner.data.len() / 2;
        let t = owner.data.iter().copied().step_by(2).collect::<Vec<_>>();
        let y = owner.data[1..]
            .iter()
            .copied()
            .step_by(2)
            .collect::<Vec<_>>();
        tags.extend(std::iter::repeat_n(hot, n));
        let v = wings(d, &t, &y);
        let marked = y.iter().filter(|&&j| j == BL).count() as i64;
        let c = 12 - 2 * n as i64 - marked;
        let mut score = -12 * D * c;
        let mut charge = 0;
        let pos = arms.len();
        for (i, &[e, l, r]) in v.iter().enumerate() {
            let [u, w] = [ex(e), v[(i + 1) % n][2]];
            let pair = angle(m, [u, r]);
            let k = rbill(m, [l, u, r, w]);
            let mut cost = get(&f.e, nx(m, e))
                + get(&q.price, nx(m, e))
                + q.p
                    .get(&name(m, [e, l, r]))
                    .copied()
                    .unwrap_or(-get(&q.limit, nx(m, e)));
            if hot >= 0 {
                if e[2] == BL {
                    cost -= get(&f.v, stem(m, [u, r, l]));
                }
                if e[0] == BL {
                    cost -= get(&f.v, other(m, e, ex(l), r));
                }
            }
            if hot < 0 {
                let fee = get(&f.d1, nx(m, e));
                if e[0] == BL {
                    cost -= fee;
                }
                if e[2] == BL {
                    cost -= fee;
                }
            }
            let base = base_step(m, q, path, u, r);
            let mut a0 = -base;
            a0 += if e[2] == BL {
                if hot < 0 {
                    TOLL + get(&f.b1, pair)
                } else {
                    -get(&f.q, pair)
                }
            } else {
                let old = get(&q.owe, k);
                old + if hot < 0 {
                    get(&f.y, pair)
                } else {
                    -get(&f.h, (k, hot as u32))
                }
            };
            let k = cost * 12 - 6 * PL * i64::from(hot >= 0 && e[0] == BL && e[2] == BL);
            dues.push(k);
            alpha.push(a0);
            score += k - 12 * a0;
            prev.push(pos + (i + n - 1) % n);
            let ca = if e[2] == BL { 3 * QLOSS } else { 4 * TLOSS };
            charge += ca;
        }
        assert_eq!(
            score - charge,
            desired,
            "slot {pos} owner {hot} t={t:?} y={y:?}"
        );
        arms.extend(v);
    }

    let nz = edges.len();
    let mut score = vec![[0i64; 3]; nz];
    assert!(jobs > 0);
    std::thread::scope(|scope| {
        let tags = &tags;
        let prev = &prev;
        let arms = &arms;
        let alpha = &alpha;
        let dues = &dues;
        for (block, seg) in score.chunks_mut(nz.div_ceil(jobs)).enumerate() {
            scope.spawn(move || {
                for (h, sink) in seg.iter_mut().enumerate() {
                    let ind = block * nz.div_ceil(jobs) + h;
                    if ind == 0 {
                        continue;
                    }
                    let [i, j, flags] = edges[ind].map(|v| v as usize);
                    let g = flags / 8;
                    let neg = g >= 48;
                    let [e, l, v] = arms[i];
                    let u = ex(e);
                    let [m0, x, y] = arms[j];
                    let [h1, p, c] = if neg {
                        [m0, y, x].map(|a| flip(d, a))
                    } else {
                        [m0, x, y]
                    };
                    let [e1, t, c] = [h1, p, c].map(|x| act(m, x, g % 48));
                    assert_eq!(u, e1);
                    let w = ex(t);
                    let joint = [u, v, w, l, c];
                    let names = [tags[i], tags[j]];
                    let hot = names.iter().all(|&z| z >= 0);
                    let sides = [joint, opposite(joint)];
                    if sides.iter().any(|&[u, v, w, ..]| {
                        u[0] != BL
                            && (!possible(m, fit, u, v)
                                || !possible(m, fit, v, w)
                                || !possible(m, fit, w, u))
                    }) {
                        *sink = [i64::MAX; 3];
                        continue;
                    }
                    let tt = sides.map(|k| k[0][0] != BL);
                    let costs = sides.map(|[u, v, w, l, r]| {
                        let root = roleq(m, [u, v, w]);
                        if u[0] == BL {
                            let supplement = if hot {
                                get(&f.r, roleq(m, [u, v, w]))
                            } else {
                                0
                            };
                            get(&q.zz, root) + supplement
                        } else {
                            get(&q.ff, root)
                                + get(&q.alpha, armkey(m, [u, v, w, l]))
                                + get(
                                    &q.alpha,
                                    armkey(m, [rev(m, u), rev(m, w), rev(m, v), flip(d, r)]),
                                )
                        }
                    });
                    let both = dues[i] + dues[j];
                    if tt[0] == tt[1] {
                        assert!(
                            12 * (costs[0] + costs[1]) >= both,
                            "contact {i} {j} {g} {tt:?} {costs:?} {both}"
                        );
                    }
                    let two = match tt {
                        [true, true] => {
                            let phi = if hot {
                                get(&f.p, richer(m, joint, names[0] as u32, names[1] as u32))
                            } else {
                                0
                            };
                            let diff = 12 * (costs[0] - costs[1] - 2 * phi);
                            [both + diff, both - diff]
                        }
                        [false, false] => {
                            sink[2] = 12 * (costs[0] + costs[1]) - both;
                            [24 * costs[0], 24 * costs[1]]
                        }
                        [false, true] => [24 * costs[0], 2 * (both - 12 * costs[0])],
                        [true, false] => [2 * (both - 12 * costs[1]), 24 * costs[1]],
                    };
                    let cos1 = [i, prev[i]];
                    let cos2 = if neg { [j, prev[j]] } else { [prev[j], j] };
                    for side in 0..2 {
                        let b = two[side] / 2
                            - 6 * (alpha[cos1[side]] + alpha[cos2[side]])
                            - (if tt[side] { 4 * TLOSS } else { 3 * QLOSS });
                        sink[side] = b;
                    }
                }
            });
        }
    });
    score
}
