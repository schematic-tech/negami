//! Enumerate every declaration below the weighted cutoff by exact lifts.
//! The two distinguished records receive a bonus on their transitions.
//! Every output row retains its initial score and the canonical word list.
//! The initial price functions implement the angular ledger. All prices and all path comparisons are integers.
#[path = "../../lib/fees/marks.rs"]
mod marks;
#[path = "../../lib/fees/pairs.rs"]
mod pairs;
const TAU: i64 = 140175 * (D / 1000000);
const D: i64 = 199584000000000;
const H: i64 = 93804480000000;
#[path = "../../lib/quads/pricer.rs"]
#[allow(dead_code)]
mod four;
#[allow(dead_code)]
#[path = "../../lib/turns/support.rs"]
mod support;
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader};
use support::{pricer, Dict, N};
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
        pairs::check(m, &p, &arms, &rights, &zmap);
        marks::check(m, &amount, &zmap);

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
#[derive(Clone, Copy)]
struct Tag {
    left: u32,
    right: u32,
    cost: I,
}
#[derive(Default)]
struct Menu {
    first: HashMap<[u16; 3], usize>,
    src: HashMap<Key, u32>,
    dst: HashMap<Key, u32>,
    tags: Vec<Tag>,
    dedup: HashMap<(u32, u32), u32>,
    cache: HashMap<Key, u32>,
}
impl Menu {
    fn orient(&mut self, m: &Map, k: Key, x: [u16; 3]) -> Key {
        if x[2] == BL {
            return k;
        }
        let map = *self.first.entry(x).or_insert_with(|| {
            *m.best[x[0] as K]
                .iter()
                .min_by_key(|&&i| x.map(|z| m.d.maps[i][z as K]))
                .unwrap()
        });
        act(m, k, map)
    }
    fn encode(&mut self, m: &Map, q: &Terms, k: Key) -> u32 {
        if let Some(&j) = self.cache.get(&k) {
            return j;
        }
        let [a, t, c, y, _, v] = k;
        let x = if v == BL { BL } else { m.d.inv[v as usize] };
        let a = self.orient(m, k, [a, t, x]);
        let b = self.orient(m, ex(k), [t, c, y]);
        let n = self.dst.len() as u32;
        let j = *self.dst.entry(a).or_insert(n);
        let n = self.src.len() as u32;
        let h = *self.src.entry(b).or_insert(n);
        let id = *self.dedup.entry((j, h)).or_insert_with(|| {
            let id = self.tags.len() as u32;
            let k = nx(m, k);
            let cost = 2 * q.den - TAU + shift(k) + q.den * (y == BL) as I + get(&q.price, k)
                - get(&q.reserve, k);
            self.tags.push(Tag {
                left: j,
                right: h,
                cost,
            });
            id
        });
        self.cache.insert(k, id);
        id
    }
}
struct System {
    tags: Vec<Tag>,
    src: Vec<(u32, bool)>,
    dst: Vec<u32>,
    present: Vec<Vec<(u32, I)>>,
    path: Path,
}
impl System {
    fn new(m: &Map, q: &Terms, menu: Menu) -> Self {
        let path = Path::build(m, q);
        let mut src = vec![(0, false); menu.src.len()];
        let mut dst = vec![0; menu.dst.len()];
        let mut tags = menu.tags;
        for (&k, &id) in &menu.src {
            src[id as usize] = (path.locate(m, k), k[0] != BL);
        }
        for (&k, &id) in &menu.dst {
            dst[id as usize] = path.locate(m, k);
        }
        for tag in &mut tags {
            tag.cost -= path.debit[dst[tag.left as usize] as usize]
                + path.debit[path.inverse[src[tag.right as usize].0 as usize] as usize];
        }
        let mut present = vec![vec![]; src.len()];
        for (&k, &amount) in q.amount.iter().chain(q.extra.iter()) {
            for [u, v] in [k, refl(m, k)] {
                assert_eq!(u[0] == BL, v[0] == BL);
                let shared = [u[4], u[5], u[0]];
                let common = if u[0] == BL {
                    [BL; 3]
                } else {
                    shared.map(|z| {
                        m.d.maps[menu.first.get(&shared).copied().unwrap_or_else(|| {
                            *m.best[shared[0] as usize]
                                .iter()
                                .min_by_key(|&&i| shared.map(|s| m.d.maps[i][s as usize]))
                                .unwrap()
                        })][z as usize]
                    })
                };
                for g in 0..48 {
                    if u[0] != BL && shared.map(|z| m.d.maps[g][z as usize]) != common {
                        continue;
                    }
                    let Some(&i) = menu.src.get(&act(m, u, g)) else {
                        continue;
                    };
                    let Some(&j) = menu.dst.get(&act(m, v, g)) else {
                        continue;
                    };
                    present[i as usize].push((j, amount));
                }
            }
        }
        let mut count = 0;
        for row in &mut present {
            row.sort_unstable();
            row.dedup();
            assert!(row.windows(2).all(|w| w[0].0 != w[1].0));
            count += row.len();
        }
        println!(
            "tags {} src {} dst {} listed joins {count}",
            tags.len(),
            src.len(),
            dst.len()
        );
        Self {
            tags,
            src,
            dst,
            present,
            path,
        }
    }
    #[inline]
    fn gain(&self, x: u32, y: u32) -> I {
        let i = self.tags[x as usize].right as usize;
        let j = self.tags[y as usize].left;
        let (a, tri) = self.src[i];
        let b = self.dst[j as usize];
        let u = &self.present[i];
        let price = u
            .binary_search_by_key(&j, |x| x.0)
            .map_or_else(|_| self.path.omitted(a, b, tri), |v| u[v].1);
        let h = price
            + self.path.debit[self.path.inverse[a as usize] as usize]
            + self.path.debit[b as usize];
        assert!(h >= 0);
        h
    }
}

fn fullslot(e: Key) -> bool {
    e[0] != BL && e[2] != BL
}
#[derive(Clone, Copy)]
struct Edge {
    v: u32,
    id: u32,
    low: i64,
    prefix: i64,
}
struct Graph {
    roots: usize,
    labels: Vec<[u16; 2]>,
    start: Vec<usize>,
    edges: Vec<Edge>,
    reach: Vec<u64>,
}
impl Graph {
    fn graphs(m: &Map, q: &Terms) -> (Vec<Self>, Menu) {
        let d = &m.d;
        let z = pricer::prepare();
        let mut menu = Menu::default();
        let mut graphs = vec![];
        for o in z.orbits() {
            let n = o.states.len() - 1;
            // Lift state (a,t) by the triangle word x preceding t.
            let turns = (0..n)
                .map(|i| m.options(o.states[i].tile, o.second_tile(i)))
                .collect::<Vec<_>>();
            let mut start_id = vec![0usize];
            for q in &turns {
                start_id.push(start_id.last().unwrap() + q.len());
            }
            let roots = start_id[o.roots];
            let mut labels = Vec::with_capacity(start_id[n]);
            let mut start = Vec::with_capacity(start_id[n] + 1);
            let mut edges = vec![];
            for i in 0..n {
                let a = o.states[i].tile;
                let t = o.second_tile(i);
                let u = d.reciprocal(t);
                assert_eq!(start_id[i], labels.len());
                for &x in turns[i] {
                    let v = if x == N as u16 { x } else { d.reciprocal(x) };
                    labels.push([a, x]);
                    start.push(edges.len());
                    for &h in o.next(i) {
                        let j = h.dst as usize;
                        let c = o.second_tile(j);
                        for (r, &y) in turns[j].iter().enumerate() {
                            if y != BL && v != BL && !m.tri.contains(&tri([y, u, v])) {
                                continue;
                            }
                            let id = menu.encode(
                                m,
                                q,
                                [
                                    if v == BL { BL } else { a },
                                    t,
                                    if y == BL { BL } else { c },
                                    y,
                                    u,
                                    v,
                                ],
                            );
                            let dst = start_id[j] + r;
                            assert!(dst < roots || dst >= labels.len());
                            edges.push(Edge {
                                v: dst.try_into().unwrap(),
                                id,
                                low: INF,
                                prefix: INF,
                            });
                        }
                    }
                }
            }
            start.push(edges.len());
            graphs.push(Self {
                roots,
                labels,
                start,
                edges,
                reach: vec![],
            });
        }
        println!(
            "orbits {} roots {} nodes {} transitions {} records {}",
            graphs.len(),
            graphs.iter().map(|q| q.roots).sum::<usize>(),
            graphs.iter().map(|q| q.labels.len()).sum::<usize>(),
            graphs.iter().map(|q| q.edges.len()).sum::<usize>(),
            menu.cache.len()
        );
        menu.cache = HashMap::new();
        menu.dedup = HashMap::new();
        graphs.sort_unstable_by_key(|g| std::cmp::Reverse(g.edges.len()));
        (graphs, menu)
    }
    fn suffix(&mut self, z: &System) {
        let n = self.labels.len();
        let cols = self.roots.div_ceil(64);
        let mut bits = vec![0u64; n * cols];
        let mut row = vec![0u64; cols];
        for u in (0..n).rev() {
            row.fill(0);
            let lo = self.start[u];
            let hi = self.start[u + 1];
            for i in lo..hi {
                let e = self.edges[i];
                let v = e.v as usize;
                let mut best = INF;
                if v < self.roots {
                    row[v / 64] |= 1u64 << (v % 64);
                    for f in &self.edges[self.start[v]..self.start[v + 1]] {
                        best = best.min(z.gain(e.id, f.id));
                        if best == 0 {
                            break;
                        }
                    }
                } else {
                    assert!(v > u);
                    for (a, b) in row.iter_mut().zip(&bits[v * cols..v * cols + cols]) {
                        *a |= b;
                    }
                    for f in &self.edges[self.start[v]..self.start[v + 1]] {
                        if f.low >= best {
                            break;
                        }
                        best = best.min(f.low + z.gain(e.id, f.id));
                    }
                }
                if best < INF {
                    self.edges[i].low = best + z.tags[e.id as usize].cost;
                }
            }
            bits[u * cols..u * cols + cols].copy_from_slice(&row);
            self.edges[lo..hi].sort_unstable_by_key(|e| e.low);
        }
        self.reach = (0..cols)
            .flat_map(|j| (0..n).map(|i| bits[i * cols + j]).collect::<Vec<_>>())
            .collect();
    }
    // An arc after transition i, leading to transition j, carries
    // joining gain + low[j] - (low[i] - cost[i]). All are nonnegative.
    fn compress(&mut self, z: &System, bound: i64) -> (Vec<usize>, Vec<(I, u32)>) {
        let mut offsets = Vec::with_capacity(self.edges.len() + 1);
        let mut choices = vec![];
        for u in 0..self.labels.len() {
            for i in self.start[u]..self.start[u + 1] {
                let e = self.edges[i];
                let v = e.v as usize;
                let base = if u < self.roots { e.low } else { e.prefix };
                offsets.push(choices.len());
                if base > bound || v < self.roots {
                    continue;
                }
                let tail = e.low - z.tags[e.id as usize].cost;
                for j in self.start[v]..self.start[v + 1] {
                    let f = self.edges[j];
                    let h = base + f.low - tail;
                    if h > bound {
                        break;
                    }
                    let inc = f.low - tail + z.gain(e.id, f.id);
                    assert!(inc >= 0);
                    if base + inc <= bound {
                        let shift = j - self.start[v];
                        assert!(shift <= 65535);
                        choices.push((inc, shift as u32));
                        self.edges[j].prefix = self.edges[j].prefix.min(base + inc);
                    }
                }
                choices[offsets[i]..].sort_unstable();
            }
        }
        offsets.push(choices.len());
        (offsets, choices)
    }
}
struct Collector<'a> {
    g: &'a Graph,
    z: &'a System,
    bound: i64,
    offsets: &'a [usize],
    choices: &'a [(I, u32)],
    m: &'a Map,
    q: &'a Terms,
    hits: [u64; 25],
    ties: Vec<(I, Vec<W>)>,
    hit: Vec<u32>,
    arrive: Vec<i64>,
    t: [u16; 24],
    y: [u16; 24],
    root: usize,
    first: u32,
    visits: u64,
    closed: u64,
}
impl Collector<'_> {
    fn accept(&mut self, n: usize, value: I) {
        let m = self.m;
        let q = self.q;
        let d = &m.d;
        let mut score = 0;
        let mut correction = 0;
        let mut slack = 0;
        let mut e = [VOID; 24];
        let mut count = 0;
        let t = |i: usize| self.t[i % n];
        let y = |i: usize| self.y[i % n];
        for i in 0..n {
            let j = i + n - 1;
            e[i] = [
                if y(j) == BL { BL } else { t(j) },
                t(i),
                if y(i) == BL { BL } else { t(i + 1) },
                y(i),
                d.inv[t(i) as K],
                if y(j) == BL { BL } else { d.inv[y(j) as K] },
            ];
            count += (y(i) == BL) as usize;
        }
        for i in 0..n {
            let u = e[i];
            let a = nx(m, u);
            let v = e[(i + 1) % n];
            let z = ex(u);
            let base = 2 * q.den + (y(i) == BL) as I * q.den;

            let h = angle(m, [z, v]);
            let price = match q.amount.get(&h).or_else(|| q.extra.get(&h)) {
                Some(&x) => x,
                None => self.z.path.omitted(
                    self.z.path.locate(m, z),
                    self.z.path.locate(m, v),
                    u[2] != BL,
                ),
            };
            let low = get(&q.reserve, a);
            score += base + get(&q.price, a) - low + price;
            correction += shift(a);
            slack += get(&q.ded, h);
            if fullslot(u) && fullslot(v) {
                slack -= get(&q.owe, rbill(m, [e[(i + n - 1) % n], z, v, e[(i + 2) % n]]));
            }
            {
                let f = name(m, [u, e[(i + n - 1) % n], v]);
                let actual = q.p.get(&f).copied().unwrap_or(-get(&q.limit, a));
                slack += low + actual;
            }
        }
        assert!(slack >= 0);
        assert_eq!(value, score + correction - TAU * n as I);
        let w = score - 12 * q.den + slack;
        let goal = if n == 5 && count == 0 { -D / 20 } else { 0 };
        assert!(
            w >= goal,
            "degree {n} marks {count} gap {} {:?} {:?}",
            w - goal,
            &self.t[..n],
            &self.y[..n]
        );
        if w + correction < TAU * n as I {
            self.hits[n] += 1;
            self.ties.push((w, canon(m, &self.t[..n], &self.y[..n])));
        }
    }
    fn extend(&mut self, step: usize, k: usize, value: i64) -> bool {
        let g = self.g;
        let e = g.edges[step];
        let v = e.v as usize;
        if v < g.roots {
            if v != self.root || k < 4 {
                return false;
            }
            self.closed += 1;
            let final_gain = self.z.gain(e.id, self.first);
            let minimum = e.low - self.z.tags[e.id as usize].cost;
            assert!(final_gain >= minimum);
            let score = value + final_gain - minimum;
            if score <= self.bound {
                self.accept(k, score);
            }
            // Pre-closing feasibility suffices. Do not cache a failure
            // that depends on a particular initial transition.
            return true;
        }
        let key = self.root as u32;
        if k >= 3 && self.hit[step] == key && self.arrive[step] <= value {
            return false;
        }
        if (g.reach[(self.root / 64) * g.labels.len() + v] >> (self.root % 64)) & 1 == 0 {
            return false;
        }
        assert!(k < 24);
        [self.t[k], self.y[k]] = g.labels[v];
        let mut ok = false;
        for &packed in &self.choices[self.offsets[step]..self.offsets[step + 1]] {
            let next = value + packed.0;
            if next > self.bound {
                break;
            }
            let dest = g.start[v] + packed.1 as usize;
            self.visits += 1;
            ok |= self.extend(dest, k + 1, next);
        }
        if k >= 3 && !ok {
            self.hit[step] = key;
            self.arrive[step] = value;
        }
        ok
    }
}
fn check(
    mut g: Graph,
    z: &System,
    bound: i64,
    m: &Map,
    q: &Terms,
) -> ([u64; 25], u64, u64, u64, Vec<(I, Vec<W>)>) {
    g.suffix(z);
    let (offsets, choices) = g.compress(z, bound);
    let n = g.edges.len();
    let mut c = Collector {
        g: &g,
        z,
        bound,
        offsets: &offsets,
        choices: &choices,
        hit: vec![u32::MAX; n],
        arrive: vec![INF; n],
        m,
        q,
        hits: [0; 25],
        ties: Vec::new(),
        t: [0; 24],
        y: [0; 24],
        root: 0,
        first: 0,
        visits: 0,
        closed: 0,
    };
    for r in 0..g.roots {
        c.root = r;
        [c.t[0], c.y[0]] = g.labels[r];
        for j in g.start[r]..g.start[r + 1] {
            let e = g.edges[j];
            if e.low > bound {
                break;
            }
            c.first = e.id;
            c.extend(j, 1, e.low);
        }
    }

    (c.hits, c.visits, c.closed, choices.len() as u64, c.ties)
}

fn canon(m: &Map, t: &[W], y: &[W]) -> Vec<W> {
    let n = t.len();
    let mut res = vec![BL; 2 * n];
    let d = &m.d;
    for refl in [false, true] {
        for i in 0..n {
            let v = if refl { d.rev[t[i] as usize] } else { t[i] };
            for &g in &m.best[v as usize] {
                let p = &d.maps[g];
                if p[v as usize] > res[0] {
                    continue;
                }
                let mut u = [BL; 48];
                let mut active = true;
                for j in 0..n {
                    let k = if refl { (i + n - j) % n } else { (i + j) % n };
                    let zz = if refl { y[(k + n - 1) % n] } else { y[k] };
                    u[2 * j] = p[(if refl { d.rev[t[k] as usize] } else { t[k] }) as usize];
                    u[2 * j + 1] = if zz == BL {
                        BL
                    } else {
                        p[(if refl {
                            d.rev[d.inv[zz as usize] as usize]
                        } else {
                            zz
                        }) as usize]
                    };
                    if u[0..2 * j + 2] > res[0..2 * j + 2] {
                        active = false;
                        break;
                    }
                }
                if active {
                    res.copy_from_slice(&u[..2 * n]);
                }
            }
        }
    }
    res
}

fn main() {
    let a = std::env::args().collect::<Vec<_>>();
    assert!(a.len() == 4);

    let jobs = a[2].parse::<usize>().unwrap();
    assert!((1..=12).contains(&jobs));
    let mut m = Map::new();
    for q in &mut m.slots {
        q.push(BL);
    }
    let m = &m;
    prepare(m);
    let q = &Terms::read(
        m,
        "supplement/certificate/initial/prices.txt",
        &format!("{}/initial.txt", a[1]),
    );
    let (graphs, menu) = Graph::graphs(m, q);
    let z = &System::new(m, q, menu);
    let queue = std::sync::Mutex::new(std::collections::VecDeque::from(graphs));
    let done = std::sync::Mutex::new(vec![]);
    std::thread::scope(|s| {
        for _ in 0..jobs {
            s.spawn(|| loop {
                let Some(g) = queue.lock().unwrap().pop_front() else {
                    break;
                };
                let x = check(g, z, 12 * q.den - 1, m, q);
                done.lock().unwrap().push(x);
            });
        }
    });
    let parts = done.into_inner().unwrap();
    assert_eq!(parts.len(), 68);
    let mut visits = 0;
    let mut closures = 0;
    let mut arcs = 0;
    let mut rows = [0u64; 25];
    let mut ties = vec![];
    for (v, t, c, m, rows_here) in parts {
        ties.extend(rows_here);
        visits += t;
        closures += c;
        arcs += m;
        for i in 0..25 {
            rows[i] += v[i];
        }
    }
    println!("arcs {arcs} visits {visits} pre-closing returns {closures}");
    println!(
        "strict width {TAU}, raw {rows:?} total {}",
        rows.iter().sum::<u64>()
    );
    ties.sort_unstable();
    ties.dedup();
    println!(
        "canonical {} negative {}",
        ties.len(),
        ties.iter().filter(|x| x.0 < 0).count()
    );

    use std::io::{BufWriter, Write};
    assert_eq!(ties.len(), 15_655_409);
    let mut f = BufWriter::new(File::create(&a[3]).unwrap());
    for (s, t) in ties {
        write!(f, "{}", s).unwrap();
        for k in t {
            write!(f, " {}", k).unwrap();
        }
        writeln!(f).unwrap();
    }
    f.flush().unwrap();
    println!("PASS");
}

static RECORDS: std::sync::OnceLock<[Key; 2]> = std::sync::OnceLock::new();
fn prepare(m: &Map) {
    let targets = [733, 783].map(|c| nx(m, [c, 473, 219, 582, 814, 897]));
    println!("distinguished canonical records {targets:?}");
    assert!(RECORDS.set(targets).is_ok());
}
fn shift(key: Key) -> I {
    if RECORDS.get().unwrap().contains(&key) {
        -34 * (D / 1000)
    } else {
        0
    }
}
