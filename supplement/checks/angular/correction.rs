//! Integer verification of the third supplementary angular transfer.
//! Read the initial tables, the strict roster and six D4 tables.
#[path = "../../lib/fees/marks.rs"]
mod marks;
#[path = "../../lib/fees/pairs.rs"]
mod pairs;
const TAU: i64 = 85 * D / 1000;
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
fn cyc(m: &Map, [u, v, w]: WK) -> WK {
    [
        roleq(m, [u, v, w]),
        roleq(m, [v, w, u]),
        roleq(m, [w, u, v]),
    ]
    .into_iter()
    .min()
    .unwrap()
}
fn invmap(m: &Map) -> Vec<usize> {
    m.d.maps
        .iter()
        .map(|x| {
            m.d.maps
                .iter()
                .position(|y| x.iter().enumerate().all(|(i, &j)| y[j as K] as usize == i))
                .unwrap()
        })
        .collect()
}
#[derive(Clone, Copy, Default)]
struct Corner {
    l: Key,
    r: Key,
    id: usize,
    bonus: I,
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
struct SlotMap {
    by: HashMap<Angle, Vec<(Key, Key, usize)>>,
    inv: Vec<usize>,
    fit: HashSet<[W; 4]>,
}
impl SlotMap {
    fn options(&self, m: &Map, q: &Terms, [u, v, w]: WK) -> Vec<Corner> {
        let tag = directangle(m, [u, v]);
        let mut slots = Vec::new();
        let Some(list) = self.by.get(&tag) else {
            return slots;
        };
        let &g = m.best[first(u)]
            .iter()
            .find(|&&j| [act(m, u, j), act(m, v, j)] == tag)
            .unwrap();
        let h = get(&q.jj, rooted(m, [u, v, w]));
        let rtag = [rev(m, v), rev(m, u), rev(m, w)];
        for &(l, r, id) in list {
            let l = act(m, l, self.inv[g]);
            let r = act(m, r, self.inv[g]);
            let mut extra = get(&q.owe, rbill(m, [l, u, v, r])) + h;
            if h > 0 {
                extra -= get(&q.alpha, armkey(m, [u, v, w, l]))
                    + get(
                        &q.alpha,
                        armkey(m, [rtag[0], rtag[1], rtag[2], flip(&m.d, r)]),
                    );
            }
            assert!(extra >= 0);
            slots.push(Corner {
                l,
                r,
                id,
                bonus: extra,
            });
        }
        slots
    }
    fn possible(&self, m: &Map, a: Key, b: Key) -> bool {
        if a[3] != BL && b[2] != BL {
            return self.fit.contains(&m.frames([a[3], a[4], a[5], b[2]]).0);
        }
        if a[3] != BL {
            return m.tri.contains(&tri([a[3], a[4], a[5]]));
        }
        if b[2] != BL {
            return m.tri.contains(&tri([a[4], a[5], b[2]]));
        }
        true
    }
    fn reserve(&self, m: &Map, q: &Terms, [u, v, w, l, c]: Joint) -> Option<I> {
        let getp = |[e, l, r]: WK| {
            q.p.get(&name(m, [e, l, r]))
                .copied()
                .unwrap_or(-get(&q.limit, nx(m, e)))
        };
        let mut slack = -getp([ex(u), l, v]) - getp([u, ex(w), c]);
        for [u, v, w, l, c] in [[u, v, w, l, c], [ex(u), c, ex(l), ex(w), v]] {
            let h = [u, v, w];
            let k = roleq(m, h);
            if u[0] == BL {
                slack += get(&q.zz, k);
                continue;
            }
            for (a, b) in [(u, v), (v, w), (w, u)] {
                if !self.possible(m, a, b) {
                    return None;
                }
            }
            slack += get(&q.ff, k);
            if !q.alpha.is_empty() {
                slack += get(&q.alpha, armkey(m, [u, v, w, l]))
                    + get(
                        &q.alpha,
                        armkey(m, [rev(m, u), rev(m, w), rev(m, v), flip(&m.d, c)]),
                    );
            }
        }
        assert!(slack >= 0, "spare {slack} {:?}", [u, v, w, l, c]);
        Some(slack)
    }
}

const GUARD: I = 8376620000;
const TOLL: I = 38 * D / 1000;
const TLOSS: I = 45737200000;
const QLOSS: I = 87041200000;
const OLOSS: I = 201039000000;
const PAIRLOSS: I = 2782000000;
const BONUS: I = 449000000;
#[derive(Default)]
struct Offers {
    e: HashMap<Key, I>,
    g: HashMap<Key, I>,
    h: HashMap<(Bill, u32), I>,
    q: HashMap<Angle, I>,
    y: HashMap<Angle, I>,
    v: HashMap<WK, I>,
    d: HashMap<Key, I>,
    b: HashMap<Angle, I>,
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
                    "D" => {
                        let k = nx(m, next(&mut a));
                        assert!(b >= 0 && k[0] == BL && k[2] == BL);
                        assert!(f.d.insert(k, b).is_none());
                    }
                    "B" => {
                        let k = angle(m, std::array::from_fn(|_| next(&mut a)));
                        assert!(b >= 0 && k[0][0] == BL);
                        assert!(f.b.insert(k, b).is_none());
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
    fn outside(&self, m: &Map) {
        let cost = |e: Key| {
            TAU + get(&self.e, nx(m, e)) - get(&self.g, sg(m, e)) - 2 * get(&self.d, nx(m, e))
        };
        let key = |t: [W; 3]| {
            m.best[t[0] as K]
                .iter()
                .map(|&g| assoc(t, &m.d.maps[g]))
                .min()
                .unwrap()
        };
        let mut mark = TAU - TOLL;
        let mut grouped = HashMap::new();
        let mut minimum = TAU;
        for &e in self.e.keys().chain(self.g.keys()).chain(self.d.keys()) {
            for k in [e, flip(&m.d, e)] {
                let v = cost(k);
                if k[2] == BL {
                    mark = mark.min(v - TOLL);
                    continue;
                }
                let id = key([k[1], k[2], k[3]]);
                let entry = grouped.entry(id).or_insert(TAU);
                *entry = (*entry).min(v);
            }
        }
        let mut unlisted = 2 * TAU;
        for (&[t, c, y], &v) in &grouped {
            let k = key([
                m.d.rev[c as K],
                m.d.rev[t as K],
                m.d.rev[m.d.inv[y as K] as K],
            ]);
            unlisted = unlisted.min(v + grouped.get(&k).copied().unwrap_or(TAU));
        }
        for (&[u, v], &y) in &self.y {
            minimum = minimum.min(cost(ex(u)) + cost(flip(&m.d, v)) - 2 * y);
        }
        let mut mark_b = 0;
        for (&[u, v], &x) in &self.b {
            mark_b = mark_b.min(cost(ex(u)) + cost(flip(&m.d, v)) - 2 * (x + TOLL));
        }
        let mut wing = 0;
        for (&[u, _, _], &x) in &self.v {
            wing = wing.min(x + get(&self.d, nx(m, u)));
        }
        println!("explicit mark bound twice {mark_b} wing {wing}");
        println!("outside minimum mark {mark} listed twice {minimum} missing twice {unlisted}");
        let guard = (-mark)
            .max(half(-minimum))
            .max(half(-unlisted))
            .max(half(-mark_b));
        println!("guard {guard} outside loss {}", 24 * guard);
        assert!(guard <= GUARD && 24 * GUARD <= OLOSS);
        assert!(wing >= 0);
    }
    fn inventory(
        &self,
        m: &Map,
        folder: &str,
        roster: &str,
    ) -> (SlotMap, Vec<(u32, I)>, HashSet<Angle>, HashSet<WK>) {
        let mut active = Active::new();
        let mut tags = HashSet::new();
        for line in input(folder, "active") {
            let row = line.unwrap();
            let mut a = row.split_ascii_whitespace();
            let tag = a.next().unwrap().parse::<u32>().unwrap();
            let s = a.next().unwrap().parse::<I>().unwrap();
            let ids = a.map(|j| j.parse::<W>().unwrap()).collect::<Vec<_>>();
            tags.insert(tag);
            assert!(active.insert(ids, (s, tag)).is_none());
        }
        let mut requests = HashMap::<(Bill, u32), usize>::new();
        let mut marked = HashSet::new();
        let mut qq = HashSet::new();
        let mut minima = [[INF; 2]; 25];
        let mut low = [INF; 2];
        let mut nrows = [0usize; 2];
        for line in BufReader::new(File::open(roster).unwrap()).lines() {
            let row = line.unwrap();
            let mut a = row.split_ascii_whitespace();
            let s = a.next().unwrap().parse::<I>().unwrap();
            let ids = a.map(|j| j.parse::<W>().unwrap()).collect::<Vec<_>>();
            let chosen = active.remove(&ids);
            if let Some((h, _)) = chosen {
                assert_eq!(s, h);
            }
            let class = chosen.is_some() as usize;
            let t = ids.iter().copied().step_by(2).collect::<Vec<_>>();
            let y = ids.iter().copied().skip(1).step_by(2).collect::<Vec<_>>();
            let n = t.len();
            assert_eq!(n, y.len());
            let slots = wings(&m.d, &t, &y);
            let mut value = s;
            for (i, &[e, l, v]) in slots.iter().enumerate() {
                let u = ex(e);
                let r = slots[(i + 1) % n][2];
                let a = angle(m, [u, v]);
                value += get(&self.e, nx(m, e));
                value += if let Some((_, tag)) = chosen {
                    if e[2] == BL {
                        marked.insert(a);
                        if e[0] == BL {
                            qq.insert(name(m, [e, l, v]));
                        }
                        get(&self.q, a)
                            - get(&self.v, stem(m, [u, v, l]))
                            - get(&self.v, other(m, v, u, r))
                    } else {
                        let k = (rbill(m, [l, u, v, r]), tag);
                        let h = requests.len();
                        requests.entry(k).or_insert(h);
                        get(&self.h, k)
                    }
                } else if e[2] == BL {
                    -TOLL - get(&self.d, nx(m, e)) - get(&self.d, nx(m, v)) - get(&self.b, a)
                } else {
                    -get(&self.y, a)
                };
            }
            if class == 1 {
                assert!(y.iter().filter(|&&w| w == BL).count() <= 4);
                if y.iter().filter(|&&w| w == BL).count() == 4 {
                    assert!(value >= -OLOSS + 4 * BONUS);
                }
            }
            let total = value;
            assert!(total >= -OLOSS);
            low[class] = low[class].min(total);
            nrows[class] += 1;
            minima[n][class] = minima[n][class].min(value);
        }
        assert!(active.is_empty());
        assert_eq!(nrows, [3016987, 176942]);
        assert!(self.h.keys().all(|k| requests.contains_key(k)));
        println!("minimum {low:?}");
        println!("cold and active {nrows:?} tags {} triangle requests {} marked steps {} doubly marked {}",tags.len(),requests.len(),marked.len(),qq.len());
        for (n, w) in minima.iter().enumerate() {
            if *w != [INF; 2] {
                println!("d={n} cold and active minima {w:?}");
            }
        }
        let mut cuts = SlotMap {
            by: HashMap::new(),
            inv: invmap(m),
            fit: four::prepare().terms().iter().copied().collect(),
        };
        let mut vals = vec![(0, 0); requests.len()];
        for ((k, tag), i) in requests {
            vals[i] = (tag, get(&self.h, (k, tag)));
            let [l, u, v, r] = k;
            for [l, u, v, r] in [k, [flip(&m.d, r), rev(m, v), rev(m, u), flip(&m.d, l)]] {
                let s = directangle(m, [u, v]);
                let bucket = cuts.by.entry(s).or_default();
                for &g in &m.best[first(u)] {
                    if [act(m, u, g), act(m, v, g)] == s {
                        bucket.push((act(m, l, g), act(m, r, g), i));
                    }
                }
            }
        }
        for b in cuts.by.values_mut() {
            b.sort_unstable();
            b.dedup();
        }
        (cuts, vals, marked, qq)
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
fn triangles(m: &Map, q: &Terms, path: &Path, a: &SlotMap, vals: &[(u32, I)], f: &Offers) {
    let d = &m.d;
    let mut out_w = vec![Vec::<(W, W)>::new(); N];
    for (e, row) in out_w.iter_mut().enumerate() {
        row.push((BL, BL));
        for c in 0..N {
            for &g in m.options(e as W, c as W) {
                row.push((c as W, g));
            }
        }
    }
    let step = |u, v| base_step(m, q, path, u, v);
    let rho = |u, v, w| {
        let mut x = 0;
        for k in [[u, v, w], [v, w, u], [w, u, v]] {
            x -= step(k[0], k[1]) + get(&q.ff, roleq(m, k)) + get(&q.jj, rooted(m, k));
        }
        assert!(x >= 0);
        x
    };
    // Keep both orientations and every stabilizer image.
    let mut by = HashMap::<Key, Vec<Key>>::new();
    for (&[u, v], _) in &a.by {
        for &i in &m.best[first(u)] {
            if act(m, u, i) == u {
                by.entry(u).or_default().push(act(m, v, i));
            }
        }
    }
    for t in by.values_mut() {
        t.sort_unstable();
        t.dedup();
    }
    let mut triangles = HashSet::new();
    for &[u, v] in a.by.keys() {
        let z = sg(m, v);
        let Some(list) = by.get(&z) else {
            continue;
        };
        let &g = m.best[first(v)]
            .iter()
            .find(|&&g| act(m, v, g) == z)
            .unwrap();
        let x = act(m, u, g);
        for &w in list {
            if a.possible(m, w, x) {
                triangles.insert(cyc(m, [x, z, w]));
            }
        }
    }
    let mut triangles = triangles.into_iter().collect::<Vec<_>>();
    triangles.sort_unstable();
    println!("triangle forms {}", triangles.len());
    let mut partners = HashMap::<Angle, Vec<Key>>::new();
    for &[e, l, r] in q.p.keys() {
        for [e, l, r] in [[e, l, r], [e, r, l].map(|x| flip(d, x))] {
            let a = directangle(m, [e, l]);
            for &g in &m.best[first(e)] {
                if [e, l].map(|x| act(m, x, g)) == a {
                    partners.entry(a).or_default().push(act(m, r, g));
                }
            }
        }
    }
    for p in partners.values_mut() {
        p.sort_unstable();
        p.dedup();
    }
    let mut ghoststats = [0usize; 4];
    let mut ghost = |u: Key, v: Key, w: Key, l: Key| {
        ghoststats[0] += 1;
        let paid =
            q.p.get(&name(m, [ex(u), l, v]))
                .copied()
                .unwrap_or(-get(&q.limit, nx(m, ex(u))));
        let mut low = get(&q.limit, nx(m, u)) - paid
            + get(&q.ff, roleq(m, [u, v, w]))
            + get(&q.alpha, armkey(m, [u, v, w, l]));
        assert!(low >= 0);
        if low == 0 {
            return 0;
        }
        let h = directangle(m, [u, ex(w)]);
        if let Some(possible) = partners.get(&h) {
            let g = *m.best[first(u)]
                .iter()
                .find(|&&g| [act(m, u, g), act(m, ex(w), g)] == h)
                .unwrap();
            for &c in possible {
                ghoststats[1] += 1;
                if let Some(s) = a.reserve(m, q, [u, v, w, l, act(m, c, a.inv[g])]) {
                    low = low.min(s);
                    if low == 0 {
                        break;
                    }
                }
            }
        }
        if low > 0 {
            ghoststats[2] += 1;
        }
        if u[2] == BL {
            low
        } else {
            low / 2
        }
    };

    let mut peak = [0i64; 3];
    let mut tests = [0usize; 3];
    for (&(k, _), &h) in &f.h {
        if h <= 0 {
            continue;
        }
        let [l, u, v, r] = k;
        for &(x, y) in &out_w[v[5] as K] {
            let w = [v[4], v[5], x, y, u[0], u[1]];
            if !a.possible(m, v, w) || !a.possible(m, w, u) {
                continue;
            }
            tests[0] += 1;
            let mut demand = h - rho(u, v, w) - get(&q.owe, k) - get(&q.jj, rooted(m, [u, v, w]))
                + get(&q.alpha, armkey(m, [u, v, w, l]))
                + get(
                    &q.alpha,
                    armkey(m, [rev(m, v), rev(m, u), rev(m, w), flip(d, r)]),
                )
                - get(&f.y, angle(m, [v, w]))
                - get(&f.y, angle(m, [w, u]));
            if demand <= 0 {
                continue;
            }
            demand -= ghost(u, v, w, l) + ghost(rev(m, v), rev(m, u), rev(m, w), flip(d, r));
            peak[0] = peak[0].max(demand);
        }
    }
    println!("single positive offers tests {} max {}", tests[0], peak[0]);
    // Each entry associates a pair of active corners with its available credit.
    // Keep the same selected corner across the two contacts of the triangle.
    let mut credit = HashMap::<JointId, Option<I>>::new();
    for [u, v, w] in triangles {
        let roles = [[u, v, w], [v, w, u], [w, u, v]];
        let rh = rho(u, v, w);
        let r = roles.map(|g| a.options(m, q, g));
        let mut charges: [Vec<Option<I>>; 3] = [vec![], vec![], vec![]];
        let need = |c: Corner| vals[c.id].1 - c.bonus;
        for i in 0..3 {
            let j = (i + 2) % 3;
            let [u, v, w] = roles[i];
            if r[i].is_empty() || r[j].is_empty() {
                continue;
            }
            let p0 = r[i]
                .iter()
                .map(|p| ghost(rev(m, v), rev(m, u), rev(m, w), flip(d, p.r)))
                .collect::<Vec<_>>();
            let s0 = r[j].iter().map(|s| ghost(w, u, v, s.l)).collect::<Vec<_>>();
            let cold = get(&f.y, angle(m, [v, w]));
            for (ii, &p) in r[i].iter().enumerate() {
                for (jj, &s) in r[j].iter().enumerate() {
                    let raw = [u, v, w, p.l, s.r];
                    let k = richer(m, raw, vals[p.id].0, vals[s.id].0);
                    let given = *credit.entry(k).or_insert_with(|| {
                        let b = a.reserve(m, q, raw)?;
                        if u[2] != BL {
                            return Some(b / 2 + get(&f.p, k));
                        }
                        let t = get(&f.r, roleq(m, [ex(u), s.r, ex(p.l)]));
                        let one = get(&f.v, stem(m, [ex(u), s.r, ex(w)]));
                        let two = get(&f.v, other(m, ex(u), ex(p.l), v));
                        Some(b + t + one + two)
                    });
                    charges[i].push(given);
                    if let Some(c) = given {
                        let gap = need(p) + need(s) - rh - c - p0[ii] - s0[jj] - cold;
                        tests[1] += 1;
                        peak[1] = peak[1].max(gap);
                    }
                }
            }
        }
        for (i, &p) in r[0].iter().enumerate() {
            for (j, &s) in r[1].iter().enumerate() {
                let Some(b) = charges[1][j * r[0].len() + i] else {
                    continue;
                };
                for (k, &x) in r[2].iter().enumerate() {
                    let Some(a0) = charges[0][i * r[2].len() + k] else {
                        continue;
                    };
                    let Some(c) = charges[2][k * r[1].len() + j] else {
                        continue;
                    };
                    let gap = need(p) + need(s) + need(x) - rh - a0 - b - c;
                    tests[2] += 1;
                    peak[2] = peak[2].max(gap);
                }
            }
        }
    }
    println!("triangles tests {tests:?} max {peak:?}");
    assert!(peak.into_iter().all(|v| v <= TLOSS));
}

fn quadrangles(
    m: &Map,
    q: &Terms,
    path: &Path,
    a: &SlotMap,
    f: &Offers,
    marked: &HashSet<Angle>,
    qq: &HashSet<WK>,
) {
    // Allocate the slack of a doubly marked active contact once, across both faces.
    let mut by = HashMap::<Key, Vec<(Key, Key)>>::new();
    for &[e, l, r] in qq {
        for [e, l, r] in [[e, l, r], [e, r, l].map(|x| flip(&m.d, x))] {
            let h = sg(m, e);
            for &g in &m.best[first(e)] {
                if act(m, e, g) == h {
                    by.entry(h).or_default().push((act(m, l, g), act(m, r, g)));
                }
            }
        }
    }
    for v in by.values_mut() {
        v.sort_unstable();
        v.dedup();
    }
    let mut tests = 0usize;
    let mut worst = 0;
    for &[e, l, v] in qq {
        let u = ex(e);
        let h = sg(m, u);
        let Some(menu) = by.get(&h) else {
            continue;
        };
        let g = *m.best[first(u)]
            .iter()
            .find(|&&i| act(m, u, i) == h)
            .unwrap();
        let back = a.inv[g];
        for &(b, c) in menu {
            let c = act(m, c, back);
            let w = ex(act(m, b, back));
            let edge = [u, v, w, l, c];
            let x = roleq(m, [u, v, w]);
            let y = roleq(m, [ex(u), c, ex(l)]);
            let slack = a.reserve(m, q, edge).unwrap()
                + get(&f.r, x)
                + get(&f.r, y)
                + get(&f.v, stem(m, [u, v, l]))
                + get(&f.v, other(m, u, w, c))
                + get(&f.v, stem(m, [ex(u), c, ex(w)]))
                + get(&f.v, other(m, ex(u), ex(l), v));
            tests += 1;
            worst = worst.max(-slack);
        }
    }
    println!("doubly marked {tests} largest deficit {worst}");
    assert!(worst <= PAIRLOSS);
    let role = |[u, v, w]: WK| get(&f.r, roleq(m, [u, v, w]));
    let step = |u, v| base_step(m, q, path, u, v);
    let usable = |s: Key, p: Key| {
        m.d.has[s[4] as usize * N + p[4] as usize]
            && (s[3] == BL || m.tri.contains(&tri([s[3], s[4], p[1]])))
            && (p[2] == BL || m.tri.contains(&tri([s[4], p[1], p[2]])))
    };
    let mut next = HashMap::<Key, Vec<(Key, I)>>::new();
    for &a in q.amount.keys() {
        if a[0][0] != BL {
            continue;
        }
        let p = step(a[0], a[1]);
        for [u, v] in [a, refl(m, a)] {
            let s = sg(m, u);
            for &g in &m.best[first(u)] {
                if act(m, u, g) == s {
                    next.entry(s).or_default().push((act(m, v, g), p));
                }
            }
        }
    }
    for v in next.values_mut() {
        v.sort_unstable();
        v.dedup();
    }
    // If both missing steps are unlisted, the two endpoint half-charges apply.
    // Otherwise orient one listed hidden step first and enumerate all choices.
    let mut profile = [0usize; 3];
    let mut bonus = |u: Key, v: Key, w: Key| -> I {
        let exp = step(w, u) + step(u, v) + get(&q.zz, roleq(m, [u, v, w]));
        let blind = half(path.second[path.locate(m, rev(m, v)) as usize])
            + half(path.second[path.locate(m, w) as usize]);
        let mut peak = exp - blind;
        if peak < 0 {
            profile[0] += 1;
            for [u, v, w] in [[u, v, w], [rev(m, u), rev(m, w), rev(m, v)]] {
                let h = sg(m, v);
                let Some(a) = next.get(&h) else {
                    continue;
                };
                let g = *m.best[first(v)]
                    .iter()
                    .find(|&&i| act(m, v, i) == h)
                    .unwrap();
                let u = act(m, u, g);
                let w = act(m, w, g);
                for &(b, c) in a {
                    profile[1] += 1;
                    if !usable(h, b) || !usable(b, w) {
                        continue;
                    }
                    profile[2] += 1;
                    let val = exp
                        + c
                        + step(b, w)
                        + get(&q.zz, roleq(m, [h, b, u]))
                        + get(&q.zz, roleq(m, [b, w, h]))
                        + get(&q.zz, roleq(m, [w, u, b]));
                    assert!(val <= 0, "value {val} {:?}", [w, u, h, b]);
                    peak = peak.max(val);
                    if peak == 0 {
                        break;
                    }
                }
                if peak == 0 {
                    break;
                }
            }
        }

        peak.min(0)
    };
    let mut from = HashMap::<Key, Vec<(Key, I, I)>>::new();
    for &kv in marked {
        let paid = get(&f.q, kv);
        let old = step(kv[0], kv[1]);
        for [u, v] in [kv, refl(m, kv)] {
            let h = sg(m, u);
            for &g in &m.best[first(u)] {
                if act(m, u, g) == h {
                    from.entry(h).or_default().push((act(m, v, g), paid, old));
                }
            }
        }
    }
    for v in from.values_mut() {
        v.sort_unstable();
        v.dedup();
    }
    let options = |e: Key| {
        let h = sg(m, e);
        let Some(list) = from.get(&h) else {
            return vec![];
        };
        let g = *m.best[first(e)]
            .iter()
            .find(|&&i| act(m, e, i) == h)
            .unwrap();
        list.iter()
            .map(|&(t, x, y)| (act(m, t, a.inv[g]), x, y))
            .collect::<Vec<_>>()
    };
    let mut count = [0usize; 3];
    let mut peak = [0; 3];
    let mut trials = 0;
    for &[u, v] in marked {
        let now = get(&f.q, [u, v]);
        let old = step(u, v);
        let prev = options(rev(m, u));
        let next = options(v);
        for &(s, d, _) in &next {
            count[0] += 1;
            let h = now + d + role([v, s, u]) - 2 * TOLL + bonus(v, s, u);
            peak[0] = peak[0].max(h);
        }
        for &(ra, x, b) in &prev {
            count[0] += 1;
            let h = now + x + role([u, v, rev(m, ra)]) - 2 * TOLL + bonus(u, v, rev(m, ra));
            peak[0] = peak[0].max(h);
            let p = rev(m, ra);
            for &(s, y, c) in &next {
                trials += 1;
                if !m.d.has[s[4] as K * N + p[4] as K] {
                    continue;
                }
                if s[3] != BL && !m.tri.contains(&tri([s[3], s[4], p[1]])) {
                    continue;
                }
                if p[2] != BL && !m.tri.contains(&tri([s[4], p[1], p[2]])) {
                    continue;
                }
                let base = b
                    + old
                    + c
                    + step(s, p)
                    + [[p, u, s], [u, v, p], [v, s, u], [s, p, v]]
                        .map(|k| get(&q.zz, roleq(m, k)))
                        .iter()
                        .sum::<I>();
                assert!(base <= 0);
                let running = base + x + now + y + role([u, v, p]) + role([v, s, u]);
                count[1] += 1;
                peak[1] = peak[1].max(running - TOLL - get(&f.b, angle(m, [s, p])));
                let k = angle(m, [s, p]);
                if marked.contains(&k) {
                    let value = running + get(&f.q, k) + role([s, p, v]) + role([p, u, s]);
                    count[2] += 1;
                    peak[2] = peak[2].max(value);
                }
            }
        }
    }
    println!("quadrangles {trials} trials counts {count:?} max {peak:?}");
    assert!(peak.into_iter().all(|v| v <= QLOSS));
}
fn result() {
    let intercept = 24 * D + 4 * TLOSS;
    let slope = OLOSS + 2 * TLOSS;
    let gain = 2 * TLOSS - QLOSS - 2 * PAIRLOSS + 4 * BONUS;
    let rem = |k: I, b: I| {
        3 * D * (k - 4) - b - k * (TOLL + TAU + PAIRLOSS / 2 - BONUS) + (k - 2) * TLOSS
    };
    assert!(PAIRLOSS % 2 == 0 && 6 * BONUS <= PAIRLOSS);
    let five = rem(5, 389897680506708);
    let six = rem(6, 9 * D * 6 / 16);
    let plus = rem(7, 9 * D * 7 / 16) - six;
    println!(
        "ledger {slope} n >= {intercept} + {gain} f4 + {five} f5 + {six} f6, increment {plus}"
    );
    assert!(five > 0 && six > 0 && plus > 0 && gain > 0);
    for adjusted in [
        intercept,
        intercept + 71 * gain,
        intercept + 71 * gain + five,
        intercept + 71 * gain + six,
    ] {
        let least = 6 * ((adjusted + 6 * slope - 1) / (6 * slope));
        let residual = least * slope - adjusted;
        println!(
            "minimum {least} residual {residual}, additional quadrangles up to {}",
            residual / gain
        );
    }
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    assert_eq!(args.len(), 5);
    let m = &Map::new();
    let f = Offers::read(m, &args[4]);
    f.outside(m);
    let (cuts, vals, marked, qq) = f.inventory(m, &args[4], &args[3]);
    let q = &Terms::read(m, &args[1], &args[2]);
    assert_eq!(q.den, D);
    assert!(!q.price.is_empty() && !q.reserve.is_empty());
    let path = &Path::build(m, q);
    assert!(!path.debit.is_empty());
    quadrangles(m, q, path, &cuts, &f, &marked, &qq);
    triangles(m, q, path, &cuts, &vals, &f);
    result();
    println!("PASS");
}
