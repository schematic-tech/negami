//! Reconstruct the initial ledger from the two price tables. All monetary
//! arithmetic below uses i128. In particular, a half-integral w is stored
//! only after multiplication by 12.
use crate::model::*;
use std::{
    collections::HashMap,
    hash::Hash,
    sync::atomic::{AtomicUsize, Ordering},
};

type K2 = [E; 2];
type K3 = [E; 3];
type K4 = [E; 4];
type K5 = [E; 5];
type Map<K> = HashMap<K, i128>;
fn ins<K: Hash + Eq>(q: &mut Map<K>, k: K, v: i128) {
    if let Some(old) = q.insert(k, v) {
        assert_eq!(v, old);
    }
}
#[inline]
fn get<K: Hash + Eq>(q: &Map<K>, k: K) -> i128 {
    q.get(&k).copied().unwrap_or(0)
}
fn unpack<const H: usize>(nums: &[i128]) -> [E; H] {
    assert_eq!(nums.len(), H * 6);
    std::array::from_fn(|i| std::array::from_fn(|j| word(nums[i * 6 + j])))
}
fn opp([u, v, w, l, b]: K5) -> K5 {
    [x(u), b, x(l), x(w), v]
}
impl Chart {
    // Normalize a tuple by its leading centre pair. We store each mirror
    // separately, so only direct maps participate in this reduction.
    #[inline]
    fn canonical<const H: usize>(&self, p: [E; H]) -> [E; H] {
        let [g, h] = self.align[p[0][1] as usize];
        let mut a = p;
        let mut b = p;
        for i in 0..H {
            for j in 0..6 {
                a[i][j] = self.act[g][p[i][j] as usize];
                b[i][j] = self.act[h][p[i][j] as usize];
            }
        }
        a.min(b)
    }
    fn one(&self, e: E) -> E {
        self.canonical([e])[0]
    }
    fn mirror_joint(&self, [u, v, w, l, b]: K5) -> K5 {
        [self.r(u), self.r(w), self.r(v), self.i(b), self.i(l)]
    }
    fn role(&self, [u, v, w]: K3) -> K3 {
        [self.r(u), self.r(w), self.r(v)]
    }
    fn scalar(&self, h: &mut Map<E>, p: E, v: i128) {
        for e in [p, self.i(p)] {
            ins(h, self.one(e), v);
            ins(h, self.one(x(e)), -v);
        }
    }
}
#[derive(Default)]
struct Table {
    // First table. The two step prices A and B share the map s. The two
    // join prices F and Z share f. In each case the marked bit is in the key.
    q: Map<E>,
    lambda: Map<E>,
    p: Map<K3>,
    s: Map<K2>,
    adj: HashMap<E, Vec<(E, i128)>>,
    f: Map<K3>,
    j: Map<K3>,
    arm: Map<K4>,
    arm_left: HashMap<K3, Vec<(E, i128)>>,
    // D4 table. Here d is d_0, b is h_0, and y is the cold Y-prime.
    e: Map<E>,
    h: Map<(i32, K4)>,
    y: Map<K2>,
    n: Map<K2>,
    v: Map<K3>,
    z: Map<K3>,
    pi: Map<(i32, i32, K5)>,
    d: Map<E>,
    b: Map<K2>,
}
impl Table {
    fn read(c: &Chart) -> Self {
        let mut t = Self::default();
        let q = include_str!("../../certificate/initial/prices.txt");
        let mut rows = q.lines();
        assert_eq!(nums(rows.next().unwrap())[0] * 27720, D);
        for l in rows {
            let a = nums(l);
            assert_eq!(a.len(), 7);
            let [e] = unpack(&a[..6]);
            c.scalar(&mut t.q, e, a[6] * 27720);
        }
        let mut qe = HashMap::new();
        for l in input("initial.txt").lines() {
            let a = nums(&l[1..]);
            let amount = a[0];
            let v = &a[1..];
            match l.as_bytes()[0] {
                b'E' => {
                    let [e] = unpack(v);
                    c.scalar(&mut qe, e, amount);
                }
                b'P' => {
                    let [e, l, r] = unpack(v);
                    for [u, x1, y] in [[e, l, r], [c.i(e), c.i(r), c.i(l)]] {
                        ins(&mut t.p, c.canonical([u, x1, y]), amount);
                        let k = t.lambda.entry(c.one(x(u))).or_default();
                        *k = (*k).max(amount);
                    }
                }
                b'A' | b'Q' => {
                    let [u, v] = unpack(v);
                    for [s, r] in [[u, v], [c.r(v), c.r(u)]] {
                        ins(&mut t.s, c.canonical([s, r]), amount);
                        // Store all alignments, including both maps when they agree on s.
                        for i in c.align[s[1] as usize] {
                            t.adj
                                .entry(c.e(i, s))
                                .or_default()
                                .push((c.e(i, r), amount));
                        }
                    }
                }
                b'F' | b'Z' => {
                    let k = unpack(v);
                    ins(&mut t.f, c.canonical(k), amount);
                    ins(&mut t.f, c.canonical(c.role(k)), amount);
                }
                b'J' => {
                    let [u, v, w] = unpack(v);
                    ins(&mut t.j, c.canonical([u, v, w]), amount);
                    ins(&mut t.j, c.canonical([c.r(v), c.r(u), c.r(w)]), amount);
                }
                b'L' => {
                    let [u, v, w, l] = unpack(v);
                    ins(&mut t.arm, c.canonical([u, v, w, l]), amount);
                    for i in c.align[u[1] as usize] {
                        t.arm_left
                            .entry([u, v, l].map(|e| c.e(i, e)))
                            .or_default()
                            .push((c.e(i, w), amount));
                    }
                }
                _ => panic!(),
            }
        }
        // One positive arm alone can never exceed the corner ceiling.
        for (&[u, v, w, _], &price) in &t.arm {
            assert!(price > 0 && price <= get(&t.j, c.canonical([u, v, w])));
        }
        for (k, v) in qe {
            *t.q.entry(k).or_default() += v;
        }
        for z in t.adj.values_mut() {
            z.sort_unstable();
            z.dedup();
        }
        println!(
            "Listed directed steps {}, initial states {}, arms {}",
            t.s.len(),
            t.adj.len(),
            t.arm.len()
        );
        for file in ["owners", "angles", "marks", "roles", "skew", "extra"] {
            for line in input(file).lines() {
                let a = nums(&line[1..]);
                let amount = a[0];
                let v = &a[1..];
                let tag = |j: usize| i32::try_from(v[j]).unwrap();
                match line.as_bytes()[0] {
                    b'G' => {} // G is used only in the separate roster omission bound.
                    b'E' => {
                        let [e] = unpack(v);
                        c.scalar(&mut t.e, e, amount);
                    }
                    b'D' => {
                        let [e] = unpack(v);
                        assert!(e[0] == BL && e[2] == BL);
                        for q in [e, c.i(e)] {
                            ins(&mut t.d, c.one(q), amount);
                        }
                    }
                    z @ (b'B' | b'Q' | b'Y') => {
                        let [u, v] = unpack(v);
                        let h = match z {
                            b'Q' => &mut t.n,
                            b'Y' => &mut t.y,
                            _ => &mut t.b,
                        };
                        for p in [[u, v], [c.r(v), c.r(u)]] {
                            ins(h, c.canonical(p), amount);
                        }
                    }
                    b'V' => {
                        let k: K3 = unpack(v);
                        assert!(k[0][2] == BL);
                        ins(&mut t.v, c.canonical(k), amount);
                    }
                    b'H' => {
                        let [l, u, v, r] = unpack(&v[1..]);
                        for p in [[l, u, v, r], [c.i(r), c.r(v), c.r(u), c.i(l)]] {
                            ins(&mut t.h, (tag(0), c.canonical(p)), amount);
                        }
                    }
                    b'R' => {
                        let p = unpack(v);
                        for q in [p, c.role(p)] {
                            ins(&mut t.z, c.canonical(q), amount);
                        }
                    }
                    b'P' => {
                        let p = unpack(&v[2..]);
                        let j = tag(0);
                        let k = tag(1);
                        for (q, x, y, a) in [(p, j, k, amount), (opp(p), k, j, -amount)] {
                            ins(&mut t.pi, (x, y, c.canonical(q)), a);
                            ins(&mut t.pi, (y, x, c.canonical(c.mirror_joint(q))), a);
                        }
                    }
                    _ => panic!(),
                }
            }
        }
        println!("Oriented skew keys {}", t.pi.len());
        t
    }
    // Read the complete aligned successor list in the frame of u.
    fn outgoing(&self, c: &Chart, u: E) -> Vec<(E, i128)> {
        let h = c.align[u[1] as usize][0];
        let Some(q) = self.adj.get(&c.e(h, u)) else {
            return vec![];
        };
        q.iter().map(|&(v, a)| (c.e(c.inv[h], v), a)).collect()
    }
    // The deduction at (l,u,v,r) is the largest positive excess over J_0.
    // The bound above permits enumeration via the first positive arm only.
    fn delta(&self, c: &Chart, [l, u, v, r]: K4) -> i128 {
        let g = c.align[u[1] as usize][1];
        let Some(rows) = self.arm_left.get(&[u, v, l].map(|e| c.e(g, e))) else {
            return 0;
        };
        let mut z = 0;
        for &(w, p) in rows {
            let w = c.e(c.inv[g], w);
            let q = get(&self.arm, c.canonical([c.r(v), c.r(u), c.r(w), c.i(r)]));
            let ceiling = get(&self.j, c.canonical([u, v, w]));
            assert!(p <= ceiling && q <= ceiling);
            z = z.max(p + q - ceiling);
        }
        z
    }
    // Greatest marked cost from u at lengths 0, 1 and 2, including Z.
    fn path2(&self, c: &Chart, u: E, memo: &mut Map<E>) -> i128 {
        let k = c.one(u);
        if let Some(&p) = memo.get(&k) {
            return p;
        }
        let mut z = 0;
        for (v, a) in self.outgoing(c, u) {
            z = z.max(a);
            for (w, b) in self.outgoing(c, v) {
                z = z.max(a + b + get(&self.f, c.canonical([v, w, u])));
            }
        }
        memo.insert(k, z);
        z
    }
    // Only native windows that passed the physical test reach this routine.
    // For a missing step u to v, form successors of v and predecessors of u.
    // The latter come from reversing the successors of R u. The return path
    // has two steps for a triangle, three for a quadrangle.
    fn step(
        &self,
        c: &Chart,
        [u, v]: K2,
        memo: &mut Map<E>,
        gaps: &mut Map<K2>,
        missing: &mut [usize; 2],
    ) -> i128 {
        let k = c.canonical([u, v]);
        if let Some(&a) = self.s.get(&k) {
            return a;
        }
        let mark = u[0] == BL;
        missing[usize::from(mark)] += 1;
        if let Some(&p) = gaps.get(&k) {
            return p;
        }
        let o = self.outgoing(c, v);
        let a = self
            .outgoing(c, c.r(u))
            .into_iter()
            .map(|(z, q)| (c.r(z), q))
            .collect::<HashMap<_, _>>();
        let one = o.iter().map(|t| t.1).max().unwrap_or(0).max(0);
        let two = a.values().copied().max().unwrap_or(0).max(0);
        let mut z = if mark {
            let l = self.path2(c, v, memo);
            let r = self.path2(c, c.r(u), memo);
            ((one + two).max(l).max(r) + 1) / 2
        } else {
            (one.max(two) + 1) / 2
        };
        if !mark {
            for (t, p) in o {
                if let Some(&q) = a.get(&t) {
                    z = z.max(p + q + get(&self.f, c.canonical([t, u, v])));
                }
            }
        } else {
            for (t, p) in o {
                for (w, h) in self.outgoing(c, t) {
                    if let Some(&q) = a.get(&w) {
                        z = z.max(
                            p + h
                                + q
                                + get(&self.f, c.canonical([t, w, v]))
                                + get(&self.f, c.canonical([w, u, t])),
                        );
                    }
                }
            }
        }
        gaps.insert(k, -z);
        -z
    }
}
// Direct scaffold test of a window of two, three or four words. Index
// each scaffold by every prefix of its leaf order using digits 1 through 6
// in base 8. The initial leaf can be fixed to zero by a direct chart.
struct Fits {
    catalog: HashMap<u32, Vec<[u8; 6]>>,
    memo: HashMap<[u16; 4], bool>,
}
impl Fits {
    fn new() -> Self {
        let mut catalog = HashMap::new();
        let mut count = 0;
        for code in 0usize..6usize.pow(5) {
            let seq = std::array::from_fn::<_, 6, _>(|j| {
                if j == 0 {
                    0
                } else {
                    (code / 6usize.pow((j - 1) as u32)) % 6
                }
            });
            if !(0..6).all(|j| seq.contains(&j)) {
                continue;
            }
            for mask in 0usize..64 {
                let mut targets = [0u8; 6];
                let mut ok = true;
                for i in 0..6 {
                    targets[i] = 63 ^ (3 << (seq[i] & !1));
                }
                for i in 0..6 {
                    if mask & (1 << i) == 0 {
                        continue;
                    }
                    let j = (i + 1) % 6;
                    if seq[i] / 2 == seq[j] / 2 {
                        ok = false;
                        break;
                    }
                    targets[i] ^= 1 << seq[j];
                    targets[j] ^= 1 << seq[i];
                }
                if !ok {
                    continue;
                }
                count += 1;
                let mut key = 0;
                for &l in &seq {
                    key = 8 * key + (l + 1) as u32;
                    catalog.entry(key).or_insert_with(Vec::new).push(targets);
                }
            }
        }
        assert_eq!(count, 4096);
        for q in catalog.values_mut() {
            q.sort_unstable();
            q.dedup();
        }
        Self {
            catalog,
            memo: HashMap::new(),
        }
    }
    // Concatenate the word pairs. A run of a local leaf can use each target
    // once. Interior runs must exhaust all available targets. This also forces
    // both internal edges at the width-two middle run of a three-leaf word.
    // A complete four-word window forbids repeating an ordered pair on any lap.
    fn run_test(&self, c: &Chart, t: [u16; 4]) -> bool {
        let mut last = 6;
        let mut len = 0;
        let mut mask = [0u8; 20];
        let mut first = [6u8; 6];
        let mut seen = [0u8; 6];
        let mut key = 0;
        for w in t {
            if w == BL {
                continue;
            }
            for &[a, b] in &c.words[w as usize] {
                if a != last {
                    if len < 6 {
                        key = key * 8 + (a as u32 + 1);
                        first[len] = a;
                    } else if first[len % 6] != a {
                        return false;
                    }
                    len += 1;
                    last = a;
                }
                if mask[len - 1] & (1 << b) != 0 {
                    return false;
                }
                if t[3] != BL && seen[a as usize] & (1 << b) != 0 {
                    return false;
                }
                seen[a as usize] |= 1 << b;
                mask[len - 1] |= 1 << b;
            }
        }
        let Some(group) = self.catalog.get(&key) else {
            return false;
        };
        group.iter().any(|limits| {
            (0..len).all(|k| {
                if k == 0 || k + 1 == len {
                    mask[k] & !limits[k % 6] == 0
                } else {
                    mask[k] == limits[k % 6]
                }
            })
        })
    }
    fn fit(&mut self, c: &Chart, mut t: [u16; 4]) -> bool {
        if t[0] == BL {
            t.rotate_left(1);
        }
        assert!(t[0] != BL && t[1] != BL);
        let g = c.align[t[0] as usize][0];
        let p = t.map(|a| c.act[g][a as usize]);
        if let Some(&a) = self.memo.get(&p) {
            return a;
        }
        let ok = self.run_test(c, p);
        self.memo.insert(p, ok);
        ok
    }
    // A triangle with both outer fields missing needs no window test. At a
    // mark test the two extensions separately, dropping any missing flank.
    fn turn(&mut self, c: &Chart, u: E, v: E) -> bool {
        if u[0] != BL {
            assert!(u[4] != BL && u[5] != BL);
            if u[3] == BL && v[2] == BL {
                return true;
            }
            self.fit(c, [u[3], u[4], u[5], v[2]])
        } else {
            self.fit(c, [u[3], u[4], v[1], BL]) && self.fit(c, [BL, u[4], v[1], v[2]])
        }
    }
}
// P and nu belong to slots. Alpha belongs to the turn after that slot.
struct Local {
    alpha: Vec<i128>,
    p: Vec<i128>,
    nu: Vec<i128>,
}
fn owners(b: &Book, t: &Table) -> Local {
    let c = &b.ch;
    let mut out = Local {
        alpha: vec![],
        p: vec![],
        nu: vec![],
    };
    let mut memo = Map::new();
    let mut missing = [0; 2];
    let mut gaps = Map::new();
    let mut fit = Fits::new();
    let mut deltas = 0;
    for r in &b.rows {
        let cost = r.defect();
        // Compute S0 and 12 S-prime directly. No provisional deductions are used.
        let mut s0 = -D * cost;
        let mut sp = 12 * s0;
        let hot = r.tag >= 0;
        for j in r.start..r.start + r.size {
            let e = b.records[j];
            let l = b.records[b.prev[j]];
            let u = x(e);
            let v = b.records[b.next[j]];
            let rr = b.records[b.next[b.next[j]]];
            let ke = c.one(e);
            let kv = c.canonical([u, v]);
            assert!(fit.turn(c, u, v));
            let p =
                t.p.get(&c.canonical([e, l, v]))
                    .copied()
                    .unwrap_or(-get(&t.lambda, ke));
            let step = t.step(c, [u, v], &mut memo, &mut gaps, &mut missing);
            let mark = b.mark(j);
            let delta = if mark { 0 } else { t.delta(c, [l, u, v, rr]) };
            deltas += usize::from(delta > 0);
            let nu = if mark && b.mark(b.prev[j]) {
                if hot {
                    get(&t.v, c.canonical([u, v, l]))
                        + get(&t.v, c.canonical([c.r(e), c.r(x(l)), c.i(v)]))
                        + L / 2
                } else {
                    2 * get(&t.d, ke)
                }
            } else {
                0
            };
            let a = step - delta
                + match (hot, mark) {
                    (true, true) => get(&t.n, kv),
                    (false, true) => -38 * D / 1000 - get(&t.b, kv),
                    (true, false) => get(&t.h, (r.tag, c.canonical([l, u, v, rr]))),
                    (false, false) => -get(&t.y, kv),
                };
            let common = p + get(&t.q, ke);
            s0 += common + step - delta;
            sp += 12 * (common + get(&t.e, ke) - nu + a) - if mark { 3 * Q } else { 4 * T };
            out.p.push(p);
            out.nu.push(nu);
            out.alpha.push(a);
        }
        assert_eq!(
            s0, r.s0,
            "first record {} degree {} tag {} missing {missing:?}",
            r.start, r.size, r.tag
        );
        assert_eq!(
            sp, r.score12,
            "d4 record {} degree {} tag {}",
            r.start, r.size, r.tag
        );
    }
    println!(
        "Original scores verified, unlisted steps {missing:?}, distinct {}, positive deductions {deltas}, native windows {}",
        gaps.len(),
        fit.memo.len()
    );
    out
}
impl Table {
    #[inline]
    fn w(&self, c: &Chart, [u, v, w, l, b]: K5) -> i128 {
        let base = get(&self.f, c.canonical([u, v, w]));
        if u[0] == BL {
            return base;
        }
        base + get(&self.arm, c.canonical([u, v, w, l]))
            + get(&self.arm, c.canonical([c.r(u), c.r(w), c.r(v), c.i(b)]))
    }
    #[inline]
    fn z(&self, c: &Chart, [u, v, w, _, _]: K5) -> i128 {
        get(&self.z, c.canonical([u, v, w]))
    }
}

#[derive(Default)]
struct Counts {
    valid: [u64; 4],
    marks: [u64; 4],
    half: u64,
    pi: u64,
    z: u64,
}
impl Counts {
    fn add(&mut self, other: Self) {
        for i in 0..4 {
            self.valid[i] += other.valid[i];
            self.marks[i] += other.marks[i];
        }
        self.half += other.half;
        self.pi += other.pi;
        self.z += other.z;
    }
}

struct Ledger<'a> {
    book: &'a Book,
    table: Table,
    local: Local,
}
impl Ledger<'_> {
    fn check(&self, k: usize, contact: Contact, fit: &mut Fits, count: &mut Counts) {
        let b = self.book;
        let c = &b.ch;
        let t = &self.table;
        let o = &self.local;
        let Contact {
            i,
            j,
            g,
            flags,
            side,
            grant,
        } = contact;
        let reflected = g >= 48;

        // Transform the opposite flanks to i's frame. J describes the
        // side following i. The other side is described with the ends exchanged.
        let [u, v, l] = [x(b.records[i]), b.records[b.next[i]], b.records[b.prev[i]]];
        let a = if reflected { b.next[j] } else { b.prev[j] };
        let d = if reflected { b.prev[j] } else { b.next[j] };
        let w = x(c.e(g, b.records[a]));
        let joint = [u, v, w, l, c.e(g, b.records[d])];
        let joins = [joint, opp(joint)];
        let valid = joins.map(|[u, v, w, _, _]| {
            if u[0] == BL {
                return true;
            }
            assert!(v[0] != BL && w[0] != BL);
            // The two supplied turns must pass. The third is the extra test.
            assert!(fit.turn(c, u, v) && fit.turn(c, w, u));
            fit.turn(c, v, w)
        });
        count.valid[usize::from(valid[0]) + 2 * usize::from(valid[1])] += 1;
        let eligible = valid == [true, true];
        assert_eq!(eligible, side[0] != i64::MAX, "contact {k} {i} {j} {g}");
        if !eligible {
            assert_eq!((side[1], grant), (i64::MAX, i64::MAX));
            return;
        }
        count.marks[flags % 4] += 1;
        let tags = [b.row(i).tag, b.row(j).tag];
        let hot = tags[0] >= 0 && tags[1] >= 0;
        let marked = joins.map(|p| p[0][0] == BL);
        let prices = joins.map(|q| t.w(c, q));
        let beta = prices[0] + prices[1] - o.p[i] - o.p[j];
        assert!(beta >= 0);
        let z: [i128; 2] = std::array::from_fn(|s| {
            if hot && marked[s] {
                t.z(c, joins[s])
            } else {
                0
            }
        });
        count.z += u64::from(z != [0, 0]);
        let pi = if hot && marked == [false, false] {
            let p = get(&t.pi, (tags[0], tags[1], c.canonical(joins[0])));
            let q = get(&t.pi, (tags[1], tags[0], c.canonical(joins[1])));
            assert_eq!(p, -q);
            [p, q]
        } else {
            [0, 0]
        };
        count.pi += u64::from(pi[0] != 0);
        let re = if marked == [true, true] {
            beta + z[0] + z[1] + o.nu[i] + o.nu[j]
        } else {
            assert_eq!((o.nu[i], o.nu[j]), (0, 0));
            0
        };
        assert!(re >= 0);
        assert_eq!(i128::from(grant), 12 * re);
        let mut sum = 0;
        for s in 0..2 {
            let w12 = if marked[s] {
                12 * (prices[s] + z[s])
            } else if marked[1 - s] {
                12 * (prices[s] - beta - z[1 - s])
            } else {
                12 * (prices[s] - pi[s]) - 6 * beta
            };
            let left = if s == 0 { i } else { b.prev[i] };
            let right = if (s == 0) == reflected { j } else { b.prev[j] };
            assert!(b.mark(left) == marked[s] && b.mark(right) == marked[s]);
            let field =
                w12 + 6 * (o.alpha[left] + o.alpha[right]) - if marked[s] { 3 * Q } else { 4 * T };
            assert_eq!(field, i128::from(side[s]), "contact {k} side {s}");
            count.half += u64::from(w12 % 12 != 0);
            sum += w12;
        }
        assert_eq!(sum, 12 * (o.p[i] + o.p[j] - o.nu[i] - o.nu[j] + re));
    }
}

pub fn verify(book: &Book, register: &Register) {
    let table = Table::read(&book.ch);
    let local = owners(book, &table);
    let ledger = Ledger { book, table, local };
    let ticket = AtomicUsize::new(1);
    let total = std::thread::scope(|scope| {
        let mut jobs = vec![];
        for _ in 0..WORKERS {
            jobs.push(scope.spawn(|| {
                let mut fit = Fits::new();
                let mut count = Counts::default();
                loop {
                    let start = ticket.fetch_add(16384, Ordering::Relaxed);
                    if start > NE {
                        break;
                    }
                    for k in start..(start + 16384).min(NE + 1) {
                        ledger.check(k, register.get(k), &mut fit, &mut count);
                    }
                }
                count
            }));
        }
        let mut total = Counts::default();
        for job in jobs {
            total.add(job.join().unwrap());
        }
        total
    });
    assert_eq!(total.valid.iter().sum::<u64>(), NE as u64);
    assert_eq!(total.valid[3], total.marks.iter().sum::<u64>());
    println!("Counts by after + 2 before validity {:?}", total.valid);
    println!("Eligible by mark mask {:?}", total.marks);
    println!(
        "Half-integral sides {}, contacts with pi {}, contacts with z {}",
        total.half, total.pi, total.z
    );
}
