//! Exact donor obligations at every high declaration and all exterior contacts.
#[path = "../../lib/ledger/ledger.rs"]
mod ledger;
#[allow(dead_code)]
#[path = "../../lib/turns/support.rs"]
mod support;
use std::{
    collections::HashMap,
    fs::File,
    io::{BufRead, BufReader},
};
use support::{Dict, N};
type E = [u16; 6];
type I = i64;
const BL: u16 = N as u16;
const U: I = 2395008;
fn x([a, b, c, d, e, f]: E) -> E {
    [d, e, f, a, b, c]
}
fn lines(dir: &str, p: &str) -> impl Iterator<Item = String> {
    BufReader::new(File::open(format!("{dir}/{p}")).unwrap())
        .lines()
        .map(Result::unwrap)
}
struct Charts {
    d: Dict,
    inv: [u8; 96],
    comp: [[u8; 96]; 96],
    min: Vec<Vec<u8>>,
}
impl Charts {
    fn new() -> Self {
        let mut d = Dict::new();
        let mut inv = [0; 96];
        let mut comp = [[0; 96]; 96];
        for g in 0..48 {
            for h in 0..48 {
                let q = (0..48)
                    .find(|&j| (0..N).all(|t| d.maps[j][t] == d.maps[g][d.maps[h][t] as usize]))
                    .unwrap();
                for i in 0..2 {
                    for k in 0..2 {
                        comp[g + 48 * i][h + 48 * k] = (q + 48 * (i ^ k)) as u8;
                    }
                }
                if q == 0 {
                    inv[g] = h as u8;
                    inv[g + 48] = (h + 48) as u8;
                }
            }
        }
        let min = (0..N)
            .map(|t| {
                let w = d.rep(t as u16);
                (0..48u8).filter(|&g| d.maps[g as usize][t] == w).collect()
            })
            .collect();
        d.inv.push(BL);
        d.rev.push(BL);
        for row in &mut d.maps {
            row.push(BL);
        }
        Self { d, inv, comp, min }
    }
    fn act(&self, [a, b, c, d, e, f]: E, g: u8) -> E {
        let z = if g >= 48 {
            [c, b, a, f, e, d].map(|v| self.d.rev[v as usize])
        } else {
            [a, b, c, d, e, f]
        };
        z.map(|v| self.d.maps[(g % 48) as usize][v as usize])
    }
    fn frames(&self, k: E) -> (E, Vec<u8>) {
        let mut least = [BL; 6];
        let mut list = vec![];
        for r in [0, 48] {
            let p = self.act(k, r);
            let head = if p[0] == BL { p[1] } else { p[0] };
            for &s in &self.min[head as usize] {
                let g = s + r;
                let e = self.act(k, g);
                if e < least {
                    least = e;
                    list.clear();
                }
                if e == least {
                    list.push(g);
                }
            }
        }
        assert!(!list.is_empty());
        (least, list)
    }
}
struct Owner {
    data: Vec<u16>,
    shift: I,
    tag: i32,
}
#[derive(Clone, Copy)]
struct Slot {
    prev: u32,
    next: u32,
    e: E,
}
const NS: u32 = 654907;
const TARGET: i64 = 2060000;
const CREDIT: i64 = 2200000;
const RECIPIENTS: [(usize, usize); 4] = [(84037, 4), (84717, 4), (302464, 3), (217109, 3)];
fn record(d: &Charts, data: &[u16], j: usize) -> E {
    let n = data.len() / 2;
    let l = (j + n - 1) % n;
    let r = (j + 1) % n;
    let before = data[2 * l + 1];
    let after = data[2 * j + 1];
    [
        if before == BL { BL } else { data[2 * l] },
        data[2 * j],
        if after == BL { BL } else { data[2 * r] },
        after,
        d.d.inv[data[2 * j] as usize],
        d.d.inv[before as usize],
    ]
}
const BASE: i64 = 2060000;
struct Test {
    id: usize,
    pays: Vec<bool>,
    start: usize,
    budget: i64,
    prices: Vec<i64>,
}
fn high_key(ch: &Charts, e: E, f: E) -> [E; 2] {
    let mut z = [[BL; 6]; 2];
    for r in [0u8, 48] {
        let [a, b] = if r == 0 { [e, f] } else { [f, e] };
        let pivot = ch.act(a, r)[1] as usize;
        for &j in &ch.min[pivot] {
            z = z.min([ch.act(a, r + j), ch.act(b, r + j)]);
        }
    }
    z
}
static PAY: std::sync::OnceLock<Box<[bool]>> = std::sync::OnceLock::new();
fn direct(i: u32) -> bool {
    PAY.get().unwrap()[i as usize]
}
#[derive(Default)]
struct Asked {
    trade: HashMap<(usize, usize, usize, usize, usize), u32>,
    jgrant: HashMap<(usize, usize), Vec<[u32; 5]>>,
    sharp: std::collections::HashSet<usize>,
    di: std::collections::HashSet<u32>,
    p: HashMap<usize, I>,
    w: HashMap<[u32; 3], (u32, I)>,
}
impl Asked {
    fn decode(dir: &str) -> Self {
        let mut ret = Self::default();
        for l in lines(dir, "active.arms") {
            let [id, h, i, u, g, v, a] = parse(&l).map(|s| u32::try_from(s).unwrap());
            assert!((730000000..740000000).contains(&id));
            assert!(h < 542030 && g < 96 && a < 96 && u <= NS && v <= NS);
            ret.jgrant
                .entry((h as usize, i as usize))
                .or_default()
                .push([u, g, v, a, id]);
        }
        ret.sharp = lines(dir, "q139.allow")
            .map(|line| line.parse().unwrap())
            .collect();
        for line in lines(dir, "active.trade") {
            let [h, t, k, j, g, key] = parse(&line);
            assert!(matches!(key.abs(), 700000000 | 700000001));
            let x = (h as usize, t as usize, k as usize, j as usize, g as usize);
            assert!(
                ret.trade
                    .insert(
                        x,
                        key.unsigned_abs() as u32 + if key < 0 { 1u32 << 31 } else { 0 }
                    )
                    .is_none()
            );
        }
        let mut r = lines(dir, "active.req");
        while let Some(line) = r.next() {
            let [key, _, _, _, cost, i, l, h] = parse(&line);
            match key {
                400000000..500000000 => {
                    let m = (key - 400000000) as usize;
                    if let Some(old) = ret.p.insert(m, cost) {
                        assert_eq!(old, cost);
                    }
                }
                500000000..600000000 => {
                    assert!(
                        ret.w
                            .insert([idx(i), idx(l), idx(h)], (idx(key), cost))
                            .is_none()
                    );
                    let [reflected, _, _, _, _, _, _, _] = parse(&r.next().unwrap());
                    assert_eq!(reflected, key + 100000000);
                }
                600000000..700000000 => {
                    assert!(ret.di.insert(idx(key)));
                }
                _ => panic!(),
            }
        }
        println!(
            "targets P {} W {} I {} signed transfers {}",
            ret.p.len(),
            ret.w.len(),
            ret.di.len(),
            ret.trade.len()
        );
        ret
    }
}

struct Atlas {
    slots_on: Vec<bool>,
    goal: Asked,
    high: std::collections::HashSet<[E; 2]>,
    recipient: HashMap<E, Vec<E>>,
    tests: Vec<Test>,
    ch: Charts,
    rows: Vec<Owner>,
    slots: Vec<Slot>,
}
impl Atlas {
    fn new(dir: &str) -> Self {
        let mut active = vec![false; 104290];
        for row in lines(dir, "statall") {
            let i = row.parse::<usize>().unwrap();
            assert!(!active[i]);
            active[i] = true;
        }
        assert_eq!(active.iter().filter(|&&t| t).count(), 877);
        let ch = Charts::new();
        let mut rows = vec![];
        let mut slots = vec![];
        let mut tests = vec![];
        let mut slots_on = vec![];
        let goal = Asked::decode(dir);
        let mut old = lines(dir, "caps.txt");
        let mut fresh = lines(dir, "donor.txt");
        let mut positions = 0;
        let mut changed = 0;
        let mut eligible = std::collections::HashSet::new();
        for (id, line) in lines(dir, "high.txt").enumerate() {
            let Some(&(_, at)) = RECIPIENTS.iter().find(|p| p.0 == id) else {
                continue;
            };
            let data = line
                .split_whitespace()
                .skip(5)
                .map(|s| s.parse::<u16>().unwrap())
                .collect::<Vec<_>>();
            let r = record(&ch, &data, at);
            for g in 0..96 {
                eligible.insert(x(ch.act(r, g)));
            }
        }
        let mut high = std::collections::HashSet::new();
        let mut recipient = HashMap::<E, Vec<E>>::new();
        for (row, l) in lines(dir, "low.txt")
            .chain(lines(dir, "high.txt"))
            .enumerate()
        {
            let mut t = l.split_ascii_whitespace();
            let shift = t.next().unwrap().parse::<I>().unwrap();
            let tag = t.next().unwrap().parse::<i32>().unwrap();
            let data = t
                .skip(3)
                .map(|x| x.parse::<u16>().unwrap())
                .collect::<Vec<_>>();
            let n = data.len() / 2;
            assert_eq!(2 * n, data.len());
            assert!((4..=24).contains(&n));
            let first = slots.len();
            if row < 104290 {
                for u in 0..n {
                    if direct((first + u + 1) as u32) {
                        assert!(active[row]);
                    }
                    slots_on.push(active[row]);
                }
            } else {
                if row == 104290 {
                    assert_eq!(first, NS as usize);
                }
                let mut prices = vec![];
                let mut marks = 0;
                for &y in data[1..].iter().step_by(2) {
                    let h = old.next().unwrap().parse::<I>().unwrap();
                    let hp = fresh.next().unwrap().parse::<I>().unwrap();
                    positions += 1;
                    changed += usize::from(h != hp);
                    if y == BL {
                        assert_eq!(hp, h);
                        assert!(hp >= 9100000);
                        marks += 1;
                    } else {
                        assert!((4100000..=h).contains(&hp));
                    }
                    prices.push(hp);
                }
                for u in 0..n {
                    if data[2 * u + 1] == BL {
                        high.insert(high_key(
                            &ch,
                            record(&ch, &data, u),
                            record(&ch, &data, (u + 1) % n),
                        ));
                    }
                }
                if row == 104290 + 199323 {
                    let e = record(&ch, &data, 4);
                    let f = record(&ch, &data, 0);
                    for g in 0..96 {
                        let [x, y] = if g < 48 { [e, f] } else { [f, e] };
                        recipient
                            .entry(ch.act(y, g))
                            .or_default()
                            .push(ch.act(x, g));
                    }
                }
                let c = 12 - (2 * n + marks) as i64;
                let budget = shift + U * (BASE + 209000 * c);
                tests.push(Test {
                    id: row - 104290,
                    pays: (0..n)
                        .map(|i| eligible.contains(&record(&ch, &data, i)))
                        .collect(),
                    start: first,
                    budget,
                    prices,
                });
            }
            for j in 0..n {
                let a = (j + n - 1) % n;
                let b = (j + 1) % n;
                let left = data[2 * a + 1];
                let right = data[2 * j + 1];
                let w = data[2 * j];
                let e = [
                    if left == BL { BL } else { data[2 * a] },
                    w,
                    if right == BL { BL } else { data[2 * b] },
                    right,
                    ch.d.inv[w as usize],
                    ch.d.inv[left as usize],
                ];
                slots.push(Slot {
                    prev: (first + a) as u32,
                    next: (first + b) as u32,
                    e,
                });
            }
            rows.push(Owner { data, shift, tag });
        }
        assert_eq!(positions, 3463089);
        assert!(old.next().is_none() && fresh.next().is_none());
        assert_eq!(tests.len(), 542030);
        println!(
            "high positions {positions}, changes {changed}, tests {} opposite high classes {}",
            tests.len(),
            high.len()
        );
        Self {
            goal,
            ch,
            rows,
            slots,
            tests,
            high,
            recipient,
            slots_on,
        }
    }
    fn edges(&self) -> Vec<[u32; 3]> {
        let mut map = HashMap::<E, Vec<(u32, u8)>>::new();
        for (i, z) in self.slots.iter().enumerate() {
            let (k, ids) = self.ch.frames(z.e);
            for g in ids {
                map.entry(k).or_default().push((i as u32, g));
            }
        }
        let mut out = vec![[0; 3]];
        for (i, a) in self.slots.iter().take(NS as usize).enumerate() {
            let (k, gs) = self.ch.frames(x(a.e));
            let i = i as u32;
            let b = self.ch.inv[gs[0] as usize];
            let mask = u32::from(a.e[0] == BL) + 2 * u32::from(a.e[2] == BL);
            for &(j, g) in map.get(&k).into_iter().flatten() {
                let q = self.ch.comp[b as usize][g as usize];
                let inv = self.ch.inv[q as usize];
                if (i, q) > (j, inv) {
                    continue;
                }
                assert_eq!(self.ch.act(self.slots[j as usize].e, q), x(a.e));
                let fold = q < 48 && q == inv && i == j;
                out.push([i, j, mask + 4 * u32::from(fold) + 8 * q as u32]);
            }
        }
        println!("raw paired contacts {}", out.len() - 1);
        out
    }
}

fn parse<const K: usize>(row: &str) -> [i64; K] {
    let mut iter = row.split_whitespace().map(|s| s.parse().unwrap());
    let a = std::array::from_fn(|_| iter.next().unwrap());
    assert!(iter.next().is_none());
    a
}
fn idx(v: i64) -> u32 {
    u32::try_from(v).unwrap()
}
#[derive(Clone, Copy)]
struct Link {
    to: u32,
    g: u8,
    z: i32,
}
use std::sync::atomic::AtomicI32;
static QR: std::sync::OnceLock<(Vec<AtomicI32>, Vec<AtomicI32>)> = std::sync::OnceLock::new();
fn initqr() {
    let make = |n: usize| (0..n).map(|_| AtomicI32::new(i32::MAX)).collect::<Vec<_>>();
    QR.set((make(654907 * 2), make(4 * 28997079))).unwrap();
}
struct Plan {
    marked: Vec<usize>,
    raw_id: Vec<u32>,
    z: Vec<bool>,
    u: HashMap<[u32; 4], u32>,
    adj: Vec<Vec<Link>>,
    old: Vec<[i64; 3]>,
    x: Vec<I>,
    p: Vec<I>,
    label: Vec<u32>,
    gamma: HashMap<[u32; 3], I>,
}
impl Plan {
    fn new(dir: &str, a: &Atlas) -> Self {
        let raw = a.edges();
        // Contact prices use the order of the closed verifier. Reconcile
        // every key, including both flags for marks and the reversal bit.
        {
            use std::io::Read;
            let mut input = BufReader::new(File::open(format!("{dir}/wide.edges")).unwrap());
            let mut word = [0u8; 4];
            for rec in std::iter::once(&[104290, NS, 28997079])
                .chain(raw.iter().filter(|row| row[1] < NS))
            {
                for &field in rec {
                    input.read_exact(&mut word).unwrap();
                    assert_eq!(u32::from_le_bytes(word), field);
                }
            }
            assert_eq!(input.read(&mut word).unwrap(), 0);
        }
        let old = ledger::evaluate(dir, &a.rows, &raw, 12);
        let x = lines(dir, "slots.txt")
            .map(|l| parse::<2>(&l)[0])
            .collect::<Vec<_>>();
        assert_eq!(x.len(), NS as usize);
        let mut gamma = HashMap::new();
        for line in lines(dir, "gamma.txt") {
            let [k, r, s, c] = parse(&line);
            assert!(r > 0 || s > 0);
            assert!(gamma.insert([idx(k), idx(r), idx(s)], c).is_none());
        }
        let mut keys = HashMap::new();
        for line in lines(dir, "pairs.txt") {
            let [i, j, g, b, t] = parse(&line);
            assert!(keys.insert([idx(i), idx(j), idx(g)], (b, idx(t))).is_none());
        }
        let supplied = keys.len();
        let mut adj = vec![vec![]; a.slots.len()];
        let mut p = vec![0; raw.len()];
        let mut label = vec![0; raw.len()];
        let mut ids = vec![0u32; raw.len()];
        let mut physical = 0usize;
        let mut tags = 0;
        let mut marked = vec![];
        let mut raw_id = 0u32;
        let mut u = HashMap::new();
        for (k, &[i, j, bits]) in raw.iter().enumerate().skip(1) {
            if j < NS {
                raw_id += 1;
                ids[k] = 2 * raw_id + u32::from(bits & 4 != 0);
            }
            if old[k][0] == I::MAX {
                continue;
            }
            physical += 1;
            if j < NS {
                for side in 0..2 {
                    if bits & (2 >> side) != 0 {
                        marked.push(2 * raw_id as usize + side);
                    }
                }
            }
            let g = (bits / 8) as u8;
            let h = a.ch.inv[g as usize];
            if let Some((v, t)) = keys.remove(&[i, j, g as u32]) {
                p[k] = v;
                label[k] = t;
                tags += usize::from(t != 0);
            }
            if bits & 4 != 0 {
                assert_eq!(p[k], 0);
                assert_eq!(old[k][0], old[k][1]);
            }

            if j < NS && a.slots_on[i as usize] && a.slots_on[j as usize] {
                for side in 0..2u32 {
                    if bits & (2 >> side) == 0 {
                        let id = 300000000 + 2 * raw_id + if bits & 4 != 0 { 0 } else { side };
                        let t = [i, j, u32::from(g), 1 - side];
                        let r = [j, i, u32::from(h), if g < 48 { side } else { 1 - side }];
                        for q in [t, r] {
                            if let Some(v) = u.insert(q, id) {
                                assert_eq!(v, id);
                            }
                        }
                    }
                }
            }
            let z = i32::try_from(k).unwrap();
            adj[i as usize].push(Link { to: j, g, z });
            if (i, g) != (j, h) {
                adj[j as usize].push(Link {
                    to: i,
                    g: h,
                    z: if g < 48 { -z } else { z },
                });
            }
        }
        assert!(keys.is_empty(), "unmatched {}", keys.len());
        for v in &mut adj {
            v.sort_unstable_by_key(|w| (w.to, w.g));
            assert!(v.windows(2).all(|w| (w[0].to, w[0].g) < (w[1].to, w[1].g)));
        }
        println!(
            "physical {physical}, supplied {supplied}, labeled {tags}, overrides {}",
            gamma.len()
        );
        println!("low catalogue {raw_id} signed triangle keys {}", u.len());
        assert_eq!(raw_id, 28997078);
        assert_eq!(u.len(), 82813);
        let z = a.slots_on.clone();
        Self {
            marked,
            raw_id: ids,
            adj,
            old,
            x,
            p,
            label,
            gamma,
            z,
            u,
        }
    }
    fn corner(&self, t: u32, v: i32, w: i32) -> I {
        let l = self.label[v.unsigned_abs() as usize];
        let r = self.label[w.unsigned_abs() as usize];
        if l == 0 && r == 0 {
            self.x[t as usize]
        } else {
            self.gamma[&[t, l, r]]
        }
    }

    fn old(&self, z: i32) -> I {
        self.old[z.unsigned_abs() as usize][usize::from(z < 0)]
    }
    fn shift(&self, z: i32) -> I {
        self.p[z.unsigned_abs() as usize] * I::from(z.signum())
    }
}
type Role = (u32, u8);
struct Arm {
    radial: Link,
    edge: u32,
    corner: u32,
    after: bool,
    single: I,
    isolate: I,
    middle: Vec<(Role, I, I, u32, u32)>,
}
type Extra = u32;
struct Stage {
    trade: HashMap<(usize, usize), u32>,
    over: Vec<(usize, usize, I, u32)>,
    issue: Vec<usize>,
    extra: HashMap<(usize, usize), Extra>,
    owned: Vec<u32>,
    mark: bool,
    s: Vec<(usize, usize, I)>,
    l: Vec<I>,
    r: Vec<I>,
}
impl Plan {
    fn residual(&self, z: i32) -> I {
        -2 * self.old(z) + self.old[z.unsigned_abs() as usize][2]
    }

    // When left, take the slot in the first radial position of the face.
    // The next slot around the same face is the previous contact in its
    // transported local order. The convention at right is reversed.
    fn arm(
        &self,
        rate: I,
        a: &Atlas,
        radial: Link,
        left: bool,
        mark: bool,
        price: I,
        guard: E,
        restricted: bool,
    ) -> Arm {
        let t = radial.to;
        let slot = a.slots[t as usize];
        let after = left == (radial.g < 48);
        let edge = if after { slot.prev } else { slot.next };
        let corner = if after { edge } else { t };
        assert_eq!(mark, a.slots[corner as usize].e[2] == BL);
        let x = self.x[corner as usize];
        let isolate = (x.max(0) + 1) / 2;
        let mut middle = vec![];
        let single = if mark {
            let mut bound = 547 + isolate;
            let mut uplifts = vec![];
            let mut found = false;
            let need =
                QR.get().unwrap().0[2 * t as usize + usize::from(!after)].load(Relaxed) as i64;
            for &b in &self.adj[edge as usize] {
                if b.to >= NS {
                    continue;
                }
                let at_b = if after == (b.g >= 48) {
                    b.to
                } else {
                    a.slots[b.to as usize].prev
                };
                assert_eq!(a.slots[at_b as usize].e[2], BL);
                let y = self.shift(if after { b.z } else { -b.z });
                let g = a.ch.comp[radial.g as usize][b.g as usize];
                let r = self.residual(if left { radial.z } else { -radial.z })
                    + self.residual(if after { b.z } else { -b.z });
                let f = 2 * (self.raw_id[b.z.unsigned_abs() as usize] / 2)
                    + u32::from((b.to, a.ch.inv[b.g as usize]) > (edge, b.g));
                middle.push(((at_b, g), x + y, r, b.to, f));
                let cap = 547 + (x + y + self.x[at_b as usize] + 1).div_euclid(2).max(0) + rate;
                let admissible = if !restricted && need >= 9100000 {
                    true
                } else {
                    let opposite = if b.to == at_b {
                        a.slots[at_b as usize].next
                    } else {
                        at_b
                    };
                    let lower = crate::x(a.ch.act(a.slots[opposite as usize].e, g));
                    let upper = crate::x(guard);
                    a.high.contains(&high_key(&a.ch, lower, upper))
                        || a.high.contains(&high_key(&a.ch, upper, lower))
                };
                found |= admissible;
                bound = bound.max(if !restricted || admissible { cap } else { rate });
                if restricted && admissible {
                    let id = self.raw_id[b.z.unsigned_abs() as usize] as usize;
                    if id % 2 == 1 {
                        for e in 0..4 {
                            uplifts.push(4 * (id / 2) + e);
                        }
                    } else {
                        let sign = usize::from((b.z < 0) == after);
                        let spot = usize::from((edge, b.g) > (b.to, a.ch.inv[b.g as usize]));
                        uplifts.push(2 * (id + sign) + spot);
                    }
                }
            }
            let mut answer = bound.min(price + rate);
            if !restricted && !found {
                answer = answer.min((547 + isolate).max(rate + need));
            }
            if restricted {
                let (one, two) = QR.get().unwrap();
                let v = (answer - rate).clamp(0, 9100000) as i32;
                one[2 * t as usize + usize::from(!after)].fetch_min(v, Relaxed);
                for s in uplifts {
                    two[s].fetch_min(v, Relaxed);
                }
            }
            answer
        } else {
            price.min(103 + isolate)
        };
        Arm {
            radial,
            edge,
            after,
            corner,
            single,
            isolate,
            middle,
        }
    }
    fn x_arm(&self, s: &Arm, z: i32) -> I {
        if s.after {
            self.corner(s.corner, z, 0)
        } else {
            self.corner(s.corner, 0, z)
        }
    }
    fn check_ring(&self, rate: I, a: &Atlas, job: &Test) -> Vec<Stage> {
        let n = job.prices.len();
        let mut transitions = vec![];

        for i in 0..n {
            let id = job.start + i;
            let mark = a.slots[id].e[2] == BL;
            let price = job.prices[i];
            let special = mark && job.id == 199323;
            let ports = |j: usize, left: bool| {
                self.adj[j]
                    .iter()
                    .filter(|l| l.to < NS)
                    .map(|&l| {
                        self.arm(
                            rate,
                            a,
                            l,
                            left,
                            mark,
                            price,
                            a.slots[if left { job.start + (i + 1) % n } else { id }].e,
                            a.goal.sharp.contains(&job.id),
                        )
                    })
                    .collect::<Vec<_>>()
            };
            let left = ports(id, true);
            let right = ports(job.start + (i + 1) % n, false);

            // Index 0 means the non-low case. With both states non-low the
            // face has either no low vertex, or one opposite low corner.
            let mut over = vec![];
            let mut issue = vec![];
            let mut extra = HashMap::new();
            let mut step = vec![(0usize, 0usize, if mark { 547 + rate } else { 103 })];
            for (j, l) in left.iter().enumerate() {
                step.push((j + 1, 0, l.single));
            }
            for (k, r) in right.iter().enumerate() {
                step.push((0, k + 1, r.single));
            }
            if !mark {
                issue.push(NONE);
                for l in left.iter().chain(&right) {
                    let j = l.radial.to;
                    issue.push(if self.z[j as usize] {
                        NONE
                    } else {
                        Z0 + 2 * j as usize + usize::from(!l.after)
                    });
                }
                let zid = |l: &Arm| 210000000 + 2 * l.radial.to + u32::from(!l.after);
                for (j, l) in left.iter().enumerate() {
                    let id = 390000000 + zid(l);
                    if a.goal.di.contains(&id) {
                        over.push((j + 1, 0, l.single, id));
                    }
                }
                for (k, r) in right.iter().enumerate() {
                    let id = 390000000 + zid(r);
                    if a.goal.di.contains(&id) {
                        over.push((0, k + 1, r.single, id));
                    }
                }
                for (j, l) in left.iter().enumerate() {
                    if self.z[l.radial.to as usize] {
                        extra.insert((j + 1, 0), zid(l));
                    }
                }
                for (k, r) in right.iter().enumerate() {
                    if self.z[r.radial.to as usize] {
                        extra.insert((0, k + 1), zid(r));
                    }
                }
                let mut ends = HashMap::new();
                for (k, r) in right.iter().enumerate() {
                    assert!(ends.insert((r.edge, r.radial.g), k).is_none());
                }
                for (j, l) in left.iter().enumerate() {
                    for &e in &self.adj[l.edge as usize] {
                        let g = a.ch.comp[l.radial.g as usize][e.g as usize];
                        let Some(&k) = ends.get(&(e.to, g)) else {
                            continue;
                        };
                        let r = &right[k];
                        let z = if l.after { e.z } else { -e.z };
                        let slack = -self.old(l.radial.z) - self.old(-r.radial.z) - self.old(z);
                        assert!(slack >= 0);
                        let bill = self.x_arm(l, z) + self.x_arm(r, z) + self.shift(z);
                        let duty = price.min(103 + bill - slack / U).max(-30000000);
                        let t = self.raw_id[z.unsigned_abs() as usize] as usize;
                        let id = (t & !1) + usize::from(z < 0 && t % 2 == 0);
                        if let Some(&v) = a.goal.p.get(&id) {
                            let expense = (bill + 103).max(v) - slack / U;
                            over.push((j + 1, k + 1, expense, 400000000 + id as u32));
                        }
                        if self.z[l.radial.to as usize] && self.z[r.radial.to as usize] {
                            let ck = [l.edge, r.edge, e.g as u32, u32::from(l.after)];
                            extra.insert((j + 1, k + 1), self.u[&ck]);
                            issue.push(NONE);
                        } else {
                            let t = self.raw_id[z.unsigned_abs() as usize] as usize;
                            issue.push((t & !1) + usize::from(z < 0 && t % 2 == 0));
                        }
                        step.push((j + 1, k + 1, duty));
                    }
                }
            } else {
                let outward = |l: &Arm| x(a.ch.act(a.slots[l.edge as usize].e, l.radial.g));
                if special {
                    let mut pairs = 0;
                    for (j, l) in left.iter().enumerate() {
                        for (k, r) in right.iter().enumerate() {
                            let key = high_key(&a.ch, outward(r), outward(l));
                            let mut cost = 547;
                            if a.high.contains(&key) {
                                let same = [1, 4].iter().any(|&s| {
                                    key == high_key(
                                        &a.ch,
                                        a.slots[job.start + s].e,
                                        a.slots[job.start + (s + 1) % n].e,
                                    )
                                });
                                let off = if i == 4 && !same { 1300000 } else { 0 };
                                cost += (l.isolate + r.isolate - off).max(0);
                                pairs += 1;
                            }
                            step.push((j + 1, k + 1, cost));
                        }
                    }
                    if rate == 0 {
                        println!(
                            "projected mark {i} pairs {} high {pairs}",
                            left.len() * right.len()
                        );
                    }
                }
                // A high opposite the distinguished mark must give a compatible
                // pair of consecutive rays. Test each receiving chart directly.
                if !special {
                    let mut by = HashMap::<E, Vec<usize>>::new();
                    for (k, r) in right.iter().enumerate() {
                        by.entry(outward(r)).or_default().push(k);
                    }
                    let mut count = 0usize;
                    for (j, l) in left.iter().enumerate() {
                        if let Some(keys) = a.recipient.get(&outward(l)) {
                            for key in keys {
                                for &k in by.get(key).into_iter().flatten() {
                                    let duty = 547 + l.isolate + right[k].isolate + 1300000;
                                    assert!(duty <= price);
                                    count += 1;
                                    step.push((j + 1, k + 1, duty));
                                }
                            }
                        }
                    }
                    if count > 0 && rate == 0 {
                        println!("possible opposite donor {} mark {i} pairs {count}", job.id);
                    }
                }
                let mut other = HashMap::<Role, Vec<(usize, I, I, u32, u32)>>::new();
                for (k, r) in right.iter().enumerate() {
                    for &(key, val, cost, site, p) in &r.middle {
                        other.entry(key).or_default().push((k, val, cost, site, p));
                    }
                }
                let mut hit = vec![];
                let mut gain = vec![i64::MIN; right.len()];
                for (j, l) in left.iter().enumerate() {
                    for &(key, c1, r1, sl, pl) in &l.middle {
                        if let Some(tail) = other.get(&key) {
                            for &(k, c2, r2, sr, pr) in tail {
                                let y = c1 + c2 + self.x[key.0 as usize];
                                let s = r1 + r2;
                                assert!(s >= 0);
                                let paid = price.min(547 + y - s / (2 * U)) + rate;
                                assert!(sl != sr && (sl == key.0 || sr == key.0));
                                let codes = if sl == key.0 {
                                    [key.0, pl, pr]
                                } else {
                                    [key.0, pr, pl]
                                };
                                if let Some(&(ix, saved)) = a.goal.w.get(&codes) {
                                    let exp = 547 + y - s / (2 * U) + rate + saved;
                                    over.push((j + 1, k + 1, exp, ix));
                                }
                                if (special || paid > 547 + l.isolate + right[k].isolate)
                                    && paid > gain[k]
                                {
                                    if gain[k] == I::MIN {
                                        hit.push(k);
                                    }
                                    gain[k] = paid;
                                }
                            }
                        }
                    }
                    for k in hit.drain(..) {
                        step.push((j + 1, k + 1, gain[k]));
                        gain[k] = I::MIN;
                    }
                }
            }
            let c = |s: &[Arm]| {
                std::iter::once(0)
                    .chain(s.iter().map(|v| v.isolate))
                    .collect::<Vec<_>>()
            };

            if !mark {
                assert_eq!(issue.len(), step.len());
            }
            let mut trade = HashMap::new();
            if !mark {
                for (side, arms) in [(&left), (&right)].into_iter().enumerate() {
                    for (j, l) in arms.iter().enumerate() {
                        let q = (job.id, i, side, l.radial.to as usize, l.radial.g as usize);
                        if let Some(&key) = a.goal.trade.get(&q) {
                            let at = if side == 0 { (j + 1, 0) } else { (0, j + 1) };
                            assert!(over.iter().any(|r| (r.0, r.1) == at && r.3 >= 600000000));
                            assert!(trade.insert(at, key).is_none());
                        }
                    }
                }
            }
            transitions.push(Stage {
                trade,
                over,
                issue,
                extra,
                owned: std::iter::once(0)
                    .chain(left.iter().map(|z| {
                        if a.slots_on[z.radial.to as usize] {
                            z.radial.to + 1
                        } else {
                            0
                        }
                    }))
                    .collect(),
                mark: mark && !special,
                s: step,
                l: c(&left),
                r: c(&right),
            });
        }
        transitions
    }
}

type J = i128;
const BIG: J = 1 << 100;
const LIMIT: I = 32000004;
struct Prices {
    den: J,
    b: HashMap<u32, J>,
    e: HashMap<u32, J>,
}
impl Prices {
    fn read(path: &str) -> Self {
        let mut lines = BufReader::new(File::open(path).unwrap())
            .lines()
            .map(Result::unwrap);
        let den = lines.next().unwrap().parse::<J>().unwrap();
        assert!((1..=1_000_000_000_000).contains(&den));
        let mut b = HashMap::new();
        let mut e = HashMap::new();
        for line in lines {
            let mut t = line.split_ascii_whitespace();
            let list = match t.next().unwrap() {
                "b" => &mut b,
                "e" => &mut e,
                _ => panic!(),
            };
            let i = t.next().unwrap().parse::<u32>().unwrap();
            let y = t.next().unwrap().parse::<J>().unwrap();
            assert!(y.abs() <= 200000000 * den && t.next().is_none());
            if i < NS || (210000000..220000000).contains(&i) || i >= 300000000 {
                assert!(list.insert(i, y).is_none());
            } else {
                assert!((654907..1964721).contains(&i) || (220000000..222000000).contains(&i));
            }
        }
        println!("denominator {den} concrete H {} E {}", b.len(), e.len());
        Self { den, b, e }
    }
    fn high(&self, i: u32) -> J {
        self.b.get(&i).copied().unwrap_or(0)
    }
    fn exterior(&self, i: u32) -> J {
        self.e.get(&i).copied().unwrap_or(0)
    }
    fn validate(&self, a: &Atlas, p: &Plan) {
        let mut set = std::collections::HashSet::new();
        for (&key, &id) in &p.u {
            let [i, j, g, b] = key;
            let sig = if g < 48 { 1 - b } else { b };
            let rev = [j, i, a.ch.inv[g as usize] as u32, sig];
            assert_eq!(p.u[&rev], id);
            set.insert(id);
        }
        for row in [&self.b, &self.e] {
            for &k in row.keys() {
                let j = if k < NS {
                    k
                } else if (210000000..220000000).contains(&k) {
                    let v = (k - 210000000) / 2;
                    let t = if k % 2 == 0 {
                        a.slots[v as usize].prev
                    } else {
                        v
                    };
                    assert!(a.slots[t as usize].e[2] != BL);
                    v
                } else if k < 400000000 {
                    assert!(set.contains(&k), "bad issued {k}");
                    continue;
                } else {
                    continue;
                };
                assert!(a.slots_on[j as usize]);
            }
        }
        let mut side = vec![0; 2 * NS as usize];
        for (j, v) in side.iter_mut().enumerate() {
            *v = 0.max(2 * self.high(210000000 + j as u32));
        }
        for (&[i, _, _, b], &id) in &p.u {
            let s = a.slots[i as usize];
            let k = if b == 1 { 2 * s.next } else { 2 * s.prev + 1 } as usize;
            side[k] = side[k].max(self.high(id));
        }
        let mut mx = (0, 0);
        for (j, d) in side.chunks_exact(2).enumerate() {
            let s = 2 * self.high(j as u32) + d[0] + d[1];
            mx = mx.max((s, j));
        }
        println!(
            "high doubled slot maximum {mx:?} cap {}",
            2 * J::from(LIMIT) * self.den
        );
        // The bound above is diagnostic only. Every actual charge is
        // taken in the exact cyclic maximization below.
    }
}

use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
const Z0: usize = 58_000_000;
const SZ: usize = Z0 + 2 * NS as usize;
const CAP: I = 8500000;
const NONE: usize = usize::MAX;
fn val_arm(
    a: &Atlas,
    plan: &Plan,
    ts: &[Stage],
    c: &Test,
    p: &Prices,
    table: &[[i64; 5]],
) -> (J, usize, usize) {
    let n = ts.len();
    let root = (0..n).min_by_key(|&i| ts[i].l.len()).unwrap();
    let width = ts[root].l.len();
    let mut best = -BIG;
    let cost = ts
        .iter()
        .enumerate()
        .map(|(m, t)| {
            let lookup = |offset: usize, slot: u32, g: u32| {
                if slot == NS {
                    return Some(0);
                }
                plan.adj[c.start + offset]
                    .iter()
                    .filter(|r| r.to < NS)
                    .position(|r| r.to == slot && a.ch.inv[r.g as usize] as u32 == g)
                    .map(|index| index + 1)
            };
            let mut local = HashMap::<(usize, usize), J>::new();
            if let Some(raw) = a.goal.jgrant.get(&(c.id, m)) {
                assert_ne!(a.slots[c.start + m].e[2], BL);
                for &[l, g, r, h, key] in raw {
                    if let (Some(i), Some(j)) = (lookup(m, l, g), lookup((m + 1) % n, r, h)) {
                        assert!((i, j) != (0, 0));
                        assert!(local.insert((i, j), p.high(key)).is_none());
                    }
                }
            }
            if c.id == 287521 && m + 1 == n {
                if let Some(j) = lookup(0, 461, 6) {
                    *local.entry((0, j)).or_default() -= p.high(720000461);
                }
            }
            let bump = |i, j| {
                if local.is_empty() {
                    0
                } else {
                    local.get(&(i, j)).copied().unwrap_or(0)
                }
            };
            let mut v = vec![];
            for &(i, j, k) in &t.s {
                let x = t.extra.get(&(i, j)).map_or(0, |&q| p.high(q));
                v.push((i, j, x + p.den * J::from(k) + bump(i, j)));
            }
            for &(i, j, k, u) in &t.over {
                let transfer = t.trade.get(&(i, j)).map_or(0, |&q| {
                    p.high(q & 0x7fffffff) * if q >= 1u32 << 31 { -1 } else { 1 }
                });
                v.push((i, j, p.high(u) + transfer + p.den * J::from(k) + bump(i, j)));
            }
            v
        })
        .collect::<Vec<_>>();
    let mut qq = vec![Vec::new(); n];
    let mut used = 0;
    // A charge is allowed only on a low spoke between two non-low spokes.
    for &[owner, idx, low, chart, amount] in table {
        let i = idx as usize;
        assert!(i < n);
        assert_eq!(owner as usize, c.id);
        assert!(amount > 0);
        let t = c.start + i;
        assert_eq!(a.slots[t].e[2], BL);
        assert_eq!(a.slots[c.start + (i + n - 1) % n].e[2], BL);
        let dest = plan.adj[t]
            .iter()
            .filter(|r| r.to < NS)
            .position(|r| i64::from(r.to) == low && i64::from(a.ch.inv[r.g as usize]) == chart)
            .unwrap()
            + 1;
        if qq[i].is_empty() {
            qq[i] = vec![0i128; ts[i].l.len()];
        }
        assert_eq!(qq[i][dest], 0);
        qq[i][dest] = i128::from(amount);
        used += 1;
    }
    assert_eq!(used, table.len());
    let direct = |i: usize, j: usize| {
        if j == 0 {
            p.den
                * J::from(CREDIT)
                * (J::from(c.pays[i]) - J::from(RECIPIENTS.contains(&(c.id, i))))
        } else {
            let label = ts[i].owned[j];
            p.den * J::from(TARGET)
                + if label == 0 {
                    0
                } else {
                    p.high(label - 1) + p.high(710000000 + label - 1)
                        - p.high(740000000 + label - 1)
                }
        }
    };
    if used == 0 {
        for initial in 0..width {
            let mut dp = vec![-BIG; width];
            dp[initial] = 0;
            for h in 0..n {
                let i = (root + h) % n;
                let t = &ts[i];
                assert_eq!(dp.len(), t.owned.len());
                for (j, x) in dp.iter_mut().enumerate() {
                    if *x != -BIG {
                        *x += direct(i, j);
                    }
                }
                let mut next = vec![-BIG; t.r.len()];
                if t.mark {
                    let m = (1..dp.len())
                        .filter(|&j| dp[j] != -BIG)
                        .map(|j| dp[j] + J::from(t.l[j] + 547) * p.den)
                        .max();
                    if let Some(z) = m {
                        for (j, y) in next.iter_mut().enumerate().skip(1) {
                            *y = z + p.den * J::from(t.r[j]);
                        }
                    }
                }
                for &(l, r, fare) in &cost[i] {
                    if dp[l] != -BIG {
                        next[r] = next[r].max(dp[l] + fare);
                    }
                }
                dp = next;
            }
            best = best.max(dp[initial]);
        }
    } else {
        for initial in 0..width {
            for start in 0..2 {
                let mut dp = vec![[-BIG; 2]; width];
                dp[initial][start] = 0;
                for h in 0..n {
                    let i = (root + h) % n;
                    let t = &ts[i];
                    assert_eq!(dp.len(), t.owned.len());
                    for (j, x) in dp.iter_mut().enumerate() {
                        let extra = direct(i, j);
                        for v in x.iter_mut() {
                            if *v != -BIG {
                                *v += extra;
                            }
                        }
                    }
                    let mut next = vec![[-BIG; 2]; t.r.len()];
                    if t.mark {
                        let m = (1..dp.len())
                            .map(|j| (dp[j][0].max(dp[j][1]), j))
                            .filter(|&(z, _)| z != -BIG)
                            .map(|(z, j)| z + J::from(t.l[j] + 547) * p.den)
                            .max();
                        if let Some(z) = m {
                            for (j, y) in next.iter_mut().enumerate().skip(1) {
                                y[0] = z + p.den * J::from(t.r[j]);
                            }
                        }
                    }
                    for &(l, r, fare) in &cost[i] {
                        let charge = if r == 0 && !qq[i].is_empty() {
                            qq[i][l]
                        } else {
                            0
                        };
                        let both = dp[l][0].max(if dp[l][1] == -BIG {
                            -BIG
                        } else {
                            dp[l][1] + charge
                        });
                        if both != -BIG {
                            let slot = &mut next[r][usize::from(l == 0)];
                            *slot = (*slot).max(both + fare);
                        }
                    }
                    dp = next;
                }
                best = best.max(dp[initial][start]);
            }
        }
    }
    assert!(best > -BIG);
    let reserve = (J::from(c.budget) - J::from(TARGET) * J::from(U)) * p.den - best * J::from(U);
    (reserve, width, used)
}

fn exterior(a: &Atlas, p: &Plan, price: &Prices, path: &str) {
    let bytes = std::fs::read(format!("{path}/ee85.bin")).unwrap();
    let tape = bytes
        .chunks_exact(4)
        .map(|v| i32::from_le_bytes(v.try_into().unwrap()))
        .collect::<Vec<_>>();
    assert_eq!(tape.len(), SZ);
    let record = std::fs::read(format!("{path}/e37single.bin")).unwrap();
    let earn = record
        .chunks_exact(4)
        .map(|v| J::from(i32::from_le_bytes(v.try_into().unwrap())) * price.den)
        .collect::<Vec<_>>();
    assert_eq!(earn.len(), 2 * NS as usize);
    let k = 34969000 * price.den;
    let bonus = |v: u32| {
        if a.slots_on[v as usize] {
            price.exterior(v) - 1657500 * price.den
        } else {
            0
        }
    };
    let n = NS as usize;
    let mut direct = Vec::new();
    let mut start = Vec::new();
    for j in 0..n {
        let slot = a.slots[j];
        for side in 0..2 {
            let i = if side == 0 { slot.prev as usize } else { j };
            let val = if a.slots[i].e[2] == BL {
                k
            } else {
                let z = if a.slots_on[j] {
                    price.exterior(210000000 + 2 * j as u32 + side)
                } else {
                    price.den * J::from(tape[Z0 + 2 * j + side as usize])
                };
                2 * (price.den * J::from(103 + p.x[i].max(0)) + z + earn[2 * j + side as usize]) - k
            };
            start.push(val + bonus(j as u32));
            direct.push(vec![]);
        }
    }
    let mut count = 0;
    for i in 0..n {
        let left = a.slots[i];
        for &contact in &p.adj[i] {
            let j = contact.to;
            if j >= NS {
                continue;
            }
            let right = a.slots[j as usize];
            for b in [false, true] {
                if left.e[if b { 2 } else { 0 }] == BL {
                    continue;
                }
                let r = b == (contact.g >= 48);
                let u = if b { left.next } else { left.prev };
                let v = if r { right.next } else { right.prev };
                let first = 2 * u + u32::from(!b);
                let second = 2 * v + u32::from(!r);
                let t = if b { i } else { left.prev as usize };
                let z = if r { j as usize } else { right.prev as usize };
                let x = |j: usize, after: bool| {
                    if after {
                        p.corner(j as u32, contact.z, 0)
                    } else {
                        p.corner(j as u32, 0, contact.z)
                    }
                };
                let y = x(t, b) + x(z, r) + p.shift(if b { contact.z } else { -contact.z });
                let mut val = 2 * J::from(y.max(0) + 103) * price.den + bonus(u) + bonus(v) - 2 * k;
                if a.slots_on[i] && a.slots_on[j as usize] {
                    val +=
                        2 * price.exterior(p.u[&[i as u32, j, u32::from(contact.g), u32::from(b)]]);
                } else {
                    let t = p.raw_id[contact.z.unsigned_abs() as usize] as usize;
                    let key = (t & !1) + usize::from(t % 2 == 0 && (contact.z < 0) == b);
                    let charged = tape[key] - i32::from(a.slots_on[i] != a.slots_on[j as usize]);
                    val += 2 * price.den * J::from(charged);
                }
                val += 2 * (earn[first as usize] + earn[second as usize]);
                direct[first as usize].push((second ^ 1, val));
                count += 1;
            }
        }
    }
    println!("exterior directed tests {count}");
    for step in 1..=2000 {
        let mut changed = 0;
        for (i, row) in direct.iter().enumerate() {
            let mut value = start[i];
            for &(j, w) in row {
                value = value.max(start[j as usize] + w);
            }
            if value > start[i] {
                start[i] = value;
                changed += 1;
            }
        }
        if step <= 10 || changed == 0 {
            println!("exterior pass {step} raised {changed}");
        }
        if changed == 0 {
            break;
        }
        assert!(step < 2000);
    }
    let mut top = [(-BIG, 0usize); 3];
    for i in 0..n {
        let e = a.slots[i].e;
        let j = usize::from(e[0] == BL) + usize::from(e[2] == BL);
        top[j] = top[j].max((start[2 * i] + start[2 * i + 1], i));
    }
    println!("exterior maxima {top:?} bound {}", 2 * k);
    for (m, _) in top {
        assert!(m <= 2 * k);
    }
}

fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    let mut b = vec![false; NS as usize + 1];
    for l in lines(&args[1], "active.direct") {
        let i = l.parse::<usize>().unwrap();
        assert!(!b[i + 1]);
        b[i + 1] = true;
    }
    PAY.set(b.into_boxed_slice()).unwrap();
    let price = Prices::read(&format!("{}/duty.txt", &args[1]));

    for (&k, &v) in &price.b {
        if k >= 740000000 {
            assert!(v >= 0 && v <= (32000000 * price.den));
        } else if k >= 730000000 {
            assert!(v >= 0 && v <= 60000000 * price.den);
        } else if k == 720000461 {
            assert!(v >= 0 && v <= 10000000 * price.den);
        } else if k >= 710000000 {
            assert!(
                direct(k + 1 - 710000000)
                    && v >= -120000000 * price.den
                    && v <= 60000000 * price.den
            );
        } else if k >= 700000000 {
            assert!(v >= 0 && v <= 32000000 * price.den);
        } else if k >= 400000000 {
            assert!(v.abs() <= 150000000 * price.den);
        }
    }
    initqr();
    let a = Atlas::new(&args[1]);
    let p = Plan::new(&args[1], &a);
    price.validate(&a, &p);
    exterior(&a, &p, &price, &args[1]);
    let file = std::fs::read(format!("{}/oePW7.bin", &args[1])).unwrap();
    let mut bonus = file
        .chunks_exact(4)
        .map(|b| i32::from_le_bytes(b.try_into().unwrap()) as I)
        .collect::<Vec<_>>();
    assert_eq!(bonus.len(), SZ);
    assert!(bonus.iter().all(|&y| (0..=CAP).contains(&y)));

    let mut pass = 0;
    let selected = lines(&args[1], "plus.list")
        .map(|l| l.parse::<usize>().unwrap())
        .collect::<std::collections::HashSet<_>>();
    assert_eq!(selected.len(), 14004);
    for (id, r) in a.rows.iter().take(104290).enumerate() {
        for _ in 0..r.data.len() / 2 {
            if !selected.contains(&id) {
                for t in 2 * pass..2 * pass + 2 {
                    if !a.goal.di.contains(&(600000000 + t as u32)) {
                        bonus[Z0 + t] = 0;
                    }
                }
            }
            pass += 1;
        }
    }
    assert_eq!(pass, NS as usize);
    let mut qqset = lines(&args[1], "qq.txt");
    assert_eq!(qqset.next().unwrap().parse::<J>().unwrap(), price.den);
    let mut rawq = qqset.map(|l| parse::<5>(&l)).collect::<Vec<_>>();
    rawq.sort_unstable();
    println!("QQ occurrences {}", rawq.len());
    assert!(rawq.iter().all(|r| (0..542030).contains(&r[0])));
    let mut report = vec![];
    // First collect the marked lower bounds over the distinguished rows.
    // The second sweep reads these immutable minima for all other rows.
    for distinguished in [true, false] {
        let pos = AtomicUsize::new(0);
        let results = std::thread::scope(|s| {
            let run = || {
                let mut out = vec![];
                loop {
                    let id = pos.fetch_add(1, Relaxed);
                    if id >= a.tests.len() {
                        break;
                    }
                    let t = &a.tests[id];
                    if a.goal.sharp.contains(&t.id) != distinguished {
                        continue;
                    }
                    let mut steps = p.check_ring(TARGET, &a, t);
                    for h in &mut steps {
                        for (k, &z) in h.issue.iter().enumerate() {
                            if z != NONE {
                                h.s[k].2 += bonus[z];
                            }
                        }
                    }
                    for ii in 0..steps.len() {
                        let right = steps[(ii + 1) % steps.len()].owned.clone();
                        let h = &mut steps[ii];
                        for (l, r, v, id) in &mut h.over {
                            if *id < 500000000 && !(h.owned[*l] != 0 && right[*r] != 0) {
                                *v += bonus[(*id - 400000000) as usize];
                            }
                            if *id >= 600000000 && !a.slots_on[((*id - 600000000) / 2) as usize] {
                                *v += bonus[Z0 + (*id - 600000000) as usize];
                            }
                        }
                        if !h.over.is_empty() && !h.issue.is_empty() {
                            let chosen = h
                                .over
                                .iter()
                                .map(|&(l, r, _, _)| (l, r))
                                .collect::<std::collections::HashSet<_>>();
                            h.s.retain(|&(l, r, _)| !chosen.contains(&(l, r)));
                        }
                    }
                    let qq = &rawq[rawq.partition_point(|r| r[0] < t.id as i64)
                        ..rawq.partition_point(|r| r[0] <= t.id as i64)];
                    let (left, width, used) = val_arm(&a, &p, &steps, t, &price, qq);
                    if left < 0 {
                        println!("negative H{} {left} {width} {used}", t.id);
                    }
                    out.push((left, t.id, width));
                }
                out
            };
            let jobs = (0..22).map(|_| s.spawn(run)).collect::<Vec<_>>();
            let mut out = vec![];
            for j in jobs {
                out.extend(j.join().unwrap());
            }
            out
        });
        report.extend(results);
    }
    assert_eq!(report.len(), 542030);
    // Record the exact balance of every row, before sorting by balance.
    // The optional reverse-direction verifier checks this entire file.
    report.sort_unstable_by_key(|v| v.1);
    {
        let mut w = BufWriter::new(File::create(format!("{}/high.tsv", args[1])).unwrap());
        writeln!(w, "row\twidth\tqq\tbalance_numerator").unwrap();
        for (h, &(balance, row, width)) in report.iter().enumerate() {
            assert_eq!(h, row);
            assert!(balance >= 0, "deficit at high row {row}");
            let qq = rawq.partition_point(|r| r[0] <= row as i64)
                - rawq.partition_point(|r| r[0] < row as i64);
            writeln!(w, "{row}\t{width}\t{qq}\t{balance}").unwrap();
        }
        w.flush().unwrap();
    }
    report.sort_unstable();
    println!(
        "{} tests {} negative {} near high maxwidth {}",
        report.len(),
        report.iter().filter(|v| v.0 < 0).count(),
        report
            .iter()
            .filter(|v| v.0 < price.den * J::from(U))
            .count(),
        report.iter().map(|v| v.2).max().unwrap()
    );
    println!(
        "worst {:?} ppb {:.12}",
        &report[..report.len().min(12)],
        report[0].0 as f64 / price.den as f64 / U as f64
    );
    use std::io::{BufWriter, Write};
    let mut w = BufWriter::new(File::create(format!("{}/q139.he", args[1])).unwrap());
    let query = QR.get().unwrap();
    for x in &query.0 {
        w.write_all(&x.load(Relaxed).to_le_bytes()).unwrap();
    }
    w.flush().unwrap();
    let mut w = BufWriter::new(File::create(format!("{}/q139.hh", args[1])).unwrap());
    assert_eq!(p.marked.len(), 6908629);
    for &r in &p.marked {
        for x in [2 * r, 2 * r + 1] {
            w.write_all(&query.1[x].load(Relaxed).to_le_bytes())
                .unwrap();
        }
    }
    w.flush().unwrap();
    assert!(report[0].0 >= 0);
    println!("PASS");
}
