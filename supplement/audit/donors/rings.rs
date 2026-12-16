//! Independent high fan maximization. All recurrence entries use denominator D.
#![allow(dead_code)]
#[path = "../../lib/turns/support.rs"]
mod support;
use support::{Dict, N};
include!(
    "../../lib/rings/ring.rs"
);
use std::collections::{HashMap, HashSet};
type I = i64;
const D: I = 28_800_000;
const U: I = 2_395_008;
const RATE: I = 2_060_000;
const LOW: usize = 654907;
const NLOW: usize = 104290;
const NHIGH: usize = 542030;
const NONE: I = -(1 << 59);
const SPECIAL: usize = 199323;
const GIFTS: [(usize, usize); 4] = [(84037, 4), (84717, 4), (302464, 3), (217109, 3)];
fn part<const K: usize>(s: &str) -> [I; K] {
    let mut it = s.split_ascii_whitespace().map(|q| q.parse().unwrap());
    let a = std::array::from_fn(|_| it.next().unwrap());
    assert!(it.next().is_none());
    a
}
fn list(dir: &str, name: &str) -> String {
    std::fs::read_to_string(format!("{dir}/{name}")).unwrap()
}
#[derive(Clone, Copy)]
struct Low {
    v: u32,
    g: u8,
    fold: bool,
    flip: bool,
    pos: bool,
    raw: u32,
    old: [I; 3],
    price: i32,
    tag: u32,
}
#[derive(Clone, Copy)]
struct Spoke {
    slot: u32,
    chart: u8, // chart of the low row in the high frame
    old: [I; 3],
}
fn special_pair(s: &Sym, a: Port, b: Port) -> [Port; 2] {
    (0..96)
        .map(|g| {
            let t = if g < 48 { [a, b] } else { [b, a] };
            t.map(|v| s.port(v, g))
        })
        .min()
        .unwrap()
}
use std::sync::atomic::{AtomicI32, Ordering::Relaxed};
struct Rules {
    joint: HashMap<(usize, usize), Vec<([usize; 4], I)>>,
    plus: Vec<bool>,
    restricted: Vec<bool>,
    images: HashSet<[Port; 2]>,
    need: Vec<i32>,
    he: Vec<AtomicI32>,
    hh: Vec<AtomicI32>,
    marked: Vec<usize>,

    s: Sym,
    d: Data,
    high: Vec<I>,
    shift: Vec<I>,
    low: Vec<I>,
    core: Vec<bool>,
    tag: HashMap<[u32; 3], I>,
    duty: HashMap<usize, I>,
    common: Vec<i32>,
    p: HashMap<u32, I>,
    w: HashMap<[u32; 3], (usize, I)>,
    i: HashSet<usize>,
    trade: HashMap<[usize; 5], I>,
    qq: HashMap<[usize; 4], I>,
    donors: HashSet<Port>,
    candidates: HashSet<[Port; 2]>,
    opposite: HashMap<Port, Vec<Port>>,
    lh: Vec<Vec<Spoke>>,
    ll: Vec<Vec<Low>>,
}
impl Rules {
    fn read(dir: &str, pay: &str, qqfile: &str, edges: &str) -> Self {
        let s = Sym::new();
        let mut words = vec![];
        let mut shift = vec![];
        for name in ["low.txt", "high.txt"] {
            for line in list(dir, name).lines() {
                let mut v = line.split_ascii_whitespace();
                let sh = v.next().unwrap().parse::<I>().unwrap();
                if name == "high.txt" {
                    shift.push(sh);
                }
                let mut t = String::from("0");
                for val in v.skip(4) {
                    t.push(' ');
                    t.push_str(val);
                }
                words.push(t);
            }
        }
        let d = Data::read(&s, &words);
        drop(words);
        assert_eq!(d.lo[NLOW], LOW);
        assert_eq!(d.p.len(), LOW + 3463089);
        assert_eq!(shift.len(), NHIGH);
        let mut core = vec![false; LOW];
        for t in list(dir, "statall").lines() {
            let j = t.parse::<usize>().unwrap();
            for k in d.lo[j]..d.lo[j] + d.words[j].len() {
                assert!(!core[k]);
                core[k] = true;
            }
        }
        let low = list(dir, "slots.txt")
            .lines()
            .map(|v| part::<2>(v)[0])
            .collect::<Vec<_>>();
        let high = list(dir, "donor.txt")
            .lines()
            .map(|v| part::<1>(v)[0])
            .collect::<Vec<_>>();
        assert_eq!((low.len(), high.len()), (LOW, 3463089));
        let tag = list(dir, "gamma.txt")
            .lines()
            .map(|k| {
                let [i, r, l, v] = part(k);
                ([i as u32, r as u32, l as u32], v)
            })
            .collect();
        let mut duty = HashMap::new();
        let source = std::fs::read_to_string(pay).unwrap();
        let mut lines = source.lines();
        assert_eq!(lines.next().unwrap().parse::<I>().unwrap(), D);
        for l in lines {
            if let Some(t) = l.strip_prefix("b ") {
                let [k, v] = part(t);
                assert!(duty.insert(k as usize, v).is_none());
            }
        }
        let b = |k: usize| duty.get(&k).copied().unwrap_or(0);
        let mut p = HashMap::new();
        let mut w = HashMap::new();
        let mut i = HashSet::new();
        let req = list(dir, "active.req");
        let mut choices = req.lines();
        while let Some(row) = choices.next() {
            let [key, _, _, _, c, mid, f, g] = part(row);
            if key < 500000000 {
                let j = (key - 400000000) as u32;
                assert!(p.insert(j, c).is_none_or(|a| a == c));
            } else if key < 600000000 {
                let rev = part::<8>(choices.next().unwrap());
                assert_eq!(rev[0], key + 100000000);
                assert!(
                    w.insert([mid as u32, f as u32, g as u32], (key as usize, c))
                        .is_none()
                );
            } else {
                i.insert((key - 600000000) as usize);
            }
        }
        let mut trade = HashMap::new();
        for l in list(dir, "active.trade").lines() {
            let [h, t, side, j, g, key] = part(l);
            let v = key.signum() * b(key.unsigned_abs() as usize);
            assert!(
                trade
                    .insert([h, t, side, j, g].map(|x| x as usize), v)
                    .is_none()
            );
        }
        let mut qq = HashMap::new();
        let qqrows = std::fs::read_to_string(qqfile).unwrap();
        let mut qlist = qqrows.lines();
        assert_eq!(qlist.next().unwrap().parse::<I>().unwrap(), D);
        for l in qlist {
            let [h, k, j, g, v] = part(l);
            assert!(v > 0 && qq.insert([h, k, j, g].map(|x| x as usize), v).is_none());
        }
        assert_eq!(trade.len(), 170);
        let common = std::fs::read(format!("{dir}/oePW7.bin"))
            .unwrap()
            .chunks_exact(4)
            .map(|v| i32::from_le_bytes(v.try_into().unwrap()))
            .collect::<Vec<_>>();
        assert_eq!(common.len(), 58000000 + LOW * 2);
        let mut plus = vec![false; LOW];
        for line in list(dir, "plus.list").lines() {
            let k = line.parse::<usize>().unwrap();
            assert!(k < NLOW);
            for p in d.lo[k]..d.lo[k + 1] {
                assert!(!plus[p]);
                plus[p] = true;
            }
        }
        let mut restricted = vec![false; NHIGH];
        for line in list(dir, "q139.allow").lines() {
            let h = line.parse::<usize>().unwrap();
            assert!(!restricted[h]);
            restricted[h] = true;
        }
        let need = std::fs::read(std::env::args().nth(6).unwrap())
            .unwrap()
            .chunks_exact(4)
            .map(|x| i32::from_le_bytes(x.try_into().unwrap()))
            .collect::<Vec<_>>();
        assert_eq!(need.len(), 2 * LOW);
        let mut joint = HashMap::new();
        for text in list(dir, "active.arms").lines() {
            let [key, h, n, l, g, r, j] = part::<7>(text).map(|q| usize::try_from(q).unwrap());
            assert!(
                (730000000..740000000).contains(&key) && h < NHIGH && n < d.words[h + NLOW].len()
            );
            assert!(g < 96 && j < 96 && l <= LOW && r <= LOW && l.min(r) < LOW);
            assert_ne!(d.p[d.lo[NLOW + h] + n][2], Z);
            joint
                .entry((h, n))
                .or_insert_with(Vec::new)
                .push(([l, g, r, j], b(key)));
        }
        let mut donors = HashSet::new();
        for (id, k) in GIFTS {
            for g in 0..96 {
                donors.insert(exch(s.port(d.p[d.lo[NLOW + id] + k], g)));
            }
        }
        let mut candidates = HashSet::new();
        for a in LOW..d.p.len() {
            if d.p[a][2] == Z {
                candidates.insert(special_pair(&s, d.p[a], d.p[d.nx[a][1]]));
            }
        }
        let mut images = HashSet::new();
        for &[a, b] in &candidates {
            for g in 0..96 {
                let mut pair = [s.port(a, g), s.port(b, g)];
                pair.sort_unstable();
                images.insert(pair);
            }
        }
        let z = d.lo[NLOW + SPECIAL];
        let mut opposite = HashMap::<Port, Vec<Port>>::new();
        for g in 0..96 {
            let a = if g < 48 { z + 4 } else { z };
            let v = if g < 48 { z } else { z + 4 };
            opposite
                .entry(s.port(d.p[v], g))
                .or_default()
                .push(s.port(d.p[a], g));
        }
        let mut keys = list(dir, "pairs.txt")
            .lines()
            .map(|r| {
                let [i, j, g, p, t] = part(r);
                (
                    [i as u32, j as u32, g as u32],
                    (i32::try_from(p).unwrap(), u32::try_from(t).unwrap()),
                )
            })
            .collect::<HashMap<_, _>>();
        let mut marked = vec![];
        let mut ll = vec![vec![]; LOW];
        let mut lh = vec![vec![]; high.len()];
        let tape = std::fs::read(edges).unwrap();
        assert_eq!(tape.len(), 155341586 * 40);
        // Capacities first to keep the working set compact.
        let mut degree = vec![0u32; d.p.len()];
        for row in tape.chunks_exact(40) {
            let j = u32::from_le_bytes(row[4..8].try_into().unwrap()) as usize;
            degree[j] += 1;
            if j < LOW {
                degree[u32::from_le_bytes(row[0..4].try_into().unwrap()) as usize] += 1;
            }
        }
        for (k, &m) in degree.iter().enumerate() {
            if k < LOW {
                ll[k].reserve_exact(m as usize)
            } else {
                lh[k - LOW].reserve_exact(m as usize)
            }
        }
        for row in tape.chunks_exact(40) {
            let [u, v, m, raw] = std::array::from_fn(|k| {
                u32::from_le_bytes(row[k * 4..k * 4 + 4].try_into().unwrap())
            });
            let old = std::array::from_fn(|k| {
                I::from_le_bytes(row[16 + 8 * k..24 + 8 * k].try_into().unwrap())
            });
            let g = m / 8;
            let h = s.inv[g as usize] as u8;
            if v as usize >= LOW {
                let mut at = old;
                if h < 48 {
                    at.swap(0, 1);
                }
                lh[v as usize - LOW].push(Spoke {
                    slot: u,
                    chart: h,
                    old: at,
                });
            } else {
                let (price, tag) = keys.remove(&[u, v, g]).unwrap_or_default();
                for s in [0, 1] {
                    if m & (2 >> s) != 0 {
                        marked.push((raw * 2 + s) as usize);
                    }
                }
                let undo = (u, g) != (v, h as u32);
                let e = Low {
                    v,
                    g: g as u8,
                    raw,
                    fold: m & 4 != 0,
                    old,
                    flip: false,
                    pos: undo,
                    price,
                    tag,
                };
                ll[u as usize].push(e);
                if undo {
                    ll[v as usize].push(Low {
                        v: u,
                        g: h,
                        flip: g < 48,
                        pos: false,
                        ..e
                    });
                }
            }
        }
        assert!(keys.is_empty());
        println!(
            "loaded P {} W {} I {} trade {} QQ {} directed LL {} high spokes {} high mark keys {}",
            p.len(),
            w.len(),
            i.len(),
            trade.len(),
            qq.len(),
            ll.iter().map(Vec::len).sum::<usize>(),
            lh.iter().map(Vec::len).sum::<usize>(),
            candidates.len()
        );
        marked.sort_unstable();
        assert_eq!(marked.len(), 6908629);
        let initial = |n: usize| (0..n).map(|_| AtomicI32::new(i32::MAX)).collect::<Vec<_>>();
        Self {
            joint,
            plus,
            restricted,
            images,
            need,
            he: initial(2 * LOW),
            hh: initial(4 * 28997079),
            marked,
            s,
            d,
            high,
            shift,
            low,
            core,
            tag,
            duty,
            common,
            p,
            w,
            i,
            trade,
            qq,
            donors,
            candidates,
            opposite,
            lh,
            ll,
        }
    }
    fn b(&self, key: usize) -> I {
        self.duty.get(&key).copied().unwrap_or_default()
    }
}
#[derive(Clone, Copy)]
struct Arm {
    z: Spoke,
    kind: bool,
    corner: usize,
    other: usize,
    iso: I,
}
impl Arm {
    fn id(&self) -> usize {
        self.z.slot as usize
    }
    fn chart(&self) -> usize {
        self.z.chart as usize
    }
    fn side(&self, e: Low) -> usize {
        usize::from(self.kind == e.flip)
    }
    fn fee(&self, e: Low) -> I {
        if self.side(e) == 0 {
            e.price as I
        } else {
            -(e.price as I)
        }
    }
}
struct Layer {
    // direct debit for initial spoke, signed transitions, optional separable term
    left: Vec<I>,
    right: Vec<I>,
    first: Vec<I>,
    join: Vec<(usize, usize, I)>,
    triple: Vec<I>,
}
impl Rules {
    fn arm(&self, z: Spoke, k: usize) -> Arm {
        let t = z.slot as usize;
        let p = k ^ usize::from(z.chart >= 48);
        let other = self.d.nx[t][p];
        let corner = if p == 0 { other } else { t };
        Arm {
            z,
            kind: p == 0,
            corner,
            other,
            iso: (self.low[corner].max(0) + 1) / 2,
        }
    }
    fn at(&self, t: Arm, idx: u32) -> I {
        if idx == 0 {
            self.low[t.corner]
        } else {
            let [l, r] = if t.kind { [idx, 0] } else { [0, idx] };
            self.tag[&[t.corner as u32, l, r]]
        }
    }
    fn singleton(&self, t: Arm, h: usize, k: usize, side: usize, limit: I) -> I {
        let i = t.id();
        let code = i * 2 + usize::from(!t.kind);
        let mut worth = (t.iso + 103).min(limit);
        if !self.core[i] && (self.plus[i] || self.i.contains(&code)) {
            worth += I::from(self.common[58000000 + code]);
        }
        let mut val = worth * D;
        if self.i.contains(&code) {
            val += self.b(600000000 + code);
            val += self
                .trade
                .get(&[h, k, side, i, t.chart()])
                .copied()
                .unwrap_or(0);
        } else if self.core[i] {
            val += self.b(210000000 + code);
        }
        val
    }
    fn tri(&self, r: &mut Layer, sides: [&[Arm]; 2], h: usize, k: usize, limit: I) {
        r.join.push((0, 0, 103 * D));
        for (side, arms) in sides.iter().enumerate() {
            for (j, &a) in arms.iter().enumerate() {
                let val = self.singleton(a, h, k, side, limit);
                let (l, n) = if side == 0 { (j + 1, 0) } else { (0, j + 1) };
                r.join.push((l, n, val));
            }
        }
        if sides[0].is_empty() || sides[1].is_empty() {
            return;
        }
        let by = sides[1]
            .iter()
            .enumerate()
            .map(|(j, a)| ((a.other, a.chart()), j))
            .collect::<HashMap<_, _>>();
        for (u, &a) in sides[0].iter().enumerate() {
            for &e in &self.ll[a.other] {
                let g = self.s.mul[a.chart()][e.g as usize];
                let Some(&v) = by.get(&(e.v as usize, g)) else {
                    continue;
                };
                let b = sides[1][v];
                let side = a.side(e);
                let y = self.at(a, e.tag) + self.at(b, e.tag) + a.fee(e);
                let slack = -(a.z.old[0] + b.z.old[1] + e.old[side]);
                assert!(slack >= 0);
                let code = e.raw * 2 + if e.fold { 0 } else { side as u32 };
                let pair = self.core[a.id()] && self.core[b.id()];
                let bonus = if pair {
                    0
                } else {
                    I::from(self.common[code as usize])
                };
                let val = if let Some(&floor) = self.p.get(&code) {
                    ((103 + y).max(floor) - slack / U + bonus) * D
                        + self.b(400000000 + code as usize)
                } else {
                    ((103 + y - slack / U).clamp(-30000000, limit) + bonus) * D
                        + if pair {
                            self.b(300000000 + code as usize)
                        } else {
                            0
                        }
                };
                r.join.push((u + 1, v + 1, val));
            }
        }
    }
    fn exit(&self, a: Arm) -> Port {
        exch(self.s.port(self.d.p[a.other], a.chart()))
    }
    fn square(&self, z: &mut Layer, sides: [&[Arm]; 2], h: usize, k: usize, limit: I) {
        let special = h == SPECIAL;
        z.join.push((0, 0, D * (547 + RATE)));
        // Compose the two half-walks at the common opposite corner, including chart.
        let mut both = HashMap::<(usize, usize), Vec<(usize, u32, u32, I, I)>>::new();
        let mut score = vec![NONE; sides[1].len()];
        let mut done = vec![];
        for side in [1, 0] {
            let other = !sides[1 - side].is_empty();
            for (j, &u) in sides[side].iter().enumerate() {
                let is_sharp = self.restricted[h];
                let keyid = 2 * u.id() + usize::from(!u.kind);
                let ceiling = I::from(self.need[keyid]);
                let isolation = 547 + u.iso;
                let mut cost = isolation;
                let mut accesses = Vec::new();
                let mut some = false;
                let slot = self.d.lo[NLOW + h] + k;
                let fixed = exch(self.d.p[if side == 0 { self.d.nx[slot][1] } else { slot }]);

                for &e in &self.ll[u.other] {
                    let x = self.low[u.corner] + u.fee(e);
                    let a = e.v as usize;
                    let middle = if u.kind == (e.g >= 48) {
                        a
                    } else {
                        self.d.nx[a][0]
                    };
                    let key = (middle, self.s.mul[u.chart()][e.g as usize]);
                    let full = RATE + 547 + (x + self.low[middle] + 1).div_euclid(2).max(0);
                    let permitted = (!is_sharp && ceiling >= 9100000) || {
                        let tail = if middle == a { self.d.nx[a][1] } else { middle };
                        let mut pair = [fixed, exch(self.s.port(self.d.p[tail], key.1))];
                        pair.sort_unstable();
                        self.images.contains(&pair)
                    };
                    some |= permitted;
                    cost = cost.max(if permitted || !is_sharp { full } else { RATE });
                    if is_sharp && permitted {
                        let id = 4 * e.raw as usize;
                        if e.fold {
                            accesses.extend(id..id + 4);
                        } else {
                            let v = (u.other, e.g as usize) > (a, self.s.inv[e.g as usize]);
                            accesses.push(id + 2 * u.side(e) + usize::from(v));
                        }
                    }

                    if !other {
                        continue;
                    }
                    let slack = u.z.old[2] + e.old[2] - 2 * (u.z.old[side] + e.old[u.side(e)]);
                    let code = e.raw * 2 + u32::from(e.pos);
                    if side == 1 {
                        both.entry(key).or_default().push((j, code, e.v, x, slack));
                    } else if let Some(right) = both.get(&key) {
                        for &(v, d, t, y, part) in right {
                            assert!(slack + part >= 0);
                            let raw = 547 + x + y + self.low[middle] - (slack + part) / (2 * U);
                            let mut cost = (raw.min(limit) + RATE) * D;
                            assert!((middle == a) ^ (middle == t as usize));
                            let arms = if middle == a { [code, d] } else { [d, code] };
                            if let Some(&(key, c)) = self.w.get(&[middle as u32, arms[0], arms[1]])
                            {
                                cost = cost.max((raw + RATE + c) * D + self.b(key));
                            }
                            if cost > score[v]
                                && (special || cost > (547 + u.iso + sides[1][v].iso) * D)
                            {
                                if score[v] == NONE {
                                    done.push(v);
                                }
                                score[v] = cost;
                            }
                        }
                    }
                }
                let mut maximum = cost.min(limit + RATE);
                if is_sharp {
                    let v = (maximum - RATE).clamp(0, 9100000) as i32;
                    self.he[keyid].fetch_min(v, Relaxed);
                    for id in accesses {
                        self.hh[id].fetch_min(v, Relaxed);
                    }
                } else if !some {
                    maximum = maximum.min(isolation.max(RATE + ceiling));
                }
                let price = maximum * D;

                if side == 0 {
                    z.join.push((j + 1, 0, price));
                    for v in done.drain(..) {
                        z.join.push((j + 1, v + 1, score[v]));
                        score[v] = NONE;
                    }
                } else {
                    z.join.push((0, j + 1, price));
                }
            }
        }
        if special {
            let t = self.d.lo[NLOW + h];
            let home = [1, 4]
                .map(|j| special_pair(&self.s, self.d.p[t + j], self.d.p[self.d.nx[t + j][1]]));
            for (i, &a) in sides[0].iter().enumerate() {
                let reach = self.exit(a);
                for (j, &b) in sides[1].iter().enumerate() {
                    let target = special_pair(&self.s, self.exit(b), reach);
                    let gift = if k == 4 && !home.contains(&target) {
                        1300000
                    } else {
                        0
                    };
                    let extra = if self.candidates.contains(&target) {
                        (a.iso + b.iso - gift).max(0)
                    } else {
                        0
                    };
                    z.join.push((i + 1, j + 1, (547 + extra) * D));
                }
            }
        } else {
            z.left = sides[0].iter().map(|v| (547 + v.iso) * D).collect();
            z.right = sides[1].iter().map(|v| v.iso * D).collect();
            for (i, &a) in sides[0].iter().enumerate() {
                let Some(maybe) = self.opposite.get(&self.exit(a)) else {
                    continue;
                };
                for (j, &b) in sides[1].iter().enumerate() {
                    if maybe.contains(&self.exit(b)) {
                        let val = 547 + a.iso + b.iso + 1300000;
                        assert!(val <= limit);
                        z.join.push((i + 1, j + 1, val * D));
                    }
                }
            }
        }
    }
    fn turn(&self, h: usize, k: usize, count: &mut usize) -> Layer {
        let start = self.d.lo[NLOW + h];
        let i = start + k;
        let s = [i, self.d.nx[i][1]];
        let hands = std::array::from_fn::<_, 2, _>(|j| {
            self.lh[s[j] - LOW]
                .iter()
                .map(|&x| self.arm(x, j))
                .collect::<Vec<_>>()
        });
        let sides = [hands[0].as_slice(), hands[1].as_slice()];
        let net = I::from(self.donors.contains(&self.d.p[i])) - I::from(GIFTS.contains(&(h, k)));
        let mut first = vec![D * 2200000 * net];
        let mut triple = Vec::new();
        for (j, t) in sides[0].iter().enumerate() {
            let low = t.id();
            first.push(
                RATE * D
                    + if self.core[low] {
                        self.b(low) + self.b(710000000 + low) - self.b(740000000 + low)
                    } else {
                        0
                    },
            );
            if let Some(&charge) = self.qq.get(&[h, k, low, self.s.inv[t.chart()]]) {
                assert!(self.d.p[i][0] == Z && self.d.p[i][2] == Z);
                if triple.is_empty() {
                    triple.resize(sides[0].len() + 1, 0);
                }
                assert_eq!(triple[j + 1], 0);
                triple[j + 1] = charge;
                *count += 1;
            }
        }
        let mut layer = Layer {
            left: vec![],
            right: vec![],
            join: vec![],
            first,
            triple,
        };
        if self.d.p[i][2] == Z {
            self.square(&mut layer, sides, h, k, self.high[i - LOW]);
        } else {
            self.tri(&mut layer, sides, h, k, self.high[i - LOW]);
        }
        if self.joint.contains_key(&(h, k)) || h == 287521 && k + 1 == self.d.words[NLOW + h].len()
        {
            assert_ne!(self.d.p[i][2], Z);
            let look = |side: usize, j: usize, g: usize| {
                if j == LOW {
                    Some(0)
                } else {
                    sides[side]
                        .iter()
                        .position(|s| s.id() == j && self.s.inv[s.chart()] == g)
                        .map(|j| j + 1)
                }
            };
            let mut changed = HashMap::new();
            for &([l, g, r, u], amount) in self.joint.get(&(h, k)).into_iter().flatten() {
                if let (Some(a), Some(b)) = (look(0, l, g), look(1, r, u)) {
                    assert!(changed.insert((a, b), amount).is_none());
                }
            }
            if h == 287521 && k + 1 == self.d.words[NLOW + h].len() {
                if let Some(r) = look(1, 461, 6) {
                    *changed.entry((0, r)).or_default() -= self.b(720000461);
                }
            }
            for (a, b, v) in &mut layer.join {
                if let Some(&c) = changed.get(&(*a, *b)) {
                    *v += c;
                }
            }
        }
        layer
    }
    fn search(&self, h: usize) -> (i128, usize, usize) {
        let orig = NLOW + h;
        let n = self.d.words[orig].len();
        let mut count = 0;
        let stage = (0..n)
            .map(|i| self.turn(h, i, &mut count))
            .collect::<Vec<_>>();
        let u = (0..n).min_by_key(|&i| stage[i].first.len()).unwrap();
        let width = stage[u].first.len();
        let mut peak = NONE;
        let stride = |j: usize| if stage[j].triple.is_empty() { 1 } else { 2 };
        // At a QQ-sensitive spoke remember whether the immediately preceding
        // spoke is a wildcard. Else the two possible histories can merge.
        for start in 0..width * stride(u) {
            let mut dp = vec![NONE; width * stride(u)];
            dp[start] = 0;
            for i in 0..n {
                let k = (u + i) % n;
                let nxt = (k + 1) % n;
                let t = &stage[k];
                let at = stride(k);
                let z = stride(nxt);
                let mut after = vec![NONE; z * stage[nxt].first.len()];
                let mut plain = NONE;
                for (v, d) in dp.chunks_exact_mut(at).enumerate() {
                    for j in &mut *d {
                        if *j != NONE {
                            *j += t.first[v];
                        }
                    }
                    if v > 0 && !t.left.is_empty() {
                        let val = *d.iter().max().unwrap();
                        if val != NONE {
                            plain = plain.max(val + t.left[v - 1]);
                        }
                    }
                }
                if plain != NONE {
                    for (v, &s) in t.right.iter().enumerate() {
                        after[(v + 1) * z] = plain + s;
                    }
                }
                for &(a, b, f) in &t.join {
                    let mut v = dp[at * a];
                    if at == 2 && dp[at * a + 1] != NONE {
                        v = v.max(dp[at * a + 1] + if b == 0 { t.triple[a] } else { 0 });
                    }
                    if v != NONE {
                        let d = z * b + usize::from(z == 2 && a == 0);
                        after[d] = after[d].max(v + f);
                    }
                }
                dp = after;
            }
            peak = peak.max(dp[start]);
        }
        assert!(peak != NONE);
        let marks = self.d.words[orig].iter().filter(|t| t[1] == Z).count();
        let c = 12 - (2 * n + marks) as I;
        let slack = i128::from(self.shift[h] + 209000 * U * c) * i128::from(D)
            - i128::from(peak) * i128::from(U);
        (slack, width, count)
    }
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    let rules = Rules::read(&args[1], &args[2], &args[3], &args[4]);
    let cursor = std::sync::atomic::AtomicUsize::new(0);
    let mut out = vec![];
    std::thread::scope(|threads| {
        let mut workers = vec![];
        for _ in 0..20 {
            workers.push(threads.spawn(|| {
                let mut batch = vec![];
                loop {
                    let h = cursor.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if h >= NHIGH {
                        break;
                    }
                    let (a, d, q) = rules.search(h);
                    batch.push((a, h, d, q));
                }
                batch
            }));
        }
        for job in workers {
            out.extend(job.join().unwrap());
        }
    });
    assert_eq!(out.len(), NHIGH);
    out.sort_unstable();
    let qq = out.iter().map(|k| k.3).sum::<usize>();
    let width = out.iter().map(|k| k.2).max().unwrap();
    let close = out.partition_point(|r| r.0 < i128::from(U) * i128::from(D));
    println!(
        "high {} charged QQ {qq} widest minimum {width} within one unit {close}",
        out.len()
    );
    for &(m, h, w, n) in out.iter().take(12) {
        println!("H {h} slack {m} width {w} QQ {n}");
    }
    let hm = rules.he.iter().map(|x| x.load(Relaxed)).collect::<Vec<_>>();
    let mut hv = vec![];
    for &id in &rules.marked {
        for j in [2 * id, 2 * id + 1] {
            hv.push(rules.hh[j].load(Relaxed));
        }
    }
    let h2 = std::fs::read(&args[5])
        .unwrap()
        .chunks_exact(4)
        .map(|b| i32::from_le_bytes(b.try_into().unwrap()))
        .collect::<Vec<_>>();
    for (name, got, want) in [("one", &hm, &rules.need), ("both", &hv, &h2)] {
        assert_eq!(got.len(), want.len());
        let mut count = 0;
        for (i, (&g, &w)) in got.iter().zip(want).enumerate() {
            if g != w {
                if count < 10 {
                    println!("diff {name} {i} {g} {w}");
                }
                count += 1;
            }
        }
        println!("query {name} {} differences {count}", got.len());
        assert_eq!(count, 0);
    }
    println!("negative {}", out.partition_point(|r| r.0 < 0));
    assert_eq!(qq, rules.qq.len());
    assert!(out[0].0 >= 0);
    println!("PASS");
}
