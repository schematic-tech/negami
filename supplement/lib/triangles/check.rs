//! All-low triangles. The atlas follows owner-low-rings-curvature.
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
struct Atlas {
    ch: Charts,
    rows: Vec<Owner>,
    slots: Vec<Slot>,
}
impl Atlas {
    fn new(dir: &str) -> Self {
        let ch = Charts::new();
        let mut rows = vec![];
        let mut slots = vec![];
        for l in lines(dir, "below") {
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
        assert_eq!((rows.len(), slots.len()), (104290, 654907));
        Self { ch, rows, slots }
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
        for (i, a) in self.slots.iter().enumerate() {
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
struct Plan {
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
        assert_eq!(raw.len() - 1, 28997078);
        let old = ledger::evaluate(dir, &a.rows, &raw, 12);
        let x = lines(dir, "slots.txt")
            .map(|l| parse::<2>(&l)[0])
            .collect::<Vec<_>>();
        assert_eq!(x.len(), a.slots.len());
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
        let mut physical = 0usize;
        let mut tags = 0;
        for (k, &[i, j, bits]) in raw.iter().enumerate().skip(1) {
            if old[k][0] == I::MAX {
                continue;
            }
            physical += 1;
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
            if bits & 3 == 3 {
                continue;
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
        assert_eq!(physical, 19354374);
        assert!(keys.is_empty(), "unmatched {}", keys.len());
        for v in &mut adj {
            v.sort_unstable_by_key(|w| (w.to, w.g));
            assert!(v.windows(2).all(|w| (w[0].to, w[0].g) < (w[1].to, w[1].g)));
        }
        println!(
            "physical {physical}, supplied {supplied}, labeled {tags}, overrides {}",
            gamma.len()
        );
        Self {
            adj,
            old,
            x,
            p,
            label,
            gamma,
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
    fn check(&self, a: &Atlas) {
        let mut n = 0u64;
        let mut peak = I::MIN;
        let mut at = [0; 3];
        let mut ties = 0u64;
        let mut least = I::MAX;
        let mut positive = 0u64;
        let mut right = vec![];
        for (i, slot) in a.slots.iter().enumerate() {
            if slot.e[2] == BL {
                continue;
            }
            let ix = i as u32;
            right.clear();
            for c in &self.adj[slot.next as usize] {
                let ce = a.slots[c.to as usize];
                let at_c = if c.g < 48 { c.to } else { ce.prev };
                if at_c < ix {
                    continue;
                }
                let cb = if c.g < 48 { ce.next } else { ce.prev };
                let name = a.ch.act(a.slots[cb as usize].e, c.g);
                right.push((name, c.g, cb, at_c, -c.z));
            }
            right.sort_unstable();
            for b in &self.adj[i] {
                let be = a.slots[b.to as usize];
                let at_b = if b.g < 48 { be.prev } else { b.to };
                if at_b < ix {
                    continue;
                }
                let bc = if b.g < 48 { be.prev } else { be.next };
                let key = x(a.ch.act(a.slots[bc as usize].e, b.g));
                let begin = right.partition_point(|v| v.0 < key);
                for &(name, cg, cb, at_c, w) in &right[begin..] {
                    if name != key {
                        break;
                    }
                    let rel = a.ch.comp[a.ch.inv[b.g as usize] as usize][cg as usize];
                    let links = &self.adj[bc as usize];
                    let Ok(k) = links.binary_search_by_key(&(cb, rel), |q| (q.to, q.g)) else {
                        continue;
                    };
                    let v = b.z;
                    let y = if b.g < 48 { links[k].z } else { -links[k].z };
                    let mut cost = self.corner(ix, v, w)
                        + if b.g < 48 {
                            self.corner(at_b, y, v)
                        } else {
                            self.corner(at_b, v, y)
                        }
                        + if cg < 48 {
                            self.corner(at_c, w, y)
                        } else {
                            self.corner(at_c, y, w)
                        };
                    let mut residual = 0;
                    for z in [v, y, w] {
                        let e = z.unsigned_abs() as usize;
                        residual -= self.old[e][usize::from(z < 0)];
                        cost += self.p[e] * I::from(z.signum());
                    }
                    assert!(residual >= 0);
                    least = least.min(residual);
                    let excess = U * cost - residual;
                    if excess > peak {
                        peak = excess;
                        at = [ix, at_b, at_c];
                        ties = 0;
                    }
                    ties += u64::from(excess == peak);
                    n += 1;
                    positive += u64::from(excess > 0);
                }
            }
        }
        println!(
            "triangles {n}, least residual {least}, positive {positive}, peak {peak} at {at:?}, attaining {ties}, allowed {}",
            30 * U
        );
        assert!(peak <= 30 * U);
    }
}
fn main() {
    let dir = &std::env::args().nth(1).unwrap();
    let a = Atlas::new(dir);
    let p = Plan::new(dir, &a);
    p.check(&a);
}
