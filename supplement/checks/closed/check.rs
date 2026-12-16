//! Verify owners and all short closed low faces on the full D4 roster.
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
        out[1..].sort_unstable();
        assert!(out[1..].windows(2).all(|z| z[0] < z[1]));
        println!("raw paired contacts {}", out.len() - 1);
        out
    }
}

type U = usize;
#[derive(Clone, Copy)]
struct Rel {
    slot: u32,
    g: u8,
    z: i32,
}
fn pair_code(i: u32, j: u32, g: u8) -> u64 {
    ((i as u64) << 28) | ((j as u64) << 8) | g as u64
}

const UNIT: i128 = 2395008;
const DEN: i128 = 179625600000;
const RAD: i128 = DEN / UNIT;
fn read(path: &str) -> impl Iterator<Item = String> + use<> {
    BufReader::new(File::open(path).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    let a = Atlas::new(&args[1]);
    assert_eq!(a.rows.len(), 104290);
    assert_eq!(a.slots.len(), 654907);
    let mut prices = read(&args[2]);
    assert_eq!(prices.next().unwrap().parse::<i128>().unwrap(), DEN);
    let mut n = 0;
    let mut starts = vec![];
    for r in &a.rows {
        starts.push(n);
        n += r.data.len() / 2;
    }
    assert_eq!(n, 654907);
    let x0 = lines(&args[1], "slots.txt")
        .map(|s| {
            s.split_ascii_whitespace()
                .next()
                .unwrap()
                .parse::<i128>()
                .unwrap()
                * DEN
        })
        .collect::<Vec<_>>();
    assert_eq!(x0.len(), n);
    let mut acc = x0.clone();
    let mut given = vec![false; acc.len()];
    let mut extra = HashMap::<usize, i128>::new();
    for s in prices {
        let mut t = s.split_ascii_whitespace();
        let c = t.next().unwrap();
        let id = t.next().unwrap().parse::<U>().unwrap();
        let v = t.next().unwrap().parse::<i128>().unwrap();
        assert!(t.next().is_none() && v != 0);
        if c == "y" {
            assert!(!given[id]);
            given[id] = true;
            acc[id] += v;
        } else {
            assert_eq!(c, "p");
            assert!(extra.insert(id, v).is_none());
        }
    }
    println!(
        "Owners {} slots {} nonzero y {} p {}",
        a.rows.len(),
        n,
        given.iter().filter(|&&v| v).count(),
        extra.len()
    );
    let mut least = i128::MAX;
    let mut greatest = i128::MIN;
    for (v, r) in a.rows.iter().enumerate() {
        let at = starts[v];
        let d = r.data.len() / 2;
        let m = r.data[1..].iter().step_by(2).filter(|&&k| k == BL).count();
        let c = 12 - (2 * d + m) as i128;
        let score =
            i128::from(r.shift) * RAD + 209000 * c * DEN + acc[at..at + d].iter().sum::<i128>();
        least = least.min(score);
        greatest = greatest.max(score);
        assert!(score >= 0);
    }
    println!("Owner numerator range {least} {greatest}");
    let e = a.edges();
    assert_eq!(e.len(), 28997079);
    let raw = ledger::evaluate(&args[1], &a.rows, &e, 6);
    let mut old = HashMap::<[u32; 3], i128>::new();
    for l in lines(&args[1], "pairs.txt") {
        let [i, j, g, p, _]: [i128; 5] = l
            .split_ascii_whitespace()
            .map(|t| t.parse::<i128>().unwrap())
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();
        assert!(
            old.insert([i as u32, j as u32, g as u32], p * DEN)
                .is_none()
        );
    }
    let mut adj = vec![vec![]; a.slots.len()];
    let mut co = vec![[0i128; 2]];
    let mut physical = 0;
    let mut direct = 0;
    let mut lengths = 0;
    for (k, &[i, j, b]) in e.iter().enumerate().skip(1) {
        if raw[k][0] == I::MAX {
            continue;
        }
        physical += 1;
        let g = (b / 8) as u8;
        let cost = old.remove(&[i, j, g as u32]).unwrap_or(0);
        let h = a.ch.inv[g as U];
        let y = extra.remove(&k).unwrap_or(0);
        let fee = cost + y;
        let id = co.len() as i32;
        adj[i as U].push(Rel { slot: j, g, z: id });
        lengths += 1;
        if (i, g) != (j, h) {
            adj[j as U].push(Rel {
                slot: i,
                g: h,
                z: if g < 48 { -id } else { id },
            });
            lengths += 1;
        }
        if b & 4 != 0 {
            assert_eq!((cost, y), (0, 0));
            direct += 1;
        }
        let values = std::array::from_fn(|s| {
            let l = if s == 0 { i } else { a.slots[i as U].prev } as U;
            let r = if (s == 0) == (g >= 48) {
                j
            } else {
                a.slots[j as U].prev
            } as U;
            assert_eq!(a.slots[l].e[2] == BL, a.slots[r].e[2] == BL);
            if raw[k][2] != 0 {
                assert_eq!(a.slots[l].e[2], BL);
            }
            let f = if s == 0 { fee } else { -fee };
            (2 * i128::from(raw[k][s]) - i128::from(raw[k][2])) * RAD + acc[l] + acc[r] + 2 * f
        });
        if b & 4 != 0 {
            assert_eq!(values[0], values[1]);
        }
        co.push(values);
    }
    println!(
        "Eligible contacts {physical} priced {} directed {lengths} fixed direct {direct}",
        co.len() - 1
    );
    assert_eq!(physical, 19354374);
    assert!(extra.is_empty() && old.is_empty());
    if let Some(root) = args.get(3) {
        use std::io::{BufWriter, Write};
        let make = |name: &str| BufWriter::new(File::create(format!("{root}/{name}")).unwrap());
        let mut f = make("wide.edges");
        for q in std::iter::once(&[104290, 654907, 28997079]).chain(&e) {
            for z in q {
                f.write_all(&z.to_le_bytes()).unwrap();
            }
        }
        let mut h = make("wide.sides");
        let mut r = make("wide.grants");
        for [x, y, z] in &raw {
            h.write_all(&x.to_le_bytes()).unwrap();
            h.write_all(&y.to_le_bytes()).unwrap();
            r.write_all(&z.to_le_bytes()).unwrap();
        }
        for mut file in [f, h, r] {
            file.flush().unwrap();
        }
    }
    drop(e);
    drop(raw);
    drop(old);
    drop(extra);
    let value = |id: i32| co[id.unsigned_abs() as U][usize::from(id < 0)];
    for row in &mut adj {
        row.sort_unstable_by_key(|v| (v.slot, v.g));
    }
    let mut high = [i128::MIN; 2];
    let mut all = 0usize;
    let mut total = 0usize;
    let mut np = 0usize;
    let mut sectors = vec![];
    for (i, t) in a.slots.iter().enumerate() {
        let ix = i as u32;
        let u = t.next;
        let live = &adj[i];
        let tail = &adj[u as usize];
        if t.e[2] == BL {
            np += live.len() * tail.len();
            sectors.push(ix);
            continue;
        }
        if live.is_empty() || tail.is_empty() {
            continue;
        }
        let mut heads = Vec::with_capacity(tail.len());
        for &c in tail {
            let k = a.slots[c.slot as usize];
            let neg = c.g >= 48;
            let ci = if neg { k.prev } else { c.slot };
            if ix > ci {
                continue;
            }
            let r = if neg { k.prev } else { k.next };
            heads.push((a.ch.act(a.slots[r as usize].e, c.g), r, c.g, -c.z));
        }
        heads.sort_unstable();
        let mut choices = vec![];
        for &d in live {
            let j = a.slots[d.slot as usize];
            let neg = d.g >= 48;
            let bi = if neg { d.slot } else { j.prev };
            if ix > bi {
                continue;
            }
            let q = if neg { j.next } else { j.prev };
            let e = x(a.ch.act(a.slots[q as usize].e, d.g));
            let b = heads.partition_point(|z| z.0 < e);
            for &(v, p, g, t) in &heads[b..] {
                if v != e {
                    break;
                }
                let gh = a.ch.comp[a.ch.inv[d.g as usize] as usize][g as usize];
                let list = &adj[q as U];
                let Ok(pos) = list.binary_search_by_key(&(p, gh), |v| (v.slot, v.g)) else {
                    continue;
                };
                let k = list[pos].z;
                let v = if neg { -k } else { k };
                let y = [d.z, t, v];
                all += 1;
                let mut y = y;
                y.sort_unstable();
                choices.push(y);
            }
        }
        choices.sort_unstable();
        choices.dedup();
        total += choices.len();
        for tr in choices {
            high[0] = high[0].max(tr.into_iter().map(value).sum::<i128>());
        }
    }

    println!("triangle visits {all} distinct {total} half-paths {np}");

    let mut paths = (0..1024)
        .map(|_| Vec::<(u64, i32, i32)>::with_capacity(24000))
        .collect::<Vec<_>>();
    for &ix in &sectors {
        let u = a.slots[ix as usize].next;
        for &d in &adj[ix as usize] {
            let j = a.slots[d.slot as usize];
            let neg = d.g >= 48;
            let p = if neg { d.slot } else { j.prev };
            assert_eq!(a.slots[p as usize].e[2], BL);
            for &c in &adj[u as usize] {
                let k = a.slots[c.slot as usize];
                let rev = c.g >= 48;
                let r = if rev { k.prev } else { c.slot };
                assert_eq!(a.slots[r as usize].e[2], BL);
                let gh = a.ch.comp[a.ch.inv[d.g as usize] as usize][c.g as usize];
                let hg = a.ch.inv[gh as usize];
                let f = pair_code(p, r, gh);
                let b = pair_code(r, p, hg);
                let side = if f < b {
                    neg as u64
                } else if f > b {
                    (!rev) as u64
                } else if neg == !rev {
                    neg as u64
                } else {
                    2
                };
                let key = f.min(b);
                let bucket = (key.wrapping_mul(0x9e3779b97f4a7c15) >> 54) as usize;
                paths[bucket].push((key * 4 + side, d.z, -c.z));
            }
        }
    }

    drop(adj);
    let mut quad = vec![];
    let mut bins = vec![];
    let mut walks = 0usize;
    for bucket in &mut paths {
        bucket.sort_unstable();
        bucket.dedup();
        let mut j = 0;
        while j < bucket.len() {
            let i = j;
            let key = bucket[j].0 / 4;
            j += 1;
            while j < bucket.len() && bucket[j].0 / 4 == key {
                j += 1;
            }
            let sym = bucket[i].0 % 4 == 2;
            let p = i + bucket[i..j].partition_point(|z| z.0 % 4 == 0);
            if !sym && (p == i || p == j) {
                continue;
            }
            if sym {
                assert_eq!(bucket[j - 1].0 % 4, 2);
            } else {
                assert_eq!(bucket[j - 1].0 % 4, 1);
            }
            let l = if sym { &bucket[i..j] } else { &bucket[i..p] };
            let r = if sym { l } else { &bucket[p..j] };
            let s = quad.len();
            bins.push((s, s + 2 * l.len(), s + 2 * (l.len() + r.len())));
            for &(_, u, v) in l.iter().chain(r) {
                quad.push(u);
                quad.push(v);
            }
            walks += l.len() * r.len();
        }
        *bucket = vec![];
    }
    println!(
        "quadrangles bins {} half paths {} walks {walks}",
        bins.len(),
        quad.len() / 2
    );

    let peak = |v: &[i32]| {
        v.chunks_exact(2)
            .map(|t| value(t[0]) + value(t[1]))
            .max()
            .unwrap()
    };
    for (u, v, w) in bins {
        high[1] = high[1].max(peak(&quad[u..v]) + peak(&quad[v..w]));
    }
    println!("T and Q maximum doubled excess {high:?}");
    assert!(high.iter().all(|&z| z <= 0));
    println!("PASS");
}
