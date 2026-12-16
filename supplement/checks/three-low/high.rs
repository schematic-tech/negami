//! High owner opposite an open run of three marked low steps.
#[path = "../../lib/ledger/ledger.rs"]
mod ledger;
#[allow(dead_code)]
#[path = "../../lib/turns/support.rs"]
mod support;
#[path = "../../lib/openings/WPrices.rs"]
mod wprice;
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
}
impl Charts {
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

fn main() {
    let d = &std::env::args().nth(1).unwrap();
    let ch = Charts::new();
    let mut owner = vec![];
    let mut slots = vec![];
    let mut hs = vec![];
    let mut prices = lines(d, "donor.txt");
    for (v, l) in lines(d, "low.txt").chain(lines(d, "high.txt")).enumerate() {
        let mut parts = l.split_whitespace();
        let shift = parts.next().unwrap().parse().unwrap();
        let tag = parts.next().unwrap().parse().unwrap();
        let data = parts
            .skip(3)
            .map(|x| x.parse().unwrap())
            .collect::<Vec<u16>>();
        let n = data.len() / 2;
        let start = slots.len();
        for i in 0..n {
            let e = record(&ch, &data, i);
            slots.push(Slot {
                e,
                prev: (start + (i + n - 1) % n) as u32,
                next: (start + (i + 1) % n) as u32,
            });
            if v >= 104290 {
                let w = prices.next().unwrap().parse::<i64>().unwrap();
                if data[2 * i + 1] == BL {
                    hs.push((start + i, v - 104290, i, w));
                }
            }
        }
        owner.push(Owner { shift, tag, data });
    }
    let xlist = lines(d, "slots.txt")
        .map(|l| l.split_whitespace().next().unwrap().parse::<i64>().unwrap())
        .collect::<Vec<_>>();
    let mut fee = HashMap::new();
    for line in lines(d, "pairs.txt") {
        let p = line
            .split_whitespace()
            .map(|v| v.parse::<i64>().unwrap())
            .collect::<Vec<_>>();
        let g = p[2] as u8;
        fee.insert((p[0] as usize, p[1] as usize, g), p[3]);
        fee.insert(
            (p[1] as usize, p[0] as usize, ch.inv[g as usize]),
            if g < 48 { -p[3] } else { p[3] },
        );
    }

    outfiles(d, &owner, &ch, &slots, &xlist, &fee, &hs);
}
fn decode<const K: usize, const N: usize, T>(file: &str, get: fn([u8; K]) -> T) -> Vec<[T; N]> {
    let bytes = std::fs::read(file).unwrap();
    assert_eq!(bytes.len() % (K * N), 0);
    bytes
        .chunks_exact(K * N)
        .map(|b| std::array::from_fn(|i| get(b[i * K..i * K + K].try_into().unwrap())))
        .collect()
}
#[derive(Clone, Copy)]
struct Arm {
    tag: usize,
    f: usize,
    g: u8,
    p: u32,
    value: i64,
    c: i64,
}
#[derive(Clone, Copy, Default)]
#[repr(C)]
struct Hi {
    f: u32,
    j: u32,
    h: u32,

    b: [i64; 2],
}
fn low_high(d: &str, owner: &[Owner], ch: &Charts, slots: &[Slot]) -> Vec<Hi> {
    let mut map = HashMap::<E, Vec<(u32, u8)>>::new();
    for (j, z) in slots.iter().enumerate().skip(NS as usize) {
        if z.e[0] != BL && z.e[2] != BL {
            continue;
        }
        let (k, ls) = ch.frames(z.e);
        for g in ls {
            map.entry(k).or_default().push((j as u32, g));
        }
    }
    let mut raw = vec![[0; 3]];
    for (i, z) in slots.iter().take(NS as usize).enumerate() {
        let mask = u32::from(z.e[0] == BL) + 2 * u32::from(z.e[2] == BL);
        if mask == 0 {
            continue;
        }
        let (k, gs) = ch.frames(x(z.e));
        let b = ch.inv[gs[0] as usize];
        for &(j, g) in map.get(&k).into_iter().flatten() {
            let q = ch.comp[b as usize][g as usize];
            assert_eq!(x(z.e), ch.act(slots[j as usize].e, q));
            raw.push([i as u32, j, mask + 8 * q as u32]);
        }
    }
    println!("needed {} classes", raw.len() - 1);
    drop(map);
    let tab = ledger::evaluate(d, &owner, &raw, 20);
    let mut high = vec![];
    for (r, c) in raw.iter().zip(tab).skip(1) {
        if c[0] != i64::MAX {
            high.push(Hi {
                f: r[0],
                j: r[1],
                h: r[2] >> 3,
                b: [c[2] - 2 * c[0], c[2] - 2 * c[1]],
            });
        }
    }
    println!("eligible high exchanges {}", high.len());
    high
}
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
fn outfiles(
    d: &str,

    owner: &[Owner],
    ch: &Charts,
    slots: &[Slot],
    xlist: &[i64],
    fee: &HashMap<(usize, usize, u8), i64>,
    hs: &[(usize, usize, usize, i64)],
) {
    let selected = lines(d, "selected.txt")
        .map(|s| s.parse::<usize>().unwrap())
        .collect::<std::collections::HashSet<_>>();
    let live = owner
        .iter()
        .enumerate()
        .take(104290)
        .flat_map(|(i, p)| std::iter::repeat_n(selected.contains(&i), p.data.len() / 2))
        .collect::<Vec<_>>();
    assert_eq!(live.len(), NS as usize);
    let mut hprice = vec![(i64::MIN, false); slots.len()];
    for &(j, k, _, q) in hs {
        hprice[j] = (q, k == 199323);
    }
    let edges = decode::<4, 3, _>(&format!("{d}/wide.edges"), u32::from_le_bytes);
    let sides = decode::<8, 2, _>(&format!("{d}/wide.sides"), i64::from_le_bytes);
    let grants = decode::<8, 1, _>(&format!("{d}/wide.grants"), i64::from_le_bytes);
    assert_eq!(sides.len(), grants.len());
    assert_eq!(edges.len(), grants.len() + 1);

    let points = wprice::WPrices::load(d);
    let mut row = vec![[Vec::<Arm>::new(), Vec::<Arm>::new()]; NS as usize];
    let mut count = 0usize;
    for (k, &[u, v, w]) in edges[1..].iter().enumerate().skip(1) {
        if w & 3 == 0 || sides[k][0] == i64::MAX {
            continue;
        }
        let g = (w >> 3) as u8;
        let inv = ch.inv[g as usize];
        for (a, (i, j, h)) in [(u, v, g), (v, u, inv)].into_iter().enumerate() {
            if a != 0 && u == v && g == inv {
                continue;
            }
            let p = 2 * k + a;
            let i = i as usize;
            let j = j as usize;
            for (side, z) in [i, slots[i].prev as usize].into_iter().enumerate() {
                if slots[z].e[2] != BL {
                    continue;
                }
                let left = (side == 0) == (h < 48);
                let f = if left { slots[j].prev } else { slots[j].next } as usize;
                let turn = if left { f } else { j };
                let sidecost = side ^ usize::from(a != 0 && g < 48);
                let old = grants[k][0] - 2 * sides[k][sidecost];
                let y = xlist[turn]
                    + fee.get(&(i, j, h)).copied().unwrap_or(0) * if side == 0 { 1 } else { -1 };
                row[z][side].push(Arm {
                    tag: usize::from(live[j]),
                    f,
                    g: h,
                    p: p as u32,
                    value: old - 2 * U * y,
                    c: (xlist[turn].max(0) + 1) / 2,
                });
                count += 1;
            }
        }
    }
    assert_eq!(count, 13811017);
    drop((edges, sides, grants));
    let high = low_high(d, owner, ch, slots);
    let mut offset = vec![0; NS as usize + 1];
    for (i, r) in high.iter().enumerate() {
        if i > 0 {
            assert!(r.f >= high[i - 1].f);
        }
        offset[r.f as usize + 1] += 1;
    }
    for i in 1..offset.len() {
        offset[i] += offset[i - 1];
    }

    let mut sizes = Vec::new();
    let mut pairs = 0usize;
    for (i, [l, r]) in row.iter().enumerate() {
        if !l.is_empty() && !r.is_empty() {
            sizes.push((l.len() * r.len(), i));
            pairs += l.len() * r.len();
        }
    }
    sizes.sort_by(|x, y| y.cmp(x));
    assert_eq!(pairs, 1444721040);
    let make = |arm: Arm, side: usize| {
        let mut values = Vec::with_capacity(offset[arm.f + 1] - offset[arm.f]);
        for rec in &high[offset[arm.f]..offset[arm.f + 1]] {
            let g = ch.comp[arm.g as usize][rec.h as usize];
            let k = rec.j as usize;
            let pivot = if (g < 48) == (side == 0) {
                slots[k].prev as usize
            } else {
                k
            };
            let b = usize::from((arm.g >= 48) ^ (side == 1));
            values.push(((pivot << 7) + g as usize, rec.b[b]));
        }
        values.sort_unstable_by_key(|v| v.0);
        assert!(values.windows(2).all(|w| w[0].0 != w[1].0));
        values
    };
    let begin = AtomicUsize::new(0);

    let finish = std::thread::scope(|s| {
        let worker = || {
            let mut hist = [0u64; 5];

            loop {
                let at = begin.fetch_add(1, Relaxed);
                if at >= sizes.len() {
                    break;
                }
                let (_, i) = sizes[at];
                let [l, r] = &row[i];
                let mut left = vec![None; l.len()];
                let mut right = vec![None; r.len()];
                for (a, &x) in l.iter().enumerate() {
                    for (b, &y) in r.iter().enumerate() {
                        if live[i] && x.tag != 0 && y.tag != 0 {
                            hist[0] += 1;
                            continue;
                        }
                        let (p, q) = (x.p as usize, y.p as usize);
                        let need = points.required(i, p, q, false);
                        hist[1] += 1;
                        if need <= 0 {
                            continue;
                        }
                        hist[2] += 1;
                        let lq = left[a].get_or_insert_with(|| make(x, 0));
                        let rq = right[b].get_or_insert_with(|| make(y, 1));
                        let specified = points.targeted(i, p, q);
                        let mut hit = 0;
                        let mut pos = 0;
                        let mut grant = I::MAX;

                        while hit < lq.len() && pos < rq.len() {
                            let (u, d0) = lq[hit];
                            let (v, d1) = rq[pos];
                            if u < v {
                                hit += 1;
                                continue;
                            }
                            if v < u {
                                pos += 1;
                                continue;
                            }
                            let pivot = u >> 7;
                            let (price, at_special) = hprice[pivot];
                            assert_ne!(price, I::MIN);
                            let pair = if at_special { 0 } else { x.c + y.c };
                            let value = if specified {
                                0
                            } else {
                                0.max(547 + pair - TARGET - price).max(
                                    (x.value + y.value + d0 + d1).div_euclid(2 * U)
                                        - xlist[i]
                                        - TARGET
                                        + pair,
                                )
                            };
                            hist[3] += 1;
                            if value < grant {
                                grant = value;
                            }
                            if grant == 0 {
                                break;
                            }
                            hit += 1;
                            pos += 1;
                        }
                        if grant == I::MAX {
                            continue;
                        }
                        hist[4] += 1;
                        let excess = need - i128::from(grant) * 359251200000;
                        assert!(excess <= 0, "{i} {p} {q} missing {excess}");
                    }
                }
            }
            hist
        };
        let jobs = (0..16).map(|_| s.spawn(worker)).collect::<Vec<_>>();
        jobs.into_iter()
            .map(|j| j.join().unwrap())
            .collect::<Vec<_>>()
    });
    let mut count = [0u64; 5];
    for hist in finish {
        for i in 0..count.len() {
            count[i] += hist[i];
        }
    }
    assert_eq!(count[0], 10055267);
    assert_eq!(count[0] + count[1], 1444721040);
    println!(
        "selected {} others {} positive {} completions {} matched {}",
        count[0], count[1], count[2], count[3], count[4]
    );
    println!("PASS");
}
