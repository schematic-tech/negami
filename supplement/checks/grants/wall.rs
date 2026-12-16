//! High owner opposite an open run of three marked low steps.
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

fn key(a: &Charts, e: E, f: E) -> ([E; 2], Vec<u8>) {
    let k = high_key(a, e, f);
    let mut m = vec![];
    for r in [0u8, 48] {
        let (x, y) = if r == 0 { (e, f) } else { (f, e) };
        let u = a.act(x, r)[1];
        for &g in &a.min[u as usize] {
            if [a.act(x, r + g), a.act(y, r + g)] == k {
                m.push(r + g);
            }
        }
    }
    assert!(!m.is_empty());
    (k, m)
}
fn main() {
    let d = &std::env::args().nth(1).unwrap();
    let ch = Charts::new();
    let mut owner = vec![];
    let mut slots = vec![];
    let mut hs = vec![];
    let mut prices = lines(d, "donor.txt");
    for (v, l) in lines(d, "below").chain(lines(d, "high.txt")).enumerate() {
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
    let mut index = HashMap::new();
    for &(j, h, s, price) in &hs {
        let k = slots[j].next as usize;
        let (c, p) = key(&ch, slots[j].e, slots[k].e);
        index
            .entry(c)
            .or_insert_with(Vec::new)
            .push((j, k, h, s, price, p[0]));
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
    let mut raw = vec![[0u32; 3]];
    let mut ids = HashMap::new();
    let mut edge = |i: usize, j: usize, g: u8, after: bool| {
        let inv = ch.inv[g as usize];
        let (l, r, h, t) = if (i, g) <= (j, inv) {
            (i, j, g, after)
        } else {
            (j, i, inv, after == (g >= 48))
        };
        assert!(l < NS as usize);
        let s = slots[l];
        let bit = u32::from(s.e[0] == BL)
            + 2 * u32::from(s.e[2] == BL)
            + 4 * u32::from(l == r && h == inv && h < 48);
        let row = [l as u32, r as u32, h as u32 * 8 + bit];
        let z = *ids.entry(row).or_insert_with(|| {
            let k = raw.len();
            raw.push(row);
            assert_eq!(x(slots[l].e), ch.act(slots[r].e, h));
            k
        });
        (z, usize::from(!t))
    };
    let mut unknown = vec![];
    let mut all = vec![];
    for line in lines(d, "mkeys.all") {
        let [i, p, q, l, g, r, h]: [usize; 7] = line
            .split_whitespace()
            .map(|v| v.parse::<usize>().unwrap())
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();
        let lt = slots[l];
        let rt = slots[r];
        let g = g as u8;
        let h = h as u8;
        let ln = if g < 48 { lt.next } else { lt.prev } as usize;
        let rn = if h < 48 { rt.prev } else { rt.next } as usize;
        let y = slots[i].next as usize;
        let a = edge(i, ln, g, true);
        let b = edge(y, rn, h, false);
        let (k, imgs) = key(&ch, x(ch.act(rt.e, h)), x(ch.act(lt.e, g)));
        let Some(cands) = index.get(&k) else {
            continue;
        };
        let lv = xlist[if g < 48 { l } else { ln }];
        let rv = xlist[if h < 48 { rn } else { r }];
        let amt = xlist[i] + lv + rv + fee.get(&(i, ln, g)).copied().unwrap_or(0)
            - fee.get(&(y, rn, h)).copied().unwrap_or(0);
        let wid = all.len();
        all.push(([i, p, q], amt, lv, rv));
        for &(j, z, hid, side, price, g0) in cands {
            for &f in &imgs {
                let t = ch.comp[ch.inv[g0 as usize] as usize][f as usize];
                let (u, v) = if t < 48 { (z, j) } else { (j, z) };
                let gl = ch.inv[ch.comp[t as usize][g as usize] as usize];
                let gr = ch.inv[ch.comp[t as usize][h as usize] as usize];
                let e = edge(l, u, gl, g < 48);
                let e2 = edge(r, v, gr, h >= 48);
                unknown.push((wid, hid, side, price, [a, b, e, e2]));
            }
        }
    }
    println!(
        "keys{} cases{} requests{}",
        all.len(),
        unknown.len(),
        raw.len()
    );
    let tab = ledger::evaluate(d, &owner, &raw, 12);
    let mut hits = vec![(i64::MAX, 0usize, 0usize, 0i64, 0i64); all.len()];
    let mut ct = vec![0usize; all.len()];
    for (wid, hid, side, price, list) in unknown {
        if list.iter().any(|&(u, _)| tab[u][0] == i64::MAX) {
            continue;
        }
        let s = list
            .iter()
            .map(|&(u, t)| tab[u][2] - 2 * tab[u][t])
            .sum::<i64>();
        assert!(s >= 0);
        let (_, y, lv, rv) = all[wid];
        let paid = TARGET + price.min(547 + y - s / (2 * U));
        let other = if hid == 199323 {
            547
        } else {
            547 + (lv.max(0) + 1) / 2 + (rv.max(0) + 1) / 2
        };
        hits[wid] = hits[wid].min(((other - paid).max(0), hid, side, s / (2 * U), paid));
        ct[wid] += 1;
    }
    let mut file = std::io::BufWriter::new(File::create(std::env::args().nth(2).unwrap()).unwrap());
    use std::io::Write;
    let mut stats = [0usize; 3];
    for (i, &([m, p, q], _, _, _)) in all.iter().enumerate() {
        let (v, _, _, _, _) = hits[i];
        let n = ct[i];
        let v = if n == 0 { -1 } else { v };
        stats[if v < 0 {
            0
        } else if v == 0 {
            1
        } else {
            2
        }] += 1;
        writeln!(file, "{m} {p} {q} {v}").unwrap();
    }
    file.flush().unwrap();
    println!("unavailable none positive {stats:?}");
}
