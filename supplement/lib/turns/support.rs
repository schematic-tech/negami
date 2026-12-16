// Shared exact combinatorial support for exploratory mixed-cover linear programs.
// This module enumerates necessary rows. It contains no floating point optimizer.
#![allow(dead_code)]
use std::collections::HashMap;
#[path = "../../lib/triples/pricer.rs"]
pub mod pricer;
const TILES: &str =
    include_str!("../../generated/dictionary.tsv");
const FIT2: &str = include_str!("../../generated/arc-orbits.tsv");
pub const N: usize = 1296;
pub type Triple = [u16; 3];
pub type Word = Vec<(u8, u8)>;
pub struct Dict {
    pub words: Vec<Word>,
    pub inv: Vec<u16>,
    pub rev: Vec<u16>,
    pub swp: Vec<u16>,
    pub maps: Vec<Vec<u16>>,
    pub arcs: Vec<Vec<u16>>,
    pub has: Vec<bool>,
    best: Vec<Vec<usize>>,
}
fn numbers(s: &str) -> Vec<u16> {
    s.split(|c: char| !c.is_ascii_digit())
        .filter(|q| !q.is_empty())
        .map(|x| x.parse().unwrap())
        .collect()
}
impl Dict {
    pub fn new() -> Self {
        let mut words = vec![];
        let mut inv = vec![];
        for line in TILES.lines() {
            let mut f = line.split('\t');
            assert_eq!(f.next().unwrap().parse::<usize>().unwrap(), words.len());
            inv.push(f.next().unwrap().parse::<u16>().unwrap());
            let data = numbers(line.split_once('[').unwrap().1.split_once(']').unwrap().0);
            words.push(
                data.chunks_exact(2)
                    .map(|e| (e[0] as u8, e[1] as u8))
                    .collect::<Word>(),
            );
        }
        let index = words
            .iter()
            .enumerate()
            .map(|(i, w)| (w.clone(), i as u16))
            .collect::<HashMap<_, _>>();
        assert_eq!(index.len(), N);
        let rev: Vec<_> = words
            .iter()
            .map(|w| index[&w.iter().copied().rev().collect::<Word>()])
            .collect();
        let swp: Vec<_> = words
            .iter()
            .map(|w| index[&w.iter().map(|&(x, y)| (y, x)).collect::<Word>()])
            .collect();
        let mut maps = vec![];
        for a in 0..6u8 {
            for b in 0..6u8 {
                for c in 0..6u8 {
                    if a / 2 == b / 2 || a / 2 == c / 2 || b / 2 == c / 2 {
                        continue;
                    }
                    let p = [a, a ^ 1, b, b ^ 1, c, c ^ 1];
                    maps.push(
                        words
                            .iter()
                            .map(|w| {
                                index[&w
                                    .iter()
                                    .map(|&(x, y)| (p[x as usize], p[y as usize]))
                                    .collect::<Word>()]
                            })
                            .collect::<Vec<_>>(),
                    );
                }
            }
        }
        assert_eq!(maps.len(), 48);
        let mut arcs = vec![vec![]; N];
        let mut has = vec![false; N * N];
        for s in FIT2.lines().skip(1) {
            let z = numbers(s);
            let a = z[0] as usize;
            let b = z[1];
            arcs[a].push(b);
            assert!(!has[a * N + b as usize]);
            has[a * N + b as usize] = true;
        }
        for a in &mut arcs {
            a.sort_unstable();
        }
        assert_eq!(arcs.iter().map(Vec::len).sum::<usize>(), 49560);
        let best = (0..N)
            .map(|i| {
                let low = maps.iter().map(|m| m[i]).min().unwrap();
                (0..48).filter(|&k| maps[k][i] == low).collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        Self {
            words,
            inv,
            rev,
            swp,
            maps,
            arcs,
            has,
            best,
        }
    }
    #[inline(always)]
    pub fn reciprocal(&self, x: u16) -> u16 {
        self.inv[x as usize]
    }
    pub fn rep(&self, x: u16) -> u16 {
        self.maps[self.best[x as usize][0]][x as usize]
    }
    #[inline(always)]
    pub fn normal(&self, [a, b, c]: Triple, face: bool) -> Triple {
        let mut best = [u16::MAX; 3];
        let m = if face { &self.swp } else { &self.rev };
        for &k in &self.best[a as usize] {
            let p = &self.maps[k];
            best = best.min([p[a as usize], p[b as usize], p[c as usize]]);
        }
        let j = m[c as usize] as usize;
        for &k in &self.best[j] {
            let p = &self.maps[k];
            best = best.min([p[j], p[m[b as usize] as usize], p[m[a as usize] as usize]]);
        }
        best
    }
}
pub struct Support {
    pub dict: Dict,
    pub r: Vec<Triple>,
    pub l: Vec<Triple>,
    pub edges: Vec<[u32; 4]>,
    pub tri: Vec<[u32; 3]>,
    pub quad: Vec<[u32; 4]>,
    pub owners: pricer::Pricer,
    pub rid: HashMap<Triple, u32>,
    pub lid: HashMap<Triple, u32>,
}
impl Support {
    pub fn endpoint(&self, t: Triple) -> u32 {
        self.rid[&self.dict.normal(t, false)]
    }
    pub fn side(&self, t: Triple) -> u32 {
        *self.lid.get(&self.dict.normal(t, true)).unwrap_or(&0)
    }
    pub fn record(&self, words: &[usize]) -> Vec<u32> {
        let n = words.len();
        (0..n)
            .map(|i| {
                self.endpoint([
                    words[(i + n - 1) % n] as u16,
                    words[i] as u16,
                    words[(i + 1) % n] as u16,
                ])
            })
            .collect()
    }
    pub fn price(&self, r: &[i64], threshold: i64) -> Vec<Vec<u32>> {
        assert_eq!(r.len(), self.r.len());
        self.owners
            .price_terms(r, threshold)
            .iter()
            .map(|p| self.record(p))
            .collect()
    }
}
fn faces(
    d: &Dict,
) -> (
    Vec<Triple>,
    HashMap<Triple, u32>,
    Vec<[u32; 3]>,
    Vec<[u32; 4]>,
) {
    let mut l = vec![[u16::MAX; 3]];
    let mut lid = HashMap::new();
    let mut tri = vec![];
    let mut quad = vec![];
    let mut id = |t: Triple| {
        let s = d.normal(t, true);
        *lid.entry(s).or_insert_with(|| {
            let i = l.len() as u32;
            l.push(s);
            i
        })
    };
    let mut nt = 0;
    let mut nq = 0;
    for a in 0..N as u16 {
        if d.rep(a) != a {
            continue;
        }
        for &b in &d.arcs[a as usize] {
            for &c in &d.arcs[b as usize] {
                if d.has[c as usize * N + a as usize] {
                    let mut f = [id([a, b, c]), id([b, c, a]), id([c, a, b])];
                    f.sort_unstable();
                    tri.push(f);
                    nt += 1;
                }
                for &e in &d.arcs[c as usize] {
                    if d.has[e as usize * N + a as usize] {
                        let mut f = [id([a, b, c]), id([b, c, e]), id([c, e, a]), id([e, a, b])];
                        f.sort_unstable();
                        quad.push(f);
                        nq += 1;
                    }
                }
            }
        }
    }
    tri.sort_unstable();
    tri.dedup();
    quad.sort_unstable();
    quad.dedup();
    eprintln!(
        "face generation normalized roots {nt} {nq} unique rows {} {} side indices {}",
        tri.len(),
        quad.len(),
        l.len()
    );
    (l, lid, tri, quad)
}
fn edges(d: &Dict, r: &[Triple], lid: &HashMap<Triple, u32>) -> Vec<[u32; 4]> {
    let mut ends = vec![vec![]; N];
    for (i, &[x, t, z]) in r.iter().enumerate() {
        for m in &d.maps {
            let [a, b, c] = [x, t, z].map(|k| m[k as usize]);
            ends[b as usize].push((a, c, i as u32));
            ends[d.rev[b as usize] as usize].push((d.rev[c as usize], d.rev[a as usize], i as u32));
        }
    }
    for v in &mut ends {
        v.sort_unstable();
        v.dedup();
    }
    let roots = (0..N as u16)
        .filter(|&t| {
            [t, d.rev[t as usize], d.inv[t as usize], d.swp[t as usize]]
                .iter()
                .map(|&u| d.rep(u))
                .min()
                == Some(t)
        })
        .collect::<Vec<_>>();
    let mut total = 0;
    for &t in &roots {
        let u = d.reciprocal(t);
        let a = ends[t as usize].len();
        let b = ends[u as usize].len();
        total += a * b;
        eprintln!("center {t} / {u} profiles {a} x {b}");
    }
    eprintln!(
        "raw endpoints {} normalized candidate edge pairs {total}",
        ends.iter().map(Vec::len).sum::<usize>()
    );
    assert!(total < 180_000_000);
    let mut out = Vec::with_capacity(total);
    let mut sx = vec![0u32; N * N];
    let mut sy = vec![0u32; N * N];
    let id = |x, t, z| {
        *lid.get(&d.normal([x, t, d.reciprocal(z)], true))
            .unwrap_or(&0)
    };
    for t in roots {
        let u = d.reciprocal(t);
        let a = &ends[t as usize];
        let b = &ends[u as usize];
        let unique = |v: &[(u16, u16, u32)], first: bool| {
            let mut z = v
                .iter()
                .map(|k| if first { k.0 } else { k.1 })
                .collect::<Vec<_>>();
            z.sort_unstable();
            z.dedup();
            z
        };
        let aa = unique(a, true);
        let ab = unique(a, false);
        let ba = unique(b, true);
        let bb = unique(b, false);
        for &x in &aa {
            for &v in &bb {
                sx[x as usize * N + v as usize] = id(x, u, v);
            }
        }
        for &y in &ba {
            for &z in &ab {
                sy[z as usize * N + y as usize] = id(y, t, z);
            }
        }
        let old = out.len();
        for &(x, z, r) in a {
            let i = x as usize * N;
            let h = z as usize * N;
            for &(y, v, s) in b {
                let j = sx[i + v as usize];
                let k = sy[h + y as usize];
                out.push([r.min(s), r.max(s), j.min(k), j.max(k)]);
            }
        }
        out[old..].sort_unstable();
        let mut next = old;
        for i in old..out.len() {
            if next == old || out[i] != out[next - 1] {
                out[next] = out[i];
                next += 1;
            }
        }
        out.truncate(next);
    }
    eprintln!(
        "edge rows={} active={} doubly active={}",
        out.len(),
        out.iter().filter(|x| x[3] != 0).count(),
        out.iter().filter(|x| x[2] != 0).count()
    );
    out
}
pub fn prepare() -> Support {
    let dict = Dict::new();
    let owners = pricer::prepare();
    let r = owners.terms().to_vec();
    let rid = r
        .iter()
        .enumerate()
        .map(|(i, &s)| {
            assert_eq!(dict.normal(s, false), s);
            (s, i as u32)
        })
        .collect();
    let (l, lid, tri, quad) = faces(&dict);
    let edges = edges(&dict, &r, &lid);
    Support {
        dict,
        owners,
        r,
        l,
        tri,
        quad,
        edges,
        rid,
        lid,
    }
}
