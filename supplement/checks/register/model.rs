//! A direct model for the fourth angular owner amounts.
//! Independent of both support::Dict and the project.rs pricing routines.
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader};

pub type Z = i128;
pub const D: Z = 199584000000000;
pub const U: Z = 2395008;
pub const T: Z = 45737200000;
pub const Q: Z = 87041200000;
pub const L: Z = 2782000000;
pub const GMAX: Z = 8376620000;
pub const B: W = 1296;
pub type W = u16;
pub type E = [W; 6];
type Map = [W; 1297];
const TILES: &str = include_str!("../../generated/dictionary.tsv");
pub fn lines(dir: &str, name: &str) -> impl Iterator<Item = String> {
    BufReader::new(File::open(format!("{dir}/{name}")).unwrap())
        .lines()
        .map(Result::unwrap)
}
pub fn read(s: &str) -> (Z, Vec<W>) {
    let (s0, v) = s.split_once(' ').unwrap();
    (
        s0.parse().unwrap(),
        v.split_ascii_whitespace()
            .map(|w| w.parse().unwrap())
            .collect(),
    )
}
pub fn x([a, b, c, d, e, f]: E) -> E {
    [d, e, f, a, b, c]
}
pub struct Book {
    pub inv: Map,
    rev: Map,
    swap: Map,
    pub signed: Vec<Map>,
    frames: Vec<[usize; 2]>,
    least: Vec<Vec<usize>>,
}
impl Book {
    pub fn new() -> Self {
        let mut ws = vec![];
        let mut given = vec![];
        for l in TILES.lines() {
            let mut f = l.split('\t');
            assert_eq!(f.next().unwrap().parse::<usize>().unwrap(), ws.len());
            given.push(f.next().unwrap().parse::<W>().unwrap());
            let g = f
                .next()
                .unwrap()
                .split_once('[')
                .unwrap()
                .1
                .split_once(']')
                .unwrap()
                .0;
            let w = g
                .split(|c: char| !c.is_ascii_digit())
                .filter(|s| !s.is_empty())
                .map(|n| n.parse::<usize>().unwrap())
                .collect::<Vec<_>>();
            assert!(
                w.len() >= 2
                    && w.len() % 2 == 0
                    && w.chunks(2)
                        .all(|p| p[0] < 6 && p[1] < 6 && p[0] / 2 != p[1] / 2)
            );
            ws.push(w);
        }
        assert_eq!(ws.len(), 1296);
        let mut index = BTreeMap::new();
        for (k, w) in ws.iter().enumerate() {
            assert!(index.insert(w.clone(), k as W).is_none());
        }
        let permute = |f: &dyn Fn(&[usize]) -> Vec<usize>| {
            let mut p = [B; 1297];
            for (k, w) in ws.iter().enumerate() {
                p[k] = index[&f(w)];
            }
            let mut test = p;
            test.sort_unstable();
            for (j, &t) in test.iter().enumerate() {
                assert_eq!(j, t as usize)
            }
            p
        };
        let inv = permute(&|w| w.iter().copied().rev().collect());
        let swap = permute(&|w| (0..w.len()).map(|a| w[a ^ 1]).collect());
        let rev = permute(&|w| (0..w.len()).map(|a| w[w.len() - 1 - (a ^ 1)]).collect());
        assert_eq!(given.as_slice(), &inv[..1296]);
        let mut signed = vec![];
        let mut charts = vec![];
        for o in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            for mask in 0..8usize {
                let g = std::array::from_fn::<_, 6, _>(|n| {
                    2 * o[n / 2] + ((n ^ (mask >> (n / 2))) & 1)
                });
                charts.push(g);
            }
        }
        charts.sort_unstable();
        assert!(charts.windows(2).all(|s| s[0] != s[1]));
        for g in &charts {
            let a = permute(&|w| w.iter().map(|&u| g[u]).collect());
            for t in 0..=1296 {
                assert_eq!(swap[t], rev[inv[t] as usize]);
                assert_eq!(inv[a[t] as usize], a[inv[t] as usize]);
                assert_eq!(rev[a[t] as usize], a[rev[t] as usize]);
            }
            signed.push(a)
        }
        let mut frames = vec![];
        let mut least = vec![];
        for (t, w) in ws.iter().enumerate() {
            // Both gauges that take the first ordered pair of w to (0,2).
            let g: Vec<_> = (0..48)
                .filter(|&k| charts[k][w[0]] == 0 && charts[k][w[1]] == 2)
                .collect();
            frames.push(g.try_into().unwrap());
            let a = signed.iter().map(|p| p[t]).min().unwrap();
            least.push((0..48).filter(|&i| signed[i][t] == a).collect());
        }
        Self {
            inv,
            rev,
            swap,
            signed,
            frames,
            least,
        }
    }
    pub fn mirror(&self, [a, b, c, d, e, f]: E) -> E {
        [c, b, a, f, e, d].map(|t| self.rev[t as usize])
    }
    fn reverse(&self, e: E) -> E {
        self.mirror(x(e))
    }
    pub fn visit(
        &self,
        w: &[W],
        r: bool,
        off: usize,
        g: usize,
        mut test: impl FnMut(usize, W) -> bool,
    ) {
        let n = w.len() / 2;
        let p = &self.signed[g];
        for j in 0..n {
            let a = if r { (off + n - j) % n } else { (off + j) % n };
            let t = if r {
                self.rev[w[2 * a] as usize]
            } else {
                w[2 * a]
            };
            if !test(2 * j, p[t as usize]) {
                break;
            }
            let y = if r {
                self.swap[w[2 * ((a + n - 1) % n) + 1] as usize]
            } else {
                w[2 * a + 1]
            };
            if !test(2 * j + 1, p[y as usize]) {
                break;
            }
        }
    }
    pub fn canonical(&self, w: &[W]) -> (usize, usize) {
        assert!(w.len() % 2 == 0 && (8..=48).contains(&w.len()));
        let mut st = [0, 0];
        for j in 0..w.len() / 2 {
            let a = w[2 * j] as usize;
            for (r, b) in [(false, a), (true, self.rev[a] as usize)] {
                for &g in &self.least[b] {
                    if self.signed[g][b] > w[0] {
                        break;
                    }
                    let mut equal = true;
                    self.visit(w, r, j, g, |i, t| {
                        assert!(t >= w[i], "not canonical {w:?}, j={j} r={r} g={g} i={i}");
                        equal = t == w[i];
                        equal
                    });
                    if equal {
                        st[r as usize] += 1;
                    }
                }
            }
        }
        assert!(st[0] > 0 && (st[1] == 0 || st[1] == st[0]));
        (st[0], st[1])
    }
    pub fn transformed(&self, w: &[W], r: bool, j: usize, g: usize) -> Vec<W> {
        let mut v = vec![];
        self.visit(w, r, j, g, |_, t| {
            v.push(t);
            true
        });
        v
    }
    pub fn record(&self, w: &[W], i: usize) -> E {
        let n = w.len() / 2;
        let left = (i + n - 1) % n;
        let y = w[2 * i + 1];
        let q = self.inv[w[2 * left + 1] as usize];
        let t = w[2 * i];
        [
            if q == B { B } else { w[2 * left] },
            t,
            if y == B { B } else { w[2 * ((i + 1) % n)] },
            y,
            self.inv[t as usize],
            q,
        ]
    }
}
type Tab<const N: usize> = HashMap<(i32, [E; N]), (i64, usize)>;
fn reframe<const N: usize>(k: [E; N], p: &Map) -> [E; N] {
    k.map(|e| e.map(|t| p[t as usize]))
}
fn store<const N: usize>(book: &Book, h: &mut Tab<N>, tag: i32, k: [E; N], v: i64, line: usize) {
    for g in book.frames[k[0][1] as usize] {
        let framed = (tag, reframe(k, &book.signed[g]));
        if let Some(prev) = h.insert(framed, (v, line)) {
            assert_eq!(prev, (v, line));
        }
    }
}
#[inline(always)]
fn at<const N: usize>(book: &Book, h: &Tab<N>, tag: i32, k: [E; N]) -> Z {
    let g = book.frames[k[0][1] as usize][0];
    h.get(&(tag, reframe(k, &book.signed[g])))
        .map_or(0, |x| Z::from(x.0))
}
#[derive(Default)]
pub struct Price {
    e: Tab<1>,
    d: Tab<1>,
    g: Tab<1>,
    q: Tab<2>,
    b: Tab<2>,
    y: Tab<2>,
    v: Tab<3>,
    h: Tab<4>,
}
#[derive(Debug, PartialEq, Eq)]
pub struct Score {
    pub s: Z,
    pub fee: Z,
    pub m: usize,
    pub pairs: usize,
    pub both: usize,
}
impl Price {
    pub fn new(dir: &str, book: &Book, tags: &HashSet<i32>) -> Self {
        let mut p = Self::default();
        let mut n = 0;
        let mut cnt = BTreeMap::new();
        for part in ["owners", "angles", "marks", "extra"] {
            for l in lines(dir, part) {
                let mut s = l.split_whitespace();
                let c = s.next().unwrap().chars().next().unwrap();
                *cnt.entry(c).or_insert(0usize) += 1;
                n += 1;
                let z = s.next().unwrap().parse::<i64>().unwrap();
                let tag = if c == 'H' {
                    s.next().unwrap().parse::<i32>().unwrap()
                } else {
                    0
                };
                if c == 'H' {
                    assert!(tags.contains(&tag));
                }
                let mut a = || std::array::from_fn(|_| s.next().unwrap().parse::<W>().unwrap());
                match c {
                    'E' | 'D' | 'G' => {
                        let h = match c {
                            'E' => &mut p.e,
                            'D' => &mut p.d,
                            _ => &mut p.g,
                        };
                        let t = a();
                        if c == 'D' {
                            assert!(t[0] == B && t[2] == B && z >= 0);
                        }
                        store(book, h, 0, [t], z, n);
                        store(
                            book,
                            h,
                            0,
                            [book.mirror(t)],
                            if c == 'G' { -z } else { z },
                            n,
                        );
                        if c == 'E' {
                            store(book, h, 0, [x(t)], -z, n);
                            store(book, h, 0, [book.reverse(t)], -z, n);
                        }
                    }
                    'Q' | 'Y' | 'B' => {
                        let u = a();
                        let v = a();
                        let h = match c {
                            'Q' => &mut p.q,
                            'Y' => &mut p.y,
                            _ => &mut p.b,
                        };
                        if c == 'B' {
                            assert!(z >= 0);
                        }
                        store(book, h, 0, [u, v], z, n);
                        store(book, h, 0, [book.reverse(v), book.reverse(u)], z, n);
                    }
                    'V' => store(book, &mut p.v, 0, [a(), a(), a()], z, n),
                    'H' => {
                        let k = [a(), a(), a(), a()];
                        let [l, u, v, r] = k;
                        store(book, &mut p.h, tag, k, z, n);
                        store(
                            book,
                            &mut p.h,
                            tag,
                            [
                                book.mirror(r),
                                book.reverse(v),
                                book.reverse(u),
                                book.mirror(l),
                            ],
                            z,
                            n,
                        );
                    }
                    _ => panic!(),
                }
                assert!(s.next().is_none());
            }
        }
        println!("input prices {cnt:?}");
        println!(
            "oriented entries E D G Q B Y V H {:?}",
            [
                p.e.len(),
                p.d.len(),
                p.g.len(),
                p.q.len(),
                p.b.len(),
                p.y.len(),
                p.v.len(),
                p.h.len()
            ]
        );
        p
    }
    pub fn assess(&self, b: &Book, v: &[W], s0: Z, tag: i32) -> Score {
        let n = v.len() / 2;
        assert!(n >= 4 && n <= 24);
        let mut w = [[B; 6]; 24];
        let mut marks = 0;
        let mut pairs = 0;
        let mut both = 0;
        let mut s = s0;
        // Pay unary terms at the contact once, including both d0 deductions together.
        for i in 0..n {
            let a = b.record(v, i);
            w[i] = a;
            s += at(b, &self.e, 0, [a]);
            marks += usize::from(a[2] == B);
            both += usize::from(a[0] != B && a[2] != B);
            if a[0] == B && a[2] == B {
                pairs += 1;
                if tag < 0 {
                    s -= 2 * at(b, &self.d, 0, [a]);
                }
            }
        }
        for i in 0..n {
            let u = x(w[i]);
            let a = w[(i + 1) % n];
            if tag < 0 {
                s -= if u[0] == B {
                    38 * (D / 1000) + at(b, &self.b, 0, [u, a])
                } else {
                    at(b, &self.y, 0, [u, a])
                };
            } else {
                let l = w[(i + n - 1) % n];
                let r = w[(i + 2) % n];
                if u[0] == B {
                    s += at(b, &self.q, 0, [u, a]);
                    s -= at(b, &self.v, 0, [u, a, l]);
                    s -= at(b, &self.v, 0, [b.reverse(a), b.reverse(u), b.mirror(r)]);
                } else {
                    s += at(b, &self.h, tag, [l, u, a, r]);
                }
            }
        }
        assert_eq!(both + 2 * marks, n + pairs);
        let h = if tag < 0 { 0 } else { pairs };
        // Three deductions evaluated on the integer numerator, including h only for active.
        let fee = 12 * s - 4 * T * (n - marks) as Z - 3 * Q * marks as Z - 6 * L * h as Z;
        Score {
            s,
            fee,
            m: marks,
            pairs,
            both,
        }
    }
}
