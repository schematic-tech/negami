#[allow(dead_code, unused_imports)]
#[path = "../../lib/turns/support.rs"]
mod support;
use std::{collections::HashMap, fs::File};
type U = usize;
use std::collections::HashSet;
use std::io::{BufRead, BufReader};
use support::{Dict, N};
type E = [u16; 6];

type Owner = Vec<[u16; 2]>;
const BL: u16 = N as u16;

fn x([a, b, c, d, e, f]: E) -> E {
    [d, e, f, a, b, c]
}
fn lines(path: &str) -> impl Iterator<Item = String> + use<> {
    BufReader::new(File::open(path).unwrap())
        .lines()
        .map(Result::unwrap)
}
struct Frames {
    d: Dict,
    best: Vec<Vec<usize>>,
}
impl Frames {
    fn new() -> Self {
        let mut d = Dict::new();
        let best = (0..N)
            .map(|t| {
                let b = d.rep(t as u16);
                (0..48).filter(|&i| d.maps[i][t] == b).collect()
            })
            .collect();
        d.inv.push(BL);
        d.rev.push(BL);
        d.swp.push(BL);
        for map in &mut d.maps {
            map.push(BL);
        }
        Self { d, best }
    }
    fn h(&self, [a, b, c, d, e, f]: E) -> E {
        [c, b, a, f, e, d].map(|t| self.d.rev[t as usize])
    }
    fn ring(&self, t: &Owner) -> Vec<E> {
        let n = t.len();
        assert!((4..=24).contains(&n));
        (0..n)
            .map(|i| {
                let [a, p] = t[(i + n - 1) % n];
                let [b, q] = t[i];
                let c = t[(i + 1) % n][0];
                [
                    if p == BL { BL } else { a },
                    b,
                    if q == BL { BL } else { c },
                    q,
                    self.d.inv[b as usize],
                    self.d.inv[p as usize],
                ]
            })
            .collect()
    }
}
fn parse(it: std::str::SplitAsciiWhitespace) -> Owner {
    let mut t = Vec::with_capacity(8);
    let mut it = it.map(|q| q.parse::<u16>().unwrap());
    while let Some(v) = it.next() {
        t.push([v, it.next().unwrap()]);
    }
    t
}

type K = [E; 3];
struct Group {
    f: Frames,
    p: [[u8; 96]; 96],
    inv: [u8; 96],
}
impl Group {
    fn new() -> Self {
        let f = Frames::new();
        let mut inv = [0; 96];
        let mut p = [[0; 96]; 96];
        for i in 0..48 {
            for j in 0..48 {
                let a = (0..48)
                    .find(|&k| {
                        (0..N).all(|w| f.d.maps[i][f.d.maps[j][w] as usize] == f.d.maps[k][w])
                    })
                    .unwrap();
                for h in 0..2 {
                    for r in 0..2 {
                        p[i + h * 48][j + r * 48] = (a + 48 * (h ^ r)) as u8;
                    }
                }
                if a == 0 {
                    inv[i] = j as u8;
                    inv[i + 48] = j as u8 + 48;
                }
            }
        }
        Self { f, p, inv }
    }
    fn app(&self, t: E, g: u8) -> E {
        let t = if g >= 48 { self.f.h(t) } else { t };
        t.map(|w| self.f.d.maps[(g % 48) as U][w as U])
    }
}
#[allow(dead_code, unused_imports)]
#[path = "../../lib/quads/pricer.rs"]
mod four;
struct Fit {
    four: HashSet<[u16; 4]>,
    three: HashSet<[u16; 3]>,
}
impl Fit {
    fn new() -> Self {
        Self {
            four: four::prepare().terms().iter().copied().collect(),
            three: support::pricer::prepare().terms().iter().copied().collect(),
        }
    }
    fn norm<const K: usize>(f: &Frames, a: [u16; K]) -> [u16; K] {
        let b = std::array::from_fn(|i| f.d.rev[a[K - 1 - i] as U]);
        let mut k = [BL; K];
        for e in [a, b] {
            for &g in &f.best[e[0] as U] {
                k = k.min(e.map(|j| f.d.maps[g][j as U]));
            }
        }
        k
    }
    fn matches(&self, f: &Frames, u: E, v: E) -> bool {
        let x = u[3];
        let y = u[4];
        let z = u[5];
        let w = v[2];
        if x == BL && w == BL {
            return true;
        }
        if x == BL {
            return self.three.contains(&Self::norm(f, [y, z, w]));
        }
        if w == BL {
            return self.three.contains(&Self::norm(f, [x, y, z]));
        }
        self.four.contains(&Self::norm(f, [x, y, z, w]))
    }
    fn tr(&self, f: &Frames, [u, v, w]: K) -> bool {
        u[0] == BL || self.matches(f, u, v) && self.matches(f, v, w) && self.matches(f, w, u)
    }
}

type Key = (usize, usize, usize);

const CAP: i64 = 34969000;
const DELTA: i64 = 103;
fn nums<const K: usize>(s: &str) -> [i64; K] {
    let mut it = s.split_ascii_whitespace();
    let v = std::array::from_fn(|_| it.next().unwrap().parse().unwrap());
    assert!(it.next().is_none());
    v
}
fn owner(t: &str) -> (i64, Owner) {
    let mut it = t.split_ascii_whitespace();
    let score = it.next().unwrap().parse().unwrap();
    it.nth(3);
    (score, parse(it))
}

struct Model {
    f: Group,
    fit: Fit,
    e: Vec<E>,
    left: Vec<usize>,
    right: Vec<usize>,
    x: Vec<i64>,
    ang: HashMap<Key, i64>,
    table: HashMap<Key, (i64, usize)>,
}
impl Model {
    fn turn(&self, i: usize, after: bool) -> usize {
        if after { self.right[i] } else { self.left[i] }
    }
    fn tt(&self, i: usize) -> bool {
        let a = self.e[i];
        a[0] != BL && a[2] != BL
    }
    fn qq(&self, i: usize) -> bool {
        let a = self.e[i];
        a[0] == BL && a[2] == BL
    }
    fn flip(&self, (i, j, g): Key) -> Key {
        (j, i, self.f.inv[g] as usize)
    }
    fn facing(&self, (i, j, g): Key) -> bool {
        let r = self.e[i];
        let z = self.f.app(self.e[j], g as u8);
        if x(r) != z {
            return false;
        }
        let a = self.f.app(self.e[self.turn(j, g >= 48)], g as u8);
        let b = self.f.app(self.e[self.turn(j, g < 48)], g as u8);
        self.fit.tr(&self.f.f, [z, self.e[self.right[i]], x(a)])
            && self.fit.tr(&self.f.f, [r, b, x(self.e[self.left[i]])])
    }

    fn quote(&self, i: usize, after: bool, tag: usize) -> (u32, i64) {
        let corner = if after { i } else { self.left[i] };
        assert_ne!(self.e[corner][2], BL);
        let y = if tag == 0 {
            self.x[corner]
        } else {
            let r = if after {
                (corner, tag, 0)
            } else {
                (corner, 0, tag)
            };
            self.ang[&r]
        };
        ((2 * self.turn(i, after) + usize::from(!after)) as u32, y)
    }
    fn charts(&self, e: E) -> (E, Vec<usize>) {
        let pairs = (0..96usize)
            .map(|g| (self.f.app(e, g as u8), g))
            .collect::<Vec<_>>();
        let k = pairs.iter().map(|t| t.0).min().unwrap();
        (
            k,
            pairs
                .into_iter()
                .filter_map(|(q, g)| (q == k).then_some(g))
                .collect(),
        )
    }

    fn run(&self, on: &[bool], file: &str, extras: &str, singles: &str) {
        let mut duty = lines(file);
        let den = duty.next().unwrap().parse::<i64>().unwrap();
        assert_eq!(den, 28800000);
        let mut v = HashMap::new();
        for s in duty {
            let mut t = s.split_whitespace();
            if t.next().unwrap() != "e" {
                continue;
            }
            let k = t.next().unwrap().parse::<usize>().unwrap();
            let y = t.next().unwrap().parse::<i64>().unwrap();
            assert!(t.next().is_none() && v.insert(k, y).is_none());
        }
        let n = self.e.len();
        let fee = |k: usize| v.get(&k).copied().unwrap_or(0);
        let extra = std::fs::read(extras).unwrap();
        assert_eq!(extra.len(), 4 * (58000000 + 2 * n));
        let amount =
            |k: usize| i32::from_le_bytes(extra[4 * k..4 * k + 4].try_into().unwrap()) as i64;
        let earn = std::fs::read(singles).unwrap();
        assert_eq!(earn.len(), 8 * n);
        let increment = |u: u32| {
            let k = 4 * u as usize;
            den * i64::from(i32::from_le_bytes(earn[k..k + 4].try_into().unwrap()))
        };
        let mut supplemented = 0usize;
        let mut hits = [0usize; 2];
        let bonus = |j: usize| if on[j] { fee(j) - 1657500 * den } else { 0 };
        let mut buckets = HashMap::<E, Vec<(usize, usize)>>::new();
        let mut value = Vec::with_capacity(2 * n);
        for (j, &e) in self.e.iter().enumerate() {
            for (side, c) in [self.left[j], j].into_iter().enumerate() {
                let x = if self.e[c][2] == BL {
                    CAP * den
                } else {
                    let k = 2 * j + side;
                    let forward = if on[j] {
                        fee(210000000 + k)
                    } else {
                        den * amount(58000000 + k)
                    };
                    let q = i64::from(i32::from_le_bytes(
                        earn[4 * k..4 * k + 4].try_into().unwrap(),
                    ));
                    hits[usize::from(on[j])] += usize::from(q != 0);
                    2 * (den * (DELTA + self.x[c].max(0) + q) + forward) - CAP * den
                };
                value.push(x + bonus(j));
            }
            let (h, opts) = self.charts(e);
            for a in opts {
                buckets.entry(h).or_default().push((j, a));
            }
        }
        println!("supplemented singleton sides {hits:?}");
        let mut raw = 0;
        let mut edges = Vec::<(u32, u32, i64)>::new();
        let mut counts = [0usize; 3];
        for (i, &e) in self.e.iter().enumerate() {
            let (h, a) = self.charts(x(e));
            let t = self.f.inv[a[0]] as usize;
            for &(j, b) in buckets.get(&h).into_iter().flatten() {
                let g = self.f.p[t][b] as usize;
                let key = (i, j, g);
                let rev = self.flip(key);
                if key > rev {
                    continue;
                }
                raw += 1;
                if !self.facing(key) {
                    continue;
                }
                let (p, tag) = self.table.get(&key).copied().unwrap_or_default();
                let fixed = key == rev && g < 48;
                for after in [true, false] {
                    if e[if after { 2 } else { 0 }] == BL {
                        continue;
                    }
                    let (u, hx) = self.quote(i, after, tag);
                    let (w, hy) = self.quote(j, after == (g >= 48), tag);
                    let f = hx + hy + if after { p } else { -p };
                    let k = 2 * raw + usize::from(!fixed && !after);
                    let n = usize::from(on[i]) + usize::from(on[j]);
                    counts[n] += 1;
                    let y = match n {
                        0 => amount(k) * den,
                        1 => (amount(k) - 1) * den,
                        2 => fee(300000000 + k),
                        _ => unreachable!(),
                    };
                    let radial = increment(u) + increment(w);
                    supplemented += usize::from(radial != 0);
                    let cost = 2 * ((f.max(0) + DELTA - CAP) * den + y + radial)
                        + bonus((u / 2) as usize)
                        + bonus((w / 2) as usize);
                    edges.push((u, w, cost));
                    if key != rev {
                        edges.push((w, u, cost));
                    }
                }
            }
        }
        assert_eq!(raw, 28997078);
        println!("supplemented two-low sides {supplemented}");
        println!(
            "units {den} raw {raw} sides {counts:?} directed {}",
            edges.len()
        );
        for k in 1..=100 {
            let mut now = value.clone();
            for &(i, j, x) in &edges {
                now[i as usize] = now[i as usize].max(x + value[(j ^ 1) as usize]);
            }
            let hits = value.iter().zip(&now).filter(|(x, y)| x != y).count();
            println!("round {k} raised {hits}");
            value = now;
            if hits == 0 {
                break;
            }
        }
        for &(i, j, x) in &edges {
            assert!(value[i as usize] >= x + value[(j ^ 1) as usize]);
        }
        for marks in 0..3 {
            let (f, j) = (0..n)
                .filter(|&j| usize::from(!self.tt(j)) + usize::from(self.qq(j)) == marks)
                .map(|j| (value[2 * j] + value[2 * j + 1], j))
                .max()
                .unwrap();
            println!("marks {marks} peak {f} at {j} slack {}", 2 * CAP * den - f);
            assert!(f <= 2 * CAP * den);
        }
    }
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    let mut m = Model {
        f: Group::new(),
        fit: Fit::new(),
        e: vec![],
        left: vec![],
        right: vec![],
        x: vec![],
        ang: HashMap::new(),
        table: HashMap::new(),
    };
    let mut slots = lines(&format!("{}/slots.txt", args[2]));
    let mut cnt = 0;
    let mut on = vec![];
    let ids = lines(&args[3])
        .map(|s| s.parse::<usize>().unwrap())
        .collect::<HashSet<_>>();
    assert_eq!(ids.len(), 877);
    for s in lines(&format!("{}/low.txt", args[1])) {
        let (_, v) = owner(&s);
        let n = v.len();
        let b = m.e.len();
        cnt += 1;
        m.e.extend(m.f.f.ring(&v));
        for i in 0..n {
            let [x, _] = nums::<2>(&slots.next().unwrap());
            m.x.push(x);
            on.push(ids.contains(&(cnt - 1)));
            m.right.push(b + (i + 1) % n);
            m.left.push(b + (i + n - 1) % n);
        }
    }
    assert!(slots.next().is_none());
    assert_eq!((cnt, m.e.len()), (104290, 654907));
    for s in lines(&format!("{}/pairs.txt", args[2])) {
        let [u, v, h, p, l] = nums::<5>(&s);
        let key = (u as usize, v as usize, h as usize);
        assert!(key <= m.flip(key));
        if key == m.flip(key) && h < 48 {
            assert_eq!(p, 0)
        }
        assert!(m.table.insert(key, (p, l as usize)).is_none());
    }
    for s in lines(&format!("{}/gamma.txt", args[2])) {
        let [i, l, r, x] = nums::<4>(&s);
        assert!(
            m.ang
                .insert((i as usize, l as usize, r as usize), x)
                .is_none()
        );
    }
    println!(
        "low {cnt} slots {} pair fees {} gamma {}",
        m.e.len(),
        m.table.len(),
        m.ang.len()
    );

    m.run(&on, &args[4], &args[5], &args[6]);
    println!("PASS");
}
