//! Shared input and orientation rules for angular charges.
#![allow(dead_code)]
use std::{
    collections::HashMap,
    fs::File,
    io::{BufRead, BufReader},
};
pub const U: i64 = 2_395_008;
pub const BUDGET: i64 = 30;
pub const BL: u16 = 1296;
pub fn input(dir: &str, name: &str) -> impl Iterator<Item = String> {
    BufReader::new(File::open(format!("{dir}/{name}.txt")).unwrap())
        .lines()
        .map(Result::unwrap)
}
pub fn record(s: &str) -> ([i64; 5], Vec<u16>) {
    let mut v = s.split_whitespace();
    let h = std::array::from_fn(|_| v.next().unwrap().parse().unwrap());
    let w: Vec<u16> = v.map(|j| j.parse().unwrap()).collect();
    assert!(w.len() % 2 == 0 && (8..=48).contains(&w.len()));
    (h, w)
}
pub fn row<const N: usize>(s: &str) -> [i64; N] {
    let mut args = s.split_whitespace();
    let a = std::array::from_fn(|_| args.next().unwrap().parse().unwrap());
    assert!(args.next().is_none());
    a
}
pub fn idx(x: i64) -> usize {
    usize::try_from(x).unwrap()
}
pub type Plate = [usize; 3];
pub struct Group {
    pub mul: [[usize; 96]; 96],
    pub inv: [usize; 96],
}
impl Group {
    pub fn new() -> Self {
        let mut signed = vec![];
        for x in 0..6usize {
            for y in 0..6usize {
                for z in 0..6usize {
                    if x / 2 != y / 2 && x / 2 != z / 2 && y / 2 != z / 2 {
                        signed.push([x, x ^ 1, y, y ^ 1, z, z ^ 1]);
                    }
                }
            }
        }
        let mul: [[usize; 96]; 96] = std::array::from_fn(|i| {
            std::array::from_fn(|j| {
                let v = signed[j % 48].map(|w| signed[i % 48][w]);
                let h = signed.iter().position(|&u| v == u).unwrap();
                h + 48 * ((i / 48) ^ (j / 48))
            })
        });
        let inv = std::array::from_fn(|i| mul[i].iter().position(|&v| v == 0).unwrap());
        Self { mul, inv }
    }
    pub fn other(&self, [i, j, h]: Plate) -> Plate {
        [j, i, self.inv[h]]
    }
}
pub struct Book {
    pub x: Vec<i64>,
    pub z: Vec<i64>,
    pub prev: Vec<usize>,
    pub next: Vec<usize>,
    pub gamma: HashMap<[usize; 3], i64>,
    pub pairs: HashMap<Plate, (i64, usize)>,
    pub group: Group,
}
impl Book {
    pub fn read(dir: &str) -> Self {
        let group = Group::new();
        let (mut x, mut z, mut prev, mut next) = (vec![], vec![], vec![], vec![]);
        for line in input(dir, "slots") {
            let [cost, v] = row(&line);
            assert!(cost.abs() <= 1_000_000_000 && v.abs() <= 38_000_000);
            x.push(cost);
            z.push(v);
        }
        for line in input(dir, "low") {
            let (_, v) = record(&line);
            let d = v.len() / 2;
            let l = prev.len();
            for j in 0..d {
                prev.push(l + (j + d - 1) % d);
                next.push(l + (j + 1) % d);
            }
        }
        assert_eq!(x.len(), 654907);
        assert_eq!(x.len(), prev.len());
        let mut pairs = HashMap::new();
        for l in input(dir, "pairs") {
            let [i, j, g, p, t] = row(&l);
            let a = [i, j, g].map(idx);
            assert!(a[0] <= a[1] && a[1] < x.len() && a[2] < 96);
            let b = group.other(a);
            assert!(a <= b && p.abs() <= 50_000_000);
            if a == b && a[2] < 48 {
                assert_eq!(p, 0);
            }
            assert!(pairs.insert(a, (p, idx(t))).is_none());
        }
        let mut gamma = HashMap::new();
        for l in input(dir, "gamma") {
            let [i, p, q, v] = row(&l);
            assert!(
                idx(i) < x.len() && (p > 0 || q > 0) && v.abs() <= 1_000_000_000 && v <= 28_000_000
            );
            assert!(gamma.insert([i, p, q].map(idx), v).is_none());
        }
        Self {
            x,
            z,
            prev,
            next,
            gamma,
            pairs,
            group,
        }
    }
    pub fn side(&self, a: Plate, after: bool) -> (i64, usize) {
        let b = self.group.other(a);
        let (amount, k) = self.pairs.get(&a.min(b)).copied().unwrap_or_default();
        let plus = after ^ (b < a && a[2] < 48);
        (if plus { amount } else { -amount }, k)
    }
    pub fn turn(&self, i: usize, p: usize, q: usize) -> i64 {
        if p == 0 && q == 0 {
            self.x[i]
        } else {
            self.gamma[&[i, p, q]]
        }
    }
    pub fn end(&self, i: usize, t: usize, after: bool) -> i64 {
        if after {
            self.turn(i, t, 0)
        } else {
            self.turn(self.prev[i], 0, t)
        }
    }
}
