//! Checks of the angular prices, supported at low slots and at low-low contacts.
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader};
pub const U: i64 = 2395008;
pub const BUDGET: i64 = 390200;
pub const MARK: u16 = 1296;
pub fn margin(n: usize) -> i64 {
    BUDGET + 37000 * (n as i64 - 6)
}
pub fn input(folder: &str, name: &str) -> impl Iterator<Item = String> {
    BufReader::new(File::open(format!("{folder}/{name}.txt")).unwrap())
        .lines()
        .map(Result::unwrap)
}
pub fn numbers<const N: usize>(s: &str) -> [i64; N] {
    let mut p = s.split_ascii_whitespace();
    let a = std::array::from_fn(|_| p.next().unwrap().parse().unwrap());
    assert!(p.next().is_none());
    a
}
pub fn record(s: &str) -> ([i64; 5], Vec<u16>) {
    let mut p = s.split_ascii_whitespace();
    let meta = std::array::from_fn(|_| p.next().unwrap().parse().unwrap());
    let v = p.map(|x| x.parse::<u16>().unwrap()).collect::<Vec<_>>();
    let n = v.len() / 2;
    assert!((4..=24).contains(&n));
    assert_eq!(v.len(), 2 * n);
    for t in v.chunks_exact(2) {
        assert!(t[0] < MARK && t[1] <= MARK);
    }
    (meta, v)
}
pub struct Book {
    pub x: Vec<i64>,
    pub z: Vec<i64>,
    pub mark: Vec<bool>,
    rates: HashMap<(usize, usize, bool), (i64, u32)>,
    gamma: HashMap<usize, HashMap<(u32, u32), i64>>,
    states: Vec<Vec<u32>>,
    pub prev: Vec<usize>,
    pub next: Vec<usize>,
}
impl Book {
    pub fn read(dir: &str) -> Self {
        let mut prev = vec![];
        let mut next = vec![];
        let mut mark = vec![];
        let mut ranges = vec![];
        for l in input(dir, "low") {
            let (_, v) = record(&l);
            let n = v.len() / 2;
            let base = mark.len();
            for k in 0..n {
                prev.push(base + (k + n - 1) % n);
                next.push(base + (k + 1) % n);
                mark.push(v[2 * k + 1] == MARK);
            }
            ranges.push(base..base + n);
        }
        let m = mark.len();
        assert_eq!(ranges.len(), 93252);
        assert_eq!(m, 583774);
        let mut x = Vec::new();
        let mut z = Vec::new();
        for (j, line) in input(dir, "slots").enumerate() {
            let [a, b] = numbers(&line);
            assert!(a <= if mark[j] { 8000000 } else { 57000000 });
            assert!(a >= -2000000000);
            let cap = match (mark[prev[j]], mark[j]) {
                (true, true) => 0,
                (false, false) => 38000000,
                _ => 14500000,
            };
            assert!((-cap..=cap).contains(&b));
            x.push(a);
            z.push(b);
        }
        assert_eq!(x.len(), m);
        let mut rates = HashMap::new();
        let mut labels = HashSet::new();
        let mut states = vec![vec![0]; m];
        for l in input(dir, "pairs") {
            let [a, b, f, p, k] = numbers(&l);
            let a = usize::try_from(a).unwrap();
            let b = usize::try_from(b).unwrap();
            let k = u32::try_from(k).unwrap();
            assert!(a <= b && b < m && (f == 0 || f == 1));
            assert!(a < b || f == 1);
            for after in [false, true] {
                let i = if after { a } else { prev[a] };
                let j = if after == (f == 1) { b } else { prev[b] };
                assert_eq!(mark[i], mark[j]);
                let cap = if mark[i] { 20000000 } else { 60000000 };
                assert!(if after { p >= -cap } else { p <= cap });
            }
            if k != 0 {
                assert!(labels.insert(k));
                states[a].push(k);
                if b != a {
                    states[b].push(k);
                }
            }
            assert!(rates.insert((a, b, f == 1), (p, k)).is_none());
        }
        let mut gamma = HashMap::<usize, HashMap<(u32, u32), i64>>::new();
        for l in input(dir, "gamma") {
            let [j, a, b, y] = numbers(&l);
            let j = usize::try_from(j).unwrap();
            let a = u32::try_from(a).unwrap();
            let b = u32::try_from(b).unwrap();
            assert!(j < m && a <= b && b > 0);
            let feasible = |u, v| states[j].contains(&u) && states[next[j]].contains(&v);
            assert!(feasible(a, b) || feasible(b, a));
            assert!(y <= if mark[j] { 8000000 } else { 60000000 });
            assert!(y >= -2000000000);
            assert!(gamma.entry(j).or_default().insert((a, b), y).is_none());
        }
        let count = gamma.values().map(HashMap::len).sum::<usize>();
        println!(
            "slots {m} listed pairs {} tags {} dependent costs {count}",
            rates.len(),
            labels.len()
        );
        assert_eq!((rates.len(), labels.len(), count), (837433, 928, 16319));
        let book = Self {
            x,
            z,
            mark,
            rates,
            gamma,
            states,
            prev,
            next,
        };
        for slots in ranges {
            for i in slots {
                for &a in &book.states[i] {
                    for &b in &book.states[book.next[i]] {
                        let _ = book.turn(i, a, b);
                    }
                }
            }
        }
        book
    }
    // Return the amount to add on this side and the contact tag.
    #[inline]
    pub fn side(&self, a: usize, b: usize, same: bool, after: bool) -> (i64, u32) {
        let k = (a.min(b), a.max(b), same);
        let (p, t) = self.rates.get(&k).copied().unwrap_or_default();
        let cost = if if a <= b { after } else { after == same } {
            -p
        } else {
            p
        };
        (cost, t)
    }
    #[inline]
    pub fn turn(&self, i: usize, p: u32, q: u32) -> i64 {
        if p == 0 && q == 0 {
            return self.x[i];
        }
        self.gamma
            .get(&i)
            .map_or(self.x[i], |t| t[&(p.min(q), p.max(q))])
    }
    pub fn minimum(&self, start: usize, n: usize) -> (i64, usize) {
        let first = (start..start + n)
            .min_by_key(|&j| self.states[j].len())
            .unwrap();
        let mut least = i64::MAX;
        let mut count = 0;
        for &root in &self.states[first] {
            let mut costs = vec![(root, 0i64)];
            let mut i = first;
            loop {
                let j = self.next[i];
                let mut updated = vec![];
                for &y in &self.states[j] {
                    if j == first && y != root {
                        continue;
                    }
                    let mut best = i64::MAX;
                    for &(x, amount) in &costs {
                        best = best.min(amount + self.turn(i, x, y));
                        count += 1;
                    }
                    updated.push((y, best));
                }
                if j == first {
                    assert_eq!(updated.len(), 1);
                    least = least.min(updated[0].1);
                    break;
                }
                costs = updated;
                i = j;
            }
        }
        (least, count)
    }
}
