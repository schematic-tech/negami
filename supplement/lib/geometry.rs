// Common cyclic slots and changes of frame for the table builders.
use std::{
    collections::HashSet,
    fs::File,
    io::{BufRead, BufReader},
};

#[path = "turns/support.rs"]
mod support;
type U = usize;
use support::{Dict, N};
const ROOT: &str = ".";
type E = [u16; 6];
const BL: u16 = N as u16;
fn x([a, b, c, d, e, f]: E) -> E {
    [d, e, f, a, b, c]
}
fn path(s: &str) -> String {
    format!("{}/{}", std::env::args().nth(1).unwrap(), s)
}
fn lines(_: &str, s: &str) -> impl Iterator<Item = String> + use<> {
    BufReader::new(File::open(path(s)).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn input(s: &str) -> impl Iterator<Item = Vec<i64>> + use<> {
    lines(".", s).map(|l| {
        l.split_ascii_whitespace()
            .map(|v| v.parse().unwrap())
            .collect()
    })
}
fn bytes(s: &str) -> Vec<u8> {
    std::fs::read(path(s)).unwrap()
}
fn word<const K: usize>(b: &[u8]) -> [u16; K] {
    std::array::from_fn(|i| u16::from_le_bytes(b[2 * i..2 * i + 2].try_into().unwrap()))
}
fn row<const K: usize>(b: &[u8]) -> [i32; K] {
    std::array::from_fn(|i| i32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap()))
}
struct Nat {
    who: Vec<usize>,
    prev: Vec<usize>,
    next: Vec<usize>,
    q: Vec<bool>,
    selected: Vec<usize>,
}
impl Nat {
    fn make() -> Self {
        let mut r = Self {
            who: vec![],
            prev: vec![],
            next: vec![],
            q: vec![],
            selected: vec![],
        };
        let selected = input("selected.txt")
            .map(|v| v[0] as usize)
            .collect::<HashSet<_>>();
        for (i, l) in input("below").enumerate() {
            let k = r.who.len();
            let n = (l.len() - 5) / 2;
            for j in 0..n {
                r.who.push(i);
                r.prev.push(k + (j + n - 1) % n);
                r.next.push(k + (j + 1) % n);
                r.q.push(l[6 + 2 * j] == BL as i64);
                if selected.contains(&i) {
                    r.selected.push(k + j);
                }
            }
        }
        assert_eq!((r.who.len(), r.selected.len()), (654907, 87243));
        r
    }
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
fn records(c: &Charts, row: &[i64]) -> Vec<E> {
    let words = row[5..]
        .iter()
        .map(|&v| u16::try_from(v).unwrap())
        .collect::<Vec<_>>();
    (0..words.len() / 2).map(|i| record(c, &words, i)).collect()
}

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
