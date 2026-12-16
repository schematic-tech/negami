//! Local chart and reversal checks for owner-unrestricted-closed-prices.
//! The inputs are the public closed register and the sparse rational prices.
#[path = "../../lib/turns/support.rs"]
mod support;
use std::fs::File;
use std::io::{BufRead, BufReader, Read};

type Chart = usize;
type Key = (u32, u32, Chart);
struct Group {
    mul: [[Chart; 96]; 96],
    inv: [Chart; 96],
}

fn reflected(g: Chart) -> bool {
    g >= 48
}
impl Group {
    fn new() -> Self {
        let d = support::Dict::new();
        for k in 0..support::N {
            let star = d.inv[k] as usize;
            let letters = d.words[k]
                .iter()
                .rev()
                .map(|&(a, b)| (b, a))
                .collect::<Vec<_>>();
            assert_eq!(d.words[star], letters);
            assert_eq!(d.inv[star] as usize, k);
            for map in &d.maps {
                assert_eq!(d.inv[map[k] as usize], map[star]);
                assert_eq!(d.rev[map[k] as usize], map[d.rev[k] as usize]);
            }
        }
        // Construct the permutations directly on the six labels using singleton tiles.
        let mut labels = [[u8::MAX; 6]; 48];
        for (n, word) in d.words.iter().enumerate() {
            if let &[(x, y)] = word.as_slice() {
                for (idx, map) in d.maps.iter().enumerate() {
                    let &[(a, b)] = d.words[map[n] as usize].as_slice() else {
                        panic!()
                    };
                    for (i, v) in [(x, a), (y, b)] {
                        let q = &mut labels[idx][i as usize];
                        if *q != u8::MAX {
                            assert_eq!(*q, v);
                        }
                        *q = v;
                    }
                }
            }
        }
        assert_eq!(labels[0], [0, 1, 2, 3, 4, 5]);
        let mut mul = [[0; 96]; 96];
        for (i, p) in labels.iter().enumerate() {
            for k in 0..6 {
                assert_eq!(p[k ^ 1], p[k] ^ 1);
            }
            assert!(!labels[..i].contains(p));
            for (j, q) in labels.iter().enumerate() {
                let product = q.map(|n| p[n as usize]);
                let s = labels.iter().position(|r| r == &product).unwrap();
                for n in 0..support::N {
                    assert_eq!(d.maps[s][n], d.maps[i][d.maps[j][n] as usize]);
                }
                for x in 0..2 {
                    for y in 0..2 {
                        mul[48 * x + i][48 * y + j] = 48 * (x ^ y) + s;
                    }
                }
            }
        }
        let inv = std::array::from_fn(|g| mul[g].iter().position(|&h| h == 0).unwrap());
        for (g, &h) in inv.iter().enumerate() {
            assert_eq!(mul[h][g], 0);
        }
        Self { mul, inv }
    }

    // Return the smaller diagonal and a mask of all available first-end slots.
    // Bit 0 denotes the slot following the turn, bit 1 the slot preceding it.
    fn diagonal(&self, u: u32, v: u32, g: Chart, h: Chart) -> (Key, u8) {
        let a = self.mul[self.inv[g]][h];
        let f = (u, v, a);
        let b = (v, u, self.inv[a]);
        let left = 1u8 << usize::from(reflected(g));
        let right = 1u8 << usize::from(!reflected(h));
        let mask = (if f <= b { left } else { 0 }) | (if b <= f { right } else { 0 });
        (f.min(b), mask)
    }
    fn checks(&self) {
        let mut bins = [0; 3];
        for g in 0..96 {
            for h in 0..96 {
                // At the first other turn the spoke's after side is used exactly
                // for reflected g. Check the complementary side on the third edge.
                let a = self.mul[self.inv[g]][h];
                let arrive = |after: bool, q: Chart| after == reflected(q);
                assert_eq!(self.mul[g][a], h);
                assert_eq!(arrive(!arrive(true, g), a), !arrive(false, h));
                for t in 0..96 {
                    // Let t take the root frame to the opposite root frame.
                    let tg = self.mul[t][g];
                    let th = self.mul[t][h];
                    for (u, v) in [(0, 0), (0, 1), (1, 0)] {
                        let (key, bits) = self.diagonal(u, v, g, h);
                        let (other, flip) = if reflected(t) {
                            self.diagonal(u, v, tg, th)
                        } else {
                            self.diagonal(v, u, th, tg)
                        };
                        assert_eq!(key, other);
                        assert_eq!(flip, (bits >> 1) | ((bits & 1) << 1));
                        let tie = key.0 == key.1 && key.2 == self.inv[key.2];
                        assert_eq!(bits == 3, tie && !reflected(key.2));
                        bins[if !tie {
                            0
                        } else if bits == 3 {
                            1
                        } else {
                            2
                        }] += 1;
                    }
                }
            }
        }
        println!("ordered, direct tie, reflected tie {bins:?}");
    }
}
const NC: usize = 28_997_079;
fn register(g: &Group, dir: &str, prices: &str) {
    let mut priced = vec![false; NC];
    let mut amounts = BufReader::new(File::open(prices).unwrap())
        .lines()
        .map(Result::unwrap);
    assert_eq!(amounts.next().unwrap(), "179625600000");
    for line in amounts {
        if let Some(row) = line.strip_prefix("p ") {
            let mut words = row.split_ascii_whitespace();
            let id = words.next().unwrap().parse::<usize>().unwrap();
            let x = words.next().unwrap().parse::<i128>().unwrap();
            assert!(id > 0 && words.next().is_none());
            priced[id] = x != 0;
        }
    }
    let mut e = BufReader::new(File::open(format!("{dir}/wide.edges")).unwrap());
    let mut a = BufReader::new(File::open(format!("{dir}/wide.sides")).unwrap());
    let edge = |f: &mut BufReader<File>| {
        let mut z = [0; 12];
        f.read_exact(&mut z).unwrap();
        std::array::from_fn::<_, 3, _>(|k| u32::from_le_bytes(z[4 * k..][..4].try_into().unwrap()))
    };
    assert_eq!(edge(&mut e), [104290, 654907, NC as u32]);
    let mut count = 0;
    let mut direct = [0; 4];
    let mut mirror = [0; 4];
    let mut nonzero = [0; 4];
    let mut differing = [0; 4];
    for (n, paid) in priced.into_iter().enumerate() {
        let [i, j, f] = edge(&mut e);
        let mut b = [0; 16];
        a.read_exact(&mut b).unwrap();
        let s0 = i64::from_le_bytes(b[..8].try_into().unwrap());
        let s1 = i64::from_le_bytes(b[8..].try_into().unwrap());
        if n == 0 {
            assert_eq!([i, j, f], [0; 3]);
            continue;
        }
        let q = (f / 8) as usize;
        let mark = (f & 3) as usize;
        let fixed = i == j && g.inv[q] == q;
        assert_eq!(f & 4 != 0, fixed && !reflected(q));
        if s0 == i64::MAX {
            assert!(!paid);
            continue;
        }
        count += 1;
        if !fixed {
            continue;
        }
        if !reflected(q) {
            assert!(!paid);
            assert_eq!(s0, s1);
            assert!(mark == 0 || mark == 3);
            direct[mark] += 1;
        } else {
            mirror[mark] += 1;
            nonzero[mark] += usize::from(paid);
            differing[mark] += usize::from(s0 != s1);
        }
    }
    assert!(e.fill_buf().unwrap().is_empty() && a.fill_buf().unwrap().is_empty());
    println!("eligible {count}");
    println!("fixed direct by mark bits {direct:?}");
    println!("fixed reflected by mark bits {mirror:?}");
    println!("reflected with nonzero price {nonzero:?}");
    println!("reflected with unequal base sides {differing:?}");
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    let g = Group::new();
    g.checks();
    register(&g, &args[1], &args[2]);
    println!("PASS");
}
