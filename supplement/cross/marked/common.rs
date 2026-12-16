use std::collections::{HashMap as Map, HashSet as Set};
type Z = i128;
type E = [u16; 6];
const BL: u16 = 1296;
fn x(a: E) -> E {
    [a[3], a[4], a[5], a[0], a[1], a[2]]
}
fn txt(name: &str) -> String {
    std::fs::read_to_string(name).unwrap_or_else(|e| panic!("cannot read {name}: {e}"))
}
fn nums(s: &str) -> Vec<i64> {
    s.split(|c: char| !c.is_ascii_digit() && c != '-')
        .filter(|t| !t.is_empty())
        .map(|t| t.parse().unwrap())
        .collect()
}
fn load_dic() -> Vec<Vec<(u8, u8)>> {
    txt("dictionary.tsv")
        .lines()
        .enumerate()
        .map(|(i, l)| {
            let a = nums(l.split_once('[').unwrap().1.split_once(']').unwrap().0);
            assert!(a.len() % 2 == 0);
            assert_eq!(nums(l)[0], i as i64);
            a.chunks(2).map(|r| (r[0] as u8, r[1] as u8)).collect()
        })
        .collect()
}
struct Globe {
    words: Vec<Vec<(u8, u8)>>,
    p: Vec<Vec<u16>>,
    inv: Vec<usize>,
    bar: Vec<u16>,
    star: Vec<u16>,
}
impl Globe {
    fn new() -> Self {
        let words = load_dic();
        assert_eq!(words.len(), BL as usize);
        let id: Map<_, _> = words
            .iter()
            .enumerate()
            .map(|(i, w)| (w.clone(), i as u16))
            .collect();
        let mut sym = vec![];
        for a in [
            [0, 2, 4],
            [0, 4, 2],
            [2, 0, 4],
            [2, 4, 0],
            [4, 0, 2],
            [4, 2, 0],
        ] {
            for bits in 0..8u8 {
                let r: [u8; 6] =
                    std::array::from_fn(|i| a[i / 2] ^ (bits >> (i / 2) & 1) ^ ((i % 2) as u8));
                sym.push(r);
            }
        }
        sym.sort();
        assert_eq!(sym.len(), 48);
        let inverse: Vec<_> = sym
            .iter()
            .map(|q| {
                sym.iter()
                    .position(|p| (0..6).all(|i| p[q[i] as usize] as usize == i))
                    .unwrap()
            })
            .collect();
        let mut inv = inverse.clone();
        inv.extend(inverse.iter().map(|&j| j + 48));
        let mut p = vec![];
        for q in sym {
            let mut row: Vec<_> = words
                .iter()
                .map(|w| {
                    id[&w
                        .iter()
                        .map(|&(a, b)| (q[a as usize], q[b as usize]))
                        .collect::<Vec<_>>()]
                })
                .collect();
            row.push(BL);
            p.push(row);
        }
        let mut bar: Vec<_> = words
            .iter()
            .map(|w| id[&w.iter().cloned().rev().collect::<Vec<_>>()])
            .collect();
        let mut star: Vec<_> = words
            .iter()
            .map(|w| id[&w.iter().rev().map(|&(x, y)| (y, x)).collect::<Vec<_>>()])
            .collect();
        for (j, l) in txt("dictionary.tsv").lines().enumerate() {
            assert_eq!(star[j], nums(l)[1] as u16)
        }
        bar.push(BL);
        star.push(BL);
        Self {
            words,
            p,
            inv,
            bar,
            star,
        }
    }
    fn chart(&self, a: E, g: usize) -> E {
        let h = if g < 48 {
            a
        } else {
            [a[2], a[1], a[0], a[5], a[4], a[3]].map(|i| self.bar[i as usize])
        };
        h.map(|i| self.p[g % 48][i as usize])
    }
    fn rev(&self, a: E) -> E {
        x(self.chart(a, 48))
    }
    fn ring(&self, t: &[i64]) -> Vec<E> {
        assert!(t.len() % 2 == 0 && t.len() >= 8 && t.len() <= 48);
        let n = t.len() / 2;
        let y = |i: usize| t[2 * (i % n) + 1] as u16;
        let z = |i: usize| t[2 * (i % n)] as u16;
        (0..n)
            .map(|i| {
                let l = i + n - 1;
                let r = i + 1;
                [
                    if y(l) == BL { BL } else { z(l) },
                    z(i),
                    if y(i) == BL { BL } else { z(r) },
                    y(i),
                    self.star[z(i) as usize],
                    self.star[y(l) as usize],
                ]
            })
            .collect()
    }
}
const BFILE: &str = "below";
const HFILE: &str = "high.txt";
const ACTIVE: &str = "active";
const FEES: &str = "initial.txt";
const SLOTS: &str = "slots.txt";
const PAIRS: &str = "pairs.txt";
const D0: Z = 199584000000000;
const C5: Z = 389897680506708;
const U: Z = 2395008;
const QUAD_ALLOWANCE: Z = 87041200000;
const UNIT: Z = 179625600000;
const DEN: Z = 28800000;
