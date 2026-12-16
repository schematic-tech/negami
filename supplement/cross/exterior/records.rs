// Literal crossing words, the 96 charts and cyclic records. The map on a
// reflected word reverses the crossings, preserving its two coordinates.
use std::collections::{HashMap as Map, HashSet as Set};
use std::fs::{File, read};
use std::io::{BufRead, BufReader};
type Rec = [u16; 6];
const BL: u16 = 1296;
fn lines(f: &str) -> impl Iterator<Item = String> + use<> {
    BufReader::new(File::open(f).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn rows(f: &str) -> impl Iterator<Item = Vec<i64>> + use<> {
    lines(f).map(|s| s.split_whitespace().map(|t| t.parse().unwrap()).collect())
}
fn ints(f: &str) -> Vec<i64> {
    let b = read(f).unwrap();
    assert_eq!(b.len() % 4, 0);
    b.chunks_exact(4)
        .map(|x| i32::from_le_bytes(x.try_into().unwrap()) as i64)
        .collect()
}
fn exch([a, b, c, d, e, f]: Rec) -> Rec {
    [d, e, f, a, b, c]
}
struct Group {
    maps: Vec<Vec<u16>>,
    comp: [[usize; 96]; 96],
    inv: [usize; 96],
    star: Vec<u16>,
}
impl Group {
    fn new(dictionary: &str) -> Self {
        let words: Vec<Vec<(usize, usize)>> = lines(dictionary)
            .map(|s| {
                let nums: Vec<usize> = s
                    .split_once('[')
                    .unwrap()
                    .1
                    .split_once(']')
                    .unwrap()
                    .0
                    .split(|c: char| !c.is_ascii_digit())
                    .filter(|s| !s.is_empty())
                    .map(|t| t.parse().unwrap())
                    .collect();
                nums.chunks_exact(2).map(|v| (v[0], v[1])).collect()
            })
            .collect();
        let ix: Map<_, _> = words
            .iter()
            .enumerate()
            .map(|(i, w)| (w.clone(), i as u16))
            .collect();
        assert_eq!(words.len(), BL as usize);
        assert_eq!(ix.len(), words.len());
        let mut perms = vec![];
        for a in 0usize..6 {
            for b in 0usize..6 {
                for c in 0usize..6 {
                    let mut p = [a, a ^ 1, b, b ^ 1, c, c ^ 1];
                    let q = p;
                    p.sort();
                    if p == [0, 1, 2, 3, 4, 5] {
                        perms.push(q);
                    }
                }
            }
        }
        let mut map = vec![];
        for q in 0..96 {
            let perm = perms[q % 48];
            let mut m = Vec::new();
            for w in &words {
                let mut p = w
                    .iter()
                    .map(|&(a, b)| (perm[a], perm[b]))
                    .collect::<Vec<_>>();
                if q >= 48 {
                    p.reverse();
                }
                m.push(ix[&p]);
            }
            m.push(BL);
            map.push(m);
        }
        let mut star = words
            .iter()
            .map(|w| ix[&w.iter().rev().map(|&(a, b)| (b, a)).collect::<Vec<_>>()])
            .collect::<Vec<_>>();
        star.push(BL);
        let comp: [[usize; 96]; 96] = std::array::from_fn(|i| {
            std::array::from_fn(|j| {
                let r = perms[j % 48].map(|k| perms[i % 48][k]);
                perms.iter().position(|&p| p == r).unwrap() + 48 * ((i / 48) ^ (j / 48))
            })
        });
        let inv = std::array::from_fn(|i| comp[i].iter().position(|&p| p == 0).unwrap());
        Group {
            maps: map,
            star,
            comp,
            inv,
        }
    }
    fn act(&self, h: usize, mut e: Rec) -> Rec {
        if h >= 48 {
            e.swap(0, 2);
            e.swap(3, 5);
        }
        e.map(|i| self.maps[h][i as usize])
    }
}
fn readrow(z: &[i64], g: &Group) -> Vec<Rec> {
    let n = (z.len() - 5) / 2;
    assert_eq!(2 * n + 5, z.len());
    let mut p = Vec::new();
    for i in 0..n {
        let prev = (i + n - 1) % n;
        let t = |j: usize| u16::try_from(z[5 + 2 * j]).unwrap();
        let y = |j: usize| u16::try_from(z[6 + 2 * j]).unwrap();
        assert!(t(i) < BL && y(i) <= BL);
        p.push([
            if y(prev) == BL { BL } else { t(prev) },
            t(i),
            if y(i) == BL { BL } else { t((i + 1) % n) },
            y(i),
            g.star[t(i) as usize],
            g.star[y(prev) as usize],
        ]);
    }
    p
}
