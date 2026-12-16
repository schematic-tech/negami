// Recheck all physical contact masks from the word and window tables alone.
// Does not use the implementation of the ledger or the owner enumeration.
// Arguments are the directory from generators/language/build.rs
// and the directory holding below, wide.edges, wide.sides, pairs.txt, gamma.txt.
use std::{
    collections::HashMap,
    env,
    fs::{File, read},
    io::{BufRead, BufReader},
    path::Path,
};
type W = u16;
const BL: W = 1296;
fn rows(file: &Path) -> impl Iterator<Item = String> + use<> {
    BufReader::new(File::open(file).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn tokens(s: &str) -> Vec<i64> {
    s.split_whitespace()
        .map(|w| w.parse::<i64>().unwrap())
        .collect()
}
struct Index<const N: usize> {
    entries: Vec<u64>,
    count: usize,
}
impl<const N: usize> Index<N> {
    fn at(&self, w: [W; N]) -> (usize, u64) {
        // Base 2048 with leading one. Hashing is only for placement.
        let label = w.into_iter().fold(1u64, |a, b| a * 2048 + u64::from(b));
        let m = self.entries.len().ilog2();
        let mut h = (label.wrapping_mul(0xb79a8fd273dd3645) >> (64 - m)) as usize;
        while self.entries[h] != 0 && self.entries[h] != label {
            h = (h + 1) & (self.entries.len() - 1);
        }
        (h, label)
    }
    fn contains(&self, w: [W; N]) -> bool {
        let (h, val) = self.at(w);
        self.entries[h] == val
    }
    fn expand(path: &Path, g: &[Vec<W>], bits: u32, count: usize) -> Self {
        let mut index = Self {
            entries: vec![0; 1 << bits],
            count: 0,
        };
        for line in rows(path) {
            let t: [W; N] = line
                .split_whitespace()
                .map(|s| s.parse().unwrap())
                .collect::<Vec<_>>()
                .try_into()
                .unwrap();
            for (n, a) in g.iter().enumerate() {
                let mut b = t.map(|x| a[x as usize]);
                if n >= 48 {
                    b.reverse()
                }
                let (i, l) = index.at(b);
                if index.entries[i] == 0 {
                    index.count += 1;
                    index.entries[i] = l;
                    assert!(index.count < index.entries.len())
                }
            }
        }
        assert_eq!(index.count, count);
        index
    }
}
struct Language {
    star: Vec<W>,
    g: Vec<Vec<W>>,
    inv: [usize; 96],
    triples: Index<3>,
    quads: Index<4>,
}
impl Language {
    fn new(path: &Path) -> Self {
        let mut words = vec![];
        let mut star = vec![];
        for line in rows(&path.join("dictionary.tsv")) {
            let a = line
                .split(|c: char| !c.is_ascii_digit())
                .filter(|t| !t.is_empty())
                .map(|s| s.parse::<u16>().unwrap())
                .collect::<Vec<_>>();
            assert_eq!(a[0] as usize, words.len());
            star.push(a[1]);
            words.push(a[2..a.len() - 3].to_vec());
        }
        let ids = words
            .iter()
            .enumerate()
            .map(|(i, w)| (w.clone(), i as W))
            .collect::<HashMap<_, _>>();
        assert_eq!(ids.len(), BL as usize);
        let mut perm = vec![];
        for i in 0..6 {
            for j in 0..6 {
                for k in 0..6 {
                    if i / 2 != j / 2 && i / 2 != k / 2 && j / 2 != k / 2 {
                        perm.push([i, i ^ 1, j, j ^ 1, k, k ^ 1]);
                    }
                }
            }
        }
        assert_eq!(perm.len(), 48);
        let mut g = vec![];
        for r in [false, true] {
            for p in &perm {
                let mut a = Vec::new();
                for w in &words {
                    let mut z = w.iter().map(|&x| p[x as usize]).collect::<Vec<W>>();
                    if r {
                        z.reverse();
                        for e in z.chunks_exact_mut(2) {
                            e.swap(0, 1)
                        }
                    }
                    a.push(ids[&z])
                }
                a.push(BL);
                g.push(a)
            }
        }
        star.push(BL);
        let inv = std::array::from_fn(|j| {
            g.iter()
                .position(|q| {
                    g[j].iter()
                        .enumerate()
                        .all(|(u, &v)| q[v as usize] == u as W)
                })
                .unwrap()
        });
        let triples = Index::expand(&path.join("fit3.tsv"), &g, 21, 1_200_816);
        let quads = Index::expand(&path.join("fit4.tsv"), &g, 25, 22_711_152);
        Self {
            star,
            g,
            inv,
            triples,
            quads,
        }
    }
    fn star_at(&self, v: W) -> W {
        self.star[v as usize]
    }
    fn fits(&self, [a, b, c, d]: [W; 4]) -> bool {
        assert!(b < BL && c < BL);
        match (a < BL, d < BL) {
            (false, false) => true,
            (true, false) => self.triples.contains([a, b, c]),
            (false, true) => self.triples.contains([b, c, d]),
            (true, true) => self.quads.contains([a, b, c, d]),
        }
    }
}
struct Slot {
    prev: usize,
    next: usize,
    t: W,
    y: W,
}
fn main() {
    let args = env::args().collect::<Vec<_>>();
    assert_eq!(args.len(), 3);
    let l = Language::new(Path::new(&args[1]));
    let d = Path::new(&args[2]);
    let mut slots = vec![];
    for s in rows(&d.join("below")) {
        let a = tokens(&s);
        let n = (a.len() - 5) / 2;
        let b = slots.len();
        assert_eq!(5 + 2 * n, a.len());
        assert!((4..=24).contains(&n));
        for i in 0..n {
            slots.push(Slot {
                prev: b + (i + n - 1) % n,
                next: b + (i + 1) % n,
                t: W::try_from(a[5 + 2 * i]).unwrap(),
                y: W::try_from(a[6 + 2 * i]).unwrap(),
            })
        }
    }
    assert_eq!(slots.len(), 654907);
    // The two low positions on any tested side already pass in their own frames.
    for a in &slots {
        if a.y == BL {
            continue;
        }
        let (p, b) = (&slots[a.prev], &slots[a.next]);
        assert!(l.fits([
            if p.y == BL { BL } else { p.t },
            a.t,
            b.t,
            if b.y == BL { BL } else { slots[b.next].t }
        ]));
    }
    let test = |i: usize, j: usize, g: usize| -> bool {
        // A triangle following i uses the successor of i and, at j in i's frame,
        // the preceding slot. Their opposite fields give the third owner's window.
        let a = &slots[i];
        let b = &slots[j];
        let c = |w: W| l.g[g][w as usize];
        assert_eq!(c(b.t), l.star_at(a.t));
        let direct = g < 48;
        let r = &slots[if direct { b.prev } else { b.next }];
        let t = if direct { c(r.y) } else { l.star_at(c(b.y)) };
        if a.y == BL {
            assert_eq!(t, BL);
            return true;
        }
        let q = &slots[a.next];
        assert_eq!(t, l.star_at(q.t));
        assert_eq!(c(r.t), a.y);
        let last = if direct {
            l.star_at(c(slots[r.prev].y))
        } else {
            c(r.y)
        };
        l.fits([q.y, l.star_at(q.t), l.star_at(a.y), last])
    };
    let e = read(d.join("wide.edges")).unwrap();
    let s = read(d.join("wide.sides")).unwrap();
    let mut pairs = HashMap::new();
    for line in rows(&d.join("pairs.txt")) {
        let [i, j, g, x, t]: [_; 5] = tokens(&line).try_into().unwrap();
        let key = [i, j, g].map(|v| usize::try_from(v).unwrap());
        let price = (x, usize::try_from(t).unwrap());
        assert!(pairs.insert(key, price).is_none());
    }
    let mut gamma = HashMap::new();
    for line in rows(&d.join("gamma.txt")) {
        let [i, u, v, a]: [_; 4] = tokens(&line).try_into().unwrap();
        let key = [i, u, v].map(|w| usize::try_from(w).unwrap());
        assert!(gamma.insert(key, a).is_none());
    }
    let mut required = std::collections::HashSet::new();
    assert_eq!(e.len(), 12 * (28997079 + 1));
    assert_eq!(s.len(), 16 * 28997079);
    let mut stat = [0usize; 4];
    let mut bymark = [0usize; 4];
    let mut prior = None;
    let mut labels = 0;
    for (k, z) in e[12..].chunks_exact(12).enumerate().skip(1) {
        let [i, j, f] = std::array::from_fn(|k| {
            u32::from_le_bytes(z[k * 4..k * 4 + 4].try_into().unwrap()) as usize
        });
        let g = f / 8;
        let reverse = [j, i, l.inv[g]];
        let contact = [i, j, g];
        assert!(prior < Some(contact) && contact <= reverse);
        prior = Some(contact);
        assert_eq!(
            f % 8,
            usize::from(slots[slots[i].prev].y == BL)
                + 2 * usize::from(slots[i].y == BL)
                + 4 * usize::from(contact == reverse && g < 48)
        );
        let a = test(i, j, g);
        let b = test(j, i, l.inv[g]);
        // At a reflected contact the preceding turn at i is also the preceding
        // turn at j. Read this side directly in the frame of i.
        let p = &slots[slots[i].prev];
        let before = if g < 48 {
            b
        } else {
            let c = |x: W| l.g[g][x as usize];
            let j0 = &slots[slots[j].prev];
            if p.y == BL {
                assert_eq!(j0.y, BL);
                true
            } else {
                assert_eq!(c(j0.t), l.star_at(p.y));
                assert_eq!(c(j0.y), l.star_at(p.t));
                // C toward B then C toward A. Its first flank in A's frame
                // comes from the preceding (in native B) third word.
                l.fits([
                    l.star_at(c(slots[j0.prev].y)),
                    l.star_at(c(j0.t)),
                    l.star_at(p.t),
                    l.star_at(slots[p.prev].y),
                ])
            }
        };
        if g >= 48 {
            assert_eq!(a, b)
        }
        let ok = a && before;
        let visible = i64::from_le_bytes(s[16 * k..16 * k + 8].try_into().unwrap()) != i64::MAX;
        assert_eq!(ok, visible, "{}: {i} {j} {g}", k);
        stat[usize::from(a) + 2 * usize::from(before)] += 1;
        if ok {
            bymark[f % 4] += 1;
            if let Some((p, t)) = pairs.remove(&contact) {
                if f & 4 != 0 {
                    assert_eq!(p, 0);
                }
                if t != 0 {
                    labels += 1;
                    // At a mixed triangle only this one internal edge is tagged.
                    for v in [i, j] {
                        let u = slots[v].prev;
                        if slots[v].y != BL {
                            required.insert([v, t, 0]);
                        }
                        if slots[u].y != BL {
                            required.insert([u, 0, t]);
                        }
                    }
                }
            }
        }
    }
    assert!(pairs.is_empty());
    assert!(required.iter().all(|key| gamma.contains_key(key)));
    println!(
        "positive label contacts {labels}, required mixed label keys {}",
        required.len()
    );
    println!("after + 2 before {stat:?}, eligible by mark {bymark:?}");
    println!("PASS");
}
