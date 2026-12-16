//! Native cyclic lists, the 96 charts, and completeness of the contact list.
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    fs,
};

pub const BL: u16 = 1296;
pub const NS: usize = 654_907; // number of slots
pub const NE: usize = 28_997_078; // raw contacts up to reversal
pub const WORKERS: usize = 6;

// Constants in the two redistributions. DEN is Lambda in the manuscript.
pub const D: i128 = 199_584_000_000_000;
pub const T: i128 = 45_737_200_000;
pub const Q: i128 = 87_041_200_000;
pub const L: i128 = 2_782_000_000;
pub const U: i128 = 2_395_008;
pub const DEN: i128 = 179_625_600_000;

pub fn input(name: &str) -> String {
    fs::read_to_string(name).unwrap_or_else(|e| panic!("{name}: {e}"))
}
pub fn nums(line: &str) -> Vec<i128> {
    line.split_whitespace()
        .map(|v| v.parse().unwrap())
        .collect()
}
pub fn word(id: i128) -> u16 {
    assert!((0..=i128::from(BL)).contains(&id));
    u16::try_from(id).unwrap()
}

pub type E = [u16; 6]; // a slot record
pub fn x([a, b, c, d, e, f]: E) -> E {
    [d, e, f, a, b, c]
}

pub struct Chart {
    pub words: Vec<Vec<[u8; 2]>>,
    star: Vec<u16>,
    pub act: Vec<Vec<u16>>,
    pub mul: [[usize; 96]; 96],
    pub inv: [usize; 96],
    pub align: Vec<[usize; 2]>,
}
impl Chart {
    fn new() -> Self {
        let mut words = vec![];
        let mut star = vec![];
        let text = include_str!("../../generated/dictionary.tsv");
        for line in text.lines() {
            let mut a = line.split('\t');
            assert_eq!(a.next().unwrap().parse::<usize>().unwrap(), words.len());
            star.push(a.next().unwrap().parse::<u16>().unwrap());
            let w = a
                .next()
                .unwrap()
                .split(']')
                .next()
                .unwrap()
                .split(|c: char| !c.is_ascii_digit())
                .filter(|s| !s.is_empty())
                .map(|t| t.parse::<u8>().unwrap())
                .collect::<Vec<_>>();
            assert!(w.len() % 2 == 0 && (2..=10).contains(&w.len()));
            words.push(w.chunks_exact(2).map(|p| [p[0], p[1]]).collect::<Vec<_>>());
        }
        assert_eq!(words.len(), BL as usize);
        words.push(vec![]);
        star.push(BL);
        let tab = words
            .iter()
            .enumerate()
            .map(|(i, w)| (w.clone(), i as u16))
            .collect::<HashMap<_, _>>();
        assert_eq!(tab.len(), words.len());
        for (k, w) in words.iter().enumerate() {
            let q = w.iter().rev().map(|&[u, v]| [v, u]).collect::<Vec<_>>();
            assert_eq!(tab[&q], star[k]);
            assert_eq!(star[star[k] as usize] as usize, k);
        }

        // The images of 0,2,4 determine the images of their opposites.
        let mut perms = vec![];
        for a in 0u8..6 {
            for b in 0u8..6 {
                for c in 0u8..6 {
                    let p = [a, a ^ 1, b, b ^ 1, c, c ^ 1];
                    if (0..6).all(|k| p.contains(&k)) {
                        perms.push(p);
                    }
                }
            }
        }
        assert_eq!(perms.len(), 48);
        assert_eq!(perms[0], [0, 1, 2, 3, 4, 5]);
        let mut act = vec![];
        for g in 0..96 {
            let p = perms[g % 48];
            let mut m = vec![];
            for w in &words {
                let mut a = w
                    .iter()
                    .map(|e| e.map(|x| p[x as usize]))
                    .collect::<Vec<_>>();
                if g >= 48 {
                    a.reverse();
                }
                m.push(tab[&a]);
            }
            act.push(m);
        }
        let mul: [[usize; 96]; 96] = std::array::from_fn(|g| {
            std::array::from_fn(|h| {
                let t = perms[h % 48].map(|y| perms[g % 48][y as usize]);
                perms.iter().position(|&p| p == t).unwrap() + 48 * ((g / 48) ^ (h / 48))
            })
        });
        let inv = std::array::from_fn(|i| mul[i].iter().position(|&m| m == 0).unwrap());

        // Every word starts with an ordered pair in distinct parts.
        // Exactly two direct maps carry this pair to (0,2).
        let align = words[..BL as usize]
            .iter()
            .map(|t| {
                let [a, b] = t[0];
                (0..48)
                    .filter(|&i| perms[i][a as usize] == 0 && perms[i][b as usize] == 2)
                    .collect::<Vec<_>>()
                    .try_into()
                    .unwrap()
            })
            .collect();
        Self {
            words,
            star,
            act,
            mul,
            inv,
            align,
        }
    }

    /// Apply g to a whole record, reversing the two triples in reflection.
    #[inline]
    pub fn e(&self, g: usize, e: E) -> E {
        let mut z = e.map(|w| self.act[g][w as usize]);
        if g >= 48 {
            z.swap(0, 2);
            z.swap(3, 5);
        }
        z
    }
    #[inline]
    pub fn i(&self, e: E) -> E {
        self.e(48, e)
    }
    #[inline]
    pub fn r(&self, e: E) -> E {
        x(self.i(e))
    }
    pub fn star(&self, w: u16) -> u16 {
        self.star[w as usize]
    }

    /// Count all placements attaining the given list, rejecting any smaller one.
    fn check_minimum(&self, t: &[u16]) -> usize {
        let d = t.len() / 2;
        let mut ties = 0;
        for start in 0..d {
            'charts: for g in 0..96 {
                for h in 0..d {
                    let j = if g >= 48 {
                        (start + d - h) % d
                    } else {
                        (start + h) % d
                    };
                    // The following third word in a reflected reading comes
                    // from the opposite of the preceding third word.
                    let y = if g >= 48 {
                        self.star(t[2 * ((j + d - 1) % d) + 1])
                    } else {
                        t[2 * j + 1]
                    };
                    let image = [self.act[g][t[2 * j] as usize], self.act[g][y as usize]];
                    let current = [t[2 * h], t[2 * h + 1]];
                    assert!(image >= current);
                    if image > current {
                        continue 'charts;
                    }
                }
                ties += 1;
            }
        }
        assert!(ties > 0);
        ties
    }
}

pub struct Row {
    pub start: usize,
    pub size: usize,
    pub marks: usize,
    pub tag: i32,
    pub s0: i128,
    pub score12: i128,
    pub sym: usize,
    pub selected: bool,
}
impl Row {
    pub fn defect(&self) -> i128 {
        12 - (2 * self.size + self.marks) as i128
    }
}

pub struct Book {
    pub ch: Chart,
    pub rows: Vec<Row>,
    pub owner: Vec<usize>,
    pub records: Vec<E>,
    pub prev: Vec<usize>,
    pub next: Vec<usize>,
}
impl Book {
    pub fn read() -> Self {
        let ch = Chart::new();
        let mut rows = vec![];
        let mut records = vec![];
        let mut owner = vec![];
        let mut prev = vec![];
        let mut next = vec![];
        let mut active = HashMap::new();
        for s in input("active").lines() {
            let a = nums(s);
            let t = a[2..].iter().copied().map(word).collect::<Vec<_>>();
            assert!(active.insert(t, (a[0], a[1])).is_none());
        }
        let mut selected = HashSet::new();
        for s in input("selected.txt").lines() {
            let i = s.parse::<usize>().unwrap();
            assert!(i < 104290 && selected.insert(i));
        }
        assert_eq!(selected.len(), 14004);
        let mut unique = HashSet::new();
        let mut degrees = BTreeMap::<usize, usize>::new();
        let mut symmetry = BTreeMap::<usize, usize>::new();
        let mut active_count = 0;
        let mut tied_turns = 0;
        for line in input("below").lines() {
            let a = nums(line);
            let t = a[5..].iter().copied().map(word).collect::<Vec<_>>();
            let d = t.len() / 2;
            assert!(t.len() == 2 * d && (4..=24).contains(&d));
            *degrees.entry(d).or_default() += 1;
            let tag = i32::try_from(a[1]).unwrap();
            let score12 = a[0];
            let s0 = a[4];
            assert!(score12 < 9_650_000 * U * d as i128);
            if let Some(&(u, s)) = active.get(&t) {
                assert!(u >= 0 && u == a[1] && s == s0);
                active_count += 1;
            } else {
                assert_eq!(tag, -1);
            }
            let sym = ch.check_minimum(&t);
            *symmetry.entry(sym).or_default() += 1;
            if sym > 1 {
                tied_turns += d;
            }

            let start = records.len();
            let mut marks = 0;
            for j in 0..d {
                let left = (j + d - 1) % d;
                let right = (j + 1) % d;
                let a = t[2 * left + 1];
                let b = t[2 * j + 1];
                let w = t[2 * j];
                assert!(w < BL);
                marks += usize::from(b == BL);
                let e = [
                    if a == BL { BL } else { t[2 * left] },
                    w,
                    if b == BL { BL } else { t[2 * right] },
                    b,
                    ch.star(w),
                    ch.star(a),
                ];
                records.push(e);
                owner.push(rows.len());
                prev.push(start + left);
                next.push(start + right);
            }
            assert!(unique.insert(t));
            rows.push(Row {
                start,
                size: d,
                marks,
                tag,
                s0,
                score12,
                sym,
                selected: selected.contains(&rows.len()),
            });
        }
        assert_eq!((rows.len(), records.len()), (104290, NS));
        println!("Row counts by degree {degrees:?}");
        println!("Active rows {active_count}, minimizing placements {symmetry:?}");
        println!("Slots on rows with multiple placements {tied_turns}");
        Self {
            ch,
            rows,
            owner,
            records,
            prev,
            next,
        }
    }
    #[inline]
    pub fn row(&self, i: usize) -> &Row {
        &self.rows[self.owner[i]]
    }
    #[inline]
    pub fn mark(&self, i: usize) -> bool {
        self.records[i][3] == BL
    }

    /// Count solutions from multiplicities alone. Each orbit of reversal has
    /// size two except when both the slot and the chart return to themselves.
    /// A strictly increasing list of valid minima with this count is exhaustive.
    pub fn check_contacts(&self, register: &Register) {
        let mut records = HashMap::<E, u64>::new();
        for &e in &self.records {
            *records.entry(e).or_default() += 1;
        }
        let mut directed = 0;
        let mut fixed = 0;
        let mut stabilizers = BTreeMap::<usize, u64>::new();
        let mut directed_ties = 0;
        for (&e, &cnt) in &records {
            let mut stab = 0;
            let mut subtotal = 0;
            for g in 0..96 {
                let r = self.ch.e(g, e);
                subtotal += cnt * records.get(&x(r)).copied().unwrap_or_default();
                if e == x(r) && g == self.ch.inv[g] {
                    fixed += cnt;
                }
                if e == r {
                    stab += 1;
                }
            }
            directed += subtotal;
            *stabilizers.entry(stab).or_default() += cnt;
            if stab > 1 {
                directed_ties += subtotal;
            }
        }
        assert_eq!(directed + fixed, 2 * NE as u64);
        let mut previous = None;
        for k in 1..=NE {
            let Contact { i, j, g, flags, .. } = register.get(k);
            let key = (i, j, g);
            let reverse = (j, i, self.ch.inv[g]);
            assert!(previous < Some(key) && key <= reverse);
            previous = Some(key);
            assert_eq!(self.ch.e(g, self.records[j]), x(self.records[i]));
            let mask = usize::from(self.mark(self.prev[i]))
                + 2 * usize::from(self.mark(i))
                + 4 * usize::from(key == reverse && g < 48);
            assert_eq!(flags, mask);
        }
        println!(
            "Records {}, directed solutions {directed}, fixed {fixed}, representatives {NE}",
            records.len()
        );
        println!(
            "Slots by stabilizer order {stabilizers:?}, affected directed solutions {directed_ties}"
        );
    }
}

#[derive(Clone, Copy)]
pub struct Contact {
    pub i: usize,
    pub j: usize,
    pub g: usize,
    pub flags: usize,
    pub side: [i64; 2],
    pub grant: i64,
}
pub struct Register {
    edges: Vec<u8>,
    sides: Vec<u8>,
    grants: Vec<u8>,
}
fn unsigned(p: &[u8], i: usize) -> usize {
    u32::from_le_bytes(p[i * 4..i * 4 + 4].try_into().unwrap()) as usize
}
fn signed(p: &[u8], i: usize) -> i64 {
    i64::from_le_bytes(p[i * 8..i * 8 + 8].try_into().unwrap())
}
impl Register {
    pub fn read() -> Self {
        let edges = fs::read("wide.edges").unwrap();
        let grants = fs::read("wide.grants").unwrap();
        let sides = fs::read("wide.sides").unwrap();
        assert_eq!(
            (edges.len(), grants.len(), sides.len()),
            (12 * (NE + 2), 8 * (NE + 1), 16 * (NE + 1))
        );
        assert_eq!(
            [
                unsigned(&edges, 0),
                unsigned(&edges, 1),
                unsigned(&edges, 2)
            ],
            [104290, NS, NE + 1]
        );
        // All three arrays reserve index zero. Only the edges have a header.
        assert_eq!(&edges[12..24], &[0; 12]);
        assert_eq!(&grants[..8], &[0; 8]);
        assert_eq!(&sides[..16], &[0; 16]);
        Self {
            edges,
            sides,
            grants,
        }
    }
    pub fn get(&self, k: usize) -> Contact {
        assert!((1..=NE).contains(&k));
        let f = unsigned(&self.edges, 3 * k + 5);
        Contact {
            i: unsigned(&self.edges, 3 * k + 3),
            j: unsigned(&self.edges, 3 * k + 4),
            g: f / 8,
            flags: f % 8,
            side: [signed(&self.sides, 2 * k), signed(&self.sides, 2 * k + 1)],
            grant: signed(&self.grants, k),
        }
    }
}
