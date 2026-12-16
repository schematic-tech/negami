//! Independent checks where the open comparison meets the funding tables.
#[path = "../../lib/turns/support.rs"]
mod support;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs::{File, read};
use std::io::{BufRead, BufReader};
type E = [u16; 6];
type Turn = [usize; 3];
const BL: u16 = 1296;
const DEN: i128 = 28_800_000;
fn rows(name: &str) -> impl Iterator<Item = Vec<usize>> + use<> {
    BufReader::new(File::open(name).unwrap_or_else(|_| panic!("missing {name}")))
        .lines()
        .map(|l| {
            l.unwrap()
                .split_whitespace()
                .map(|a| a.parse().unwrap())
                .collect()
        })
}
fn text(name: &str) -> impl Iterator<Item = String> + use<> {
    BufReader::new(File::open(name).unwrap_or_else(|_| panic!("missing {name}")))
        .lines()
        .map(Result::unwrap)
}
fn i32at(t: &[u8], k: usize) -> i32 {
    i32::from_le_bytes(t[4 * k..][..4].try_into().unwrap())
}
fn u32at(t: &[u8], k: usize) -> usize {
    usize::try_from(i32at(t, k)).unwrap()
}
fn e6(t: &[u8]) -> E {
    std::array::from_fn(|j| u16::from_le_bytes(t[2 * j..][..2].try_into().unwrap()))
}
fn tariff(file: &str) -> HashMap<(u8, usize), i128> {
    let mut all = text(file);
    assert_eq!(all.next().unwrap(), DEN.to_string());
    let mut out = HashMap::new();
    for l in all {
        let mut it = l.split_ascii_whitespace();
        let key = (
            it.next().unwrap().as_bytes()[0],
            it.next().unwrap().parse().unwrap(),
        );
        let amt = it.next().unwrap().parse().unwrap();
        assert_eq!(it.next(), None);
        assert!(out.insert(key, amt).is_none());
    }
    out
}
fn exchange([a, b, c, d, e, f]: E) -> E {
    [d, e, f, a, b, c]
}
fn chart(d: &support::Dict, g: usize, mut e: E) -> E {
    if g >= 48 {
        e[..3].reverse();
        e[3..].reverse();
        e = e.map(|x| if x == BL { BL } else { d.rev[x as usize] });
    }
    e.map(|x| {
        if x == BL {
            BL
        } else {
            d.maps[g % 48][x as usize]
        }
    })
}
fn records(d: &support::Dict, line: &str) -> Vec<E> {
    let a: Vec<u16> = line
        .split_ascii_whitespace()
        .skip(5)
        .map(|t| t.parse().unwrap())
        .collect();
    let n = a.len() / 2;
    let t = |i: usize| a[2 * (i % n)];
    let y = |i: usize| a[2 * (i % n) + 1];
    let star = |x: u16| if x == BL { BL } else { d.inv[x as usize] };
    (0..n)
        .map(|i| {
            let l = i + n - 1;
            [
                if y(l) == BL { BL } else { t(l) },
                t(i),
                if y(i) == BL { BL } else { t(i + 1) },
                y(i),
                star(t(i)),
                star(y(l)),
            ]
        })
        .collect()
}
#[derive(Clone, Copy)]
struct Slot {
    before: usize,
    after: usize,
    mark: bool,
    selected: bool,
    stat: bool,
    e: E,
}
struct Model {
    slots: Vec<Slot>,
    edges: Vec<u8>,
    sides: Vec<u8>,
    d: support::Dict,
}
impl Model {
    fn new() -> Self {
        let d = support::Dict::new();
        let mut slots = vec![];
        let selected: HashSet<_> = rows("selected.txt").map(|r| r[0]).collect();
        let stat: HashSet<_> = rows("statall").map(|r| r[0]).collect();
        assert_eq!((stat.len(), selected.len()), (877, 14004));
        assert!(stat.is_subset(&selected));
        for (i, l) in text("wide.rows").enumerate() {
            let list = records(&d, &l);
            let k = slots.len();
            let n = list.len();
            for (j, e) in list.into_iter().enumerate() {
                slots.push(Slot {
                    before: k + (j + n - 1) % n,
                    after: k + (j + 1) % n,
                    mark: e[2] == BL,
                    selected: selected.contains(&i),
                    stat: stat.contains(&i),
                    e,
                });
            }
        }
        assert_eq!(slots.len(), 654907);
        let edges = read("wide.edges").unwrap();
        let sides = read("wide.sides").unwrap();
        assert_eq!(edges.len(), 12 * (28997078 + 2));
        assert_eq!(sides.len(), 16 * (28997078 + 1));
        Self {
            slots,
            edges,
            sides,
            d,
        }
    }
    fn edge(&self, k: usize) -> [usize; 3] {
        std::array::from_fn(|j| u32at(&self.edges, 3 * k + 3 + j))
    }
    fn valid(&self, k: usize) -> bool {
        i64::from_le_bytes(self.sides[16 * k..][..8].try_into().unwrap()) != i64::MAX
    }
    fn exposure(&self, raw: usize) -> [(usize, bool); 2] {
        let [i, j, f] = self.edge(raw / 2);
        let end = |t: usize, before: bool| {
            let u = self.slots[t];
            (if before { u.before } else { u.after }, before)
        };
        let before = raw & 1 != 0;
        [end(i, before), end(j, before ^ (f < 384))]
    }
    fn arm(&self, at: usize, code: usize, right: bool) -> (usize, bool, E) {
        let row = self.edge(code / 2);
        let bit = code % 2;
        assert_eq!(row[bit], at);
        let far = row[1 - bit];
        let g = row[2] / 8;
        let sign = right == reflected(g);
        let s = if sign {
            self.slots[far].before
        } else {
            self.slots[far].after
        };
        let mut e = exchange(self.slots[s].e);
        if bit != 0 {
            let inverse = (0..48)
                .find(|&a| {
                    (0..1296).all(|u| self.d.maps[g % 48][self.d.maps[a][u] as usize] == u as u16)
                })
                .unwrap();
            e = chart(&self.d, inverse + 48 * (g / 48), e);
        } else {
            e = chart(&self.d, g, e);
        }
        (s, sign, e)
    }
    fn w(&self, [i, p, q]: Turn) -> [(usize, bool); 2] {
        let a = self.arm(i, p, false);
        let b = self.arm(self.slots[i].after, q, true);
        [(a.0, a.1), (b.0, b.1)]
    }
}
fn reflected(g: usize) -> bool {
    g >= 48
}
// The 740 correction is applied only on a triangular side. Check its multiplicity.
fn direct(a: &Model) {
    let prices = tariff("duty.txt");
    let u = |j| *prices.get(&(b'b', j)).unwrap_or(&0);
    let active: HashSet<_> = rows("active.direct").map(|r| r[0]).collect();
    let mut named = HashSet::new();
    let mut ask = rows_signed("active.req");
    while let Some(row) = ask.next() {
        let id = row[0] as usize;
        if id >= 600_000_000 {
            assert!(named.insert(id - 600_000_000));
        } else if id >= 500_000_000 {
            assert_eq!(ask.next().unwrap()[0], row[0] + 100_000_000);
        }
    }
    let extra = read("e37single.bin").unwrap();
    let named0: HashSet<_> = prices
        .keys()
        .filter(|&&(c, k)| c == b'b' && (600_000_000..700_000_000).contains(&k))
        .map(|&(_, k)| k - 600_000_000)
        .collect();
    assert_eq!(named, named0);
    assert_eq!(u(720_000_461), 0);
    let e3 = read("e3exact.bin").unwrap();
    let high = read("minhighfull.bin").unwrap();
    let elig = read("selected.mask").unwrap();
    let mut n = 0;
    for k in 1..=28_997_078 {
        let [i, j, b] = a.edge(k);
        let live = a.valid(k);
        assert_eq!(
            elig[k] == 1,
            live && a.slots[i].selected && a.slots[j].selected
        );
        if !live || b & 4 == 0 || b & 3 != 0 {
            continue;
        }
        assert_eq!(i32at(&e3, 2 * k), i32at(&e3, 2 * k + 1));
        assert_eq!(high[16 * k..16 * k + 8], high[16 * k + 8..16 * k + 16]);
        n += 1;
    }
    println!(
        "Fixed direct triangular price pairs {n}, singleton replacements {}",
        named.len()
    );
    let mut num = [0usize; 4];
    for (i, s) in a.slots.iter().enumerate() {
        let t = u(740_000_000 + i);
        if t != 0 {
            assert!(t > 0 && s.stat && s.mark != a.slots[s.before].mark);
            num[0] += 1;
        }
        if active.contains(&i) {
            assert!(s.stat);
        } else {
            assert_eq!(u(710_000_000 + i), 0);
        }
        for j in [2 * i, 2 * i + 1] {
            if named.contains(&j) && !s.selected {
                assert_eq!(u(600_000_000 + j), 0);
                num[1] += 1;
            }
            let e = i32at(&extra, j);
            assert!(e >= 0);
            if s.stat && e != 0 {
                num[2] += 1;
            }
        }
    }
    for (&(c, j), &x) in &prices {
        if !matches!(c, b'b' | b'e') {
            continue;
        }
        if (600_000_000..700_000_000).contains(&j) {
            assert!(named.contains(&(j - 600_000_000)) || x == 0);
        }
        if x == 0 {
            continue;
        }
        if (210_000_000..212_000_000).contains(&j) {
            assert!(a.slots[(j - 210_000_000) / 2].stat);
        }
        if (300_000_000..358_000_000).contains(&j) {
            let [i, k, _] = a.edge((j - 300_000_000) / 2);
            assert!(
                a.slots[i].stat && a.slots[k].stat,
                "bad transfer {c} {j} {x}"
            );
            num[3] += 1;
        }
    }
    println!("Nonzero 740, unselected 600, unused positive e37 on T, nonzero 300 {num:?}");
}
fn rows_signed(name: &str) -> impl Iterator<Item = Vec<i64>> + use<> {
    text(name).map(|l| l.split_whitespace().map(|a| a.parse().unwrap()).collect())
}
// Check coverage of the exact observations consumed in the I triangle prices.
fn reach(a: &Model) {
    let named: HashSet<_> = rows("levels.txt").map(|r| r[1]).collect();
    let obs = read("reach.bin").unwrap();
    assert_eq!(e6(&obs), [BL; 6]);
    let mut visible = HashMap::<(usize, bool), HashSet<E>>::new();
    let mut counts = [0usize; 6];
    for t in read("radial.iq").unwrap().chunks_exact(32) {
        if u32at(t, 0) != 73 {
            continue;
        }
        let (i, m, id) = (u32at(t, 1), u32at(t, 2), u32at(t, 3));
        let marked = a.slots[i].mark;
        if m != 1 && m != 2 || marked {
            assert_eq!(id, 0);
            continue;
        }
        let h = if m == 1 { a.slots[i].after } else { i };
        if i128::from_le_bytes(t[16..].try_into().unwrap()) == -(1i128 << 120) {
            continue;
        }
        assert_eq!(id != 0, named.contains(&h));
        if id == 0 {
            counts[m - 1] += 1;
            continue;
        }
        counts[1 + m] += 1;
        let query = e6(&obs[12 * id..]);
        visible.entry((h, m == 1)).or_default().insert(query);
    }
    let mut lookup = HashMap::<E, Vec<(usize, bool, usize)>>::new();
    let mut inv = [0usize; 96];
    for (g, k) in inv.iter_mut().enumerate() {
        *k = (0..48)
            .find(|&u| (0..1296).all(|i| a.d.maps[g % 48][a.d.maps[u][i] as usize] == i as u16))
            .unwrap()
            + (g / 48) * 48;
    }
    for &(i, low_before) in visible.keys() {
        for (g, &k) in inv.iter().enumerate() {
            let w = chart(&a.d, k, exchange(a.slots[i].e));
            lookup.entry(w).or_default().push((i, low_before, g));
        }
    }
    for l in text("high.txt") {
        let h = records(&a.d, &l);
        let n = h.len();
        for (k, e) in h.iter().enumerate() {
            let Some(at) = lookup.get(e) else { continue };
            for &(i, b, g) in at {
                let next = b ^ reflected(g);
                let j = if next { (k + 1) % n } else { (k + n - 1) % n };
                let seen = exchange(chart(&a.d, g, h[j]));
                if visible.get_mut(&(i, b)).unwrap().remove(&seen) {
                    counts[4 + usize::from(b)] += 1;
                }
            }
        }
    }
    assert!(visible.values().all(|v| v.is_empty()));
    println!("Singleton unspecified 1,2 and visible 1,2 with H matches 2,1 {counts:?}");
}
fn main() {
    std::env::set_current_dir(std::env::args().nth(1).unwrap()).unwrap();
    let a = Model::new();
    direct(&a);
    reach(&a);
    verify_fees(&a);
    println!("PASS");
}

// Recover each named exposure from the low contact or the two directed arms.
fn verify_fees(a: &Model) {
    let mut seen = BTreeSet::new();
    let mut marked = BTreeSet::new();
    let mut counts = [0usize; 3];
    for row in text("angle.fees") {
        let mut parts = row.split_ascii_whitespace();
        let [i, b, j, p, q] =
            std::array::from_fn(|_| parts.next().unwrap().parse::<usize>().unwrap());
        let cost = parts.next().unwrap().parse::<i128>().unwrap();
        assert!(parts.next().is_none() && b < 2 && seen.insert((i, b, j, p, q)));
        let slot = a.slots[i];
        let is_marked = a.slots[if b == 1 { i } else { slot.before }].mark;
        if [j, p, q] == [0; 3] {
            assert!(cost > 0);
            if is_marked {
                marked.insert((i, b));
            }
            counts[0] += 1;
        } else {
            let positions = if q == 0 {
                assert!(j == 0 && !is_marked && a.valid(p / 2));
                counts[1] += 1;
                a.exposure(p)
            } else {
                assert!(is_marked && a.valid(p / 2) && a.valid(q / 2));
                counts[2] += 1;
                a.w([j, p, q])
            };
            assert!(positions.contains(&(i, b == 1)));
        }
    }
    assert_eq!(marked.len(), 2);
    assert_eq!(counts, [65, 292, 17]);
    println!("Exterior fee entries by default, triangle, quadrangle {counts:?}");
}
