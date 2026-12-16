//! Complete independent reconstruction of the signed levels and bounds.
//! Inputs come from the completed release's d and base/language-tables.
use std::{
    collections::{HashMap, HashSet},
    fs::{self, File},
    io::{BufRead, BufReader, Read},
};

mod common;
mod compensation;
mod ledger;
mod long;
mod mixed;
mod observations;
mod omissions;
mod readings;
mod target;
mod triangle;
mod windows;

const N: usize = 654_907;
const EDGES: usize = 28_997_078;
const HIGH: usize = 542_030;
const D1: i128 = 28_800_000;
const U: i128 = 2_395_008;
const LAMBDA: i128 = 179_625_600_000;
const SCALE: i128 = 2 * LAMBDA;
const LOW: i64 = i64::MIN;
const VOID: i128 = -(1i128 << 120);
const INF: i64 = 1 << 59;
const Q_BASE: usize = 20_000_000;
const BL: u16 = 1296;
type Record = [u16; 6];
const WILD: Record = [BL; 6];
type Exposure = (usize, usize, Record);
type Presentation = (usize, usize, usize, usize);
const FREE: u32 = u32::MAX;
const FEE: i128 = SCALE / D1;
const LEDGER: i128 = SCALE / U;

fn workers() -> usize {
    let n = std::env::var("NEGAMI_RADIAL_THREADS").map_or(12, |s| s.parse().unwrap());
    assert!((1..=14).contains(&n));
    n
}
fn jobs<T: Send>(
    n: usize,
    slice: usize,
    work: impl Fn(std::ops::Range<usize>) -> T + Sync,
) -> Vec<T> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let current = AtomicUsize::new(0);
    std::thread::scope(|s| {
        let worker = || {
            let mut out = Vec::new();
            loop {
                let a = current.fetch_add(slice, Ordering::Relaxed);
                if a >= n {
                    break;
                }
                out.push((a, work(a..n.min(a + slice))));
            }
            out
        };
        let pool = (0..workers()).map(|_| s.spawn(worker)).collect::<Vec<_>>();
        let mut results = Vec::new();
        for task in pool {
            results.extend(task.join().unwrap());
        }
        results.sort_unstable_by_key(|x| x.0);
        results.into_iter().map(|(_, v)| v).collect()
    })
}
fn raw_record(b: &[u8]) -> Record {
    std::array::from_fn(|t| u16::from_le_bytes(b[2 * t..2 * t + 2].try_into().unwrap()))
}
fn update<T: Ord>(x: &mut Option<T>, y: T) {
    if x.as_ref().is_none_or(|v| v < &y) {
        *x = Some(y);
    }
}
fn binary_row(b: &[u8]) -> ([usize; 4], i128) {
    (
        std::array::from_fn(|i| u32_at(b, i)),
        i128::from_le_bytes(b[16..32].try_into().unwrap()),
    )
}

fn lines(path: &str) -> impl Iterator<Item = String> {
    BufReader::with_capacity(
        1 << 20,
        File::open(path).unwrap_or_else(|e| panic!("{path} {e}")),
    )
    .lines()
    .map(Result::unwrap)
}
fn fields(line: &str) -> impl Iterator<Item = &str> {
    line.split(|c: char| c.is_ascii_whitespace() || matches!(c, '[' | ']' | ','))
        .filter(|s| !s.is_empty())
}
fn ints<const K: usize>(line: &str) -> [usize; K] {
    let mut it = fields(line);
    let a = std::array::from_fn(|_| it.next().unwrap().parse().unwrap());
    assert!(it.next().is_none());
    a
}
fn exposure(line: &str, signed: bool) -> (usize, Exposure) {
    let mut f = fields(line);
    let id = f.next().unwrap().parse().unwrap();
    let slot = f.next().unwrap().parse::<usize>().unwrap();
    let t = match (signed, f.next().unwrap()) {
        (true, "-1") | (false, "0") => 0,
        (_, "1") => 1,
        _ => panic!("invalid exposure {line}"),
    };
    let rec = std::array::from_fn(|_| f.next().unwrap().parse::<u16>().unwrap());
    assert!(slot < N && f.next().is_none() && rec.iter().all(|&x| x <= BL));
    (id, (slot, t, rec))
}
fn exchange([a, b, c, d, e, f]: Record) -> Record {
    [d, e, f, a, b, c]
}

fn records<const K: usize>(path: &str, mut visit: impl FnMut(usize, &[u8; K])) -> usize {
    let mut file = BufReader::with_capacity(1 << 20, File::open(path).unwrap());
    let len = usize::try_from(file.get_ref().metadata().unwrap().len()).unwrap();
    assert_eq!(len % K, 0, "bad length {path}");
    let mut row = [0u8; K];
    for ix in 0..len / K {
        file.read_exact(&mut row).unwrap();
        visit(ix, &row);
    }
    assert!(file.fill_buf().unwrap().is_empty());
    len / K
}
fn u32_at(b: &[u8], i: usize) -> usize {
    u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap()) as usize
}
fn i32_at(b: &[u8], i: usize) -> i32 {
    i32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap())
}
fn i64_at(b: &[u8], i: usize) -> i64 {
    i64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap())
}

// Reconstruct star, bar and all chart actions from the published word list.
struct Charts {
    inv: [usize; 96],
    product: [[usize; 96]; 96],
    heads: Vec<Vec<usize>>,
    star: Vec<u16>,
    word: Vec<Vec<u16>>,
}
impl Charts {
    fn new() -> Self {
        let mut words = vec![];
        let mut declared = vec![];
        for line in lines("../base/language-tables/dictionary.tsv") {
            let mut cols = line.split('\t');
            assert_eq!(cols.next().unwrap().parse::<usize>().unwrap(), words.len());
            declared.push(cols.next().unwrap().parse::<u16>().unwrap());
            let pairs = cols
                .next()
                .unwrap()
                .split_once('[')
                .unwrap()
                .1
                .split_once(']')
                .unwrap()
                .0;
            let labels = pairs
                .split(|c: char| !c.is_ascii_digit())
                .filter(|s| !s.is_empty())
                .map(|s| s.parse::<usize>().unwrap())
                .collect::<Vec<_>>();
            assert!(labels.len() % 2 == 0 && (2..=10).contains(&labels.len()));
            words.push(
                labels
                    .chunks_exact(2)
                    .map(|a| [a[0], a[1]])
                    .collect::<Vec<_>>(),
            );
        }
        assert_eq!(words.len(), BL as usize);
        let ids = words
            .iter()
            .enumerate()
            .map(|(i, v)| (v.clone(), i as u16))
            .collect::<HashMap<_, _>>();
        assert_eq!(ids.len(), words.len());
        let mut star = words
            .iter()
            .map(|v| ids[&v.iter().rev().map(|&[x, y]| [y, x]).collect::<Vec<_>>()])
            .collect::<Vec<_>>();
        assert_eq!(star, declared);
        star.push(BL);
        let mut permutations = vec![];
        for a in 0..6 {
            for b in 0..6 {
                for c in 0..6 {
                    if a / 2 != b / 2 && a / 2 != c / 2 && b / 2 != c / 2 {
                        permutations.push([a, a ^ 1, b, b ^ 1, c, c ^ 1]);
                    }
                }
            }
        }
        assert_eq!(permutations.len(), 48);
        let inv = std::array::from_fn(|g| {
            let mut p = [0; 6];
            for (k, &v) in permutations[g % 48].iter().enumerate() {
                p[v] = k;
            }
            permutations.iter().position(|&q| q == p).unwrap() + 48 * (g / 48)
        });
        let product = std::array::from_fn(|g| {
            std::array::from_fn(|h| {
                let q = permutations[h % 48].map(|x| permutations[g % 48][x]);
                permutations.iter().position(|&x| x == q).unwrap() + 48 * ((g / 48) ^ (h / 48))
            })
        });
        let word = (0..96)
            .map(|g| {
                let p = permutations[g % 48];
                let mut map = words
                    .iter()
                    .map(|v| {
                        let mut r = v.iter().map(|&[x, y]| [p[x], p[y]]).collect::<Vec<_>>();
                        if g >= 48 {
                            r.reverse()
                        }
                        ids[&r]
                    })
                    .collect::<Vec<_>>();
                map.push(BL);
                map
            })
            .collect::<Vec<_>>();
        for g in 0..96 {
            for t in 0..=BL as usize {
                assert_eq!(word[inv[g]][word[g][t] as usize], t as u16);
                assert_eq!(star[word[g][t] as usize], word[g][star[t] as usize]);
            }
        }
        let heads = (0..BL as usize)
            .map(|i| {
                let m = (0..48).map(|g| word[g][i]).min().unwrap();
                let v = (0..48).filter(|&g| word[g][i] == m).collect::<Vec<_>>();
                assert!((1..=2).contains(&v.len()));
                v
            })
            .collect::<Vec<_>>();
        Self {
            inv,
            star,
            word,
            product,
            heads,
        }
    }
    #[inline]
    fn act(&self, g: usize, mut r: Record) -> Record {
        if g >= 48 {
            r.swap(0, 2);
            r.swap(3, 5)
        }
        r.map(|w| self.word[g][w as usize])
    }
    fn mirror(&self, r: Record) -> Record {
        self.act(48, r)
    }
    fn rev(&self, r: Record) -> Record {
        exchange(self.mirror(r))
    }
    // Minimize the middle word of the first record before resolving ties.
    #[inline]
    fn norm<const M: usize>(&self, key: [Record; M]) -> [Record; M] {
        let v = &self.heads[key[0][1] as usize];
        let image = |g| key.map(|r| self.act(g, r));
        let a = image(v[0]);
        if v.len() == 1 { a } else { a.min(image(v[1])) }
    }
    fn owner(&self, line: &str) -> Vec<Record> {
        let x = line
            .split_ascii_whitespace()
            .skip(5)
            .map(|s| s.parse::<u16>().unwrap())
            .collect::<Vec<_>>();
        let n = x.len() / 2;
        assert_eq!(x.len(), 2 * n);
        assert!((4..=24).contains(&n));
        let t = |i: usize| x[2 * (i % n)];
        let y = |i: usize| x[2 * (i % n) + 1];
        (0..n)
            .map(|i| {
                let p = i + n - 1;
                assert!(t(i) < BL);
                [
                    if y(p) == BL { BL } else { t(p) },
                    t(i),
                    if y(i) == BL { BL } else { t(i + 1) },
                    y(i),
                    self.star[t(i) as usize],
                    self.star[y(p) as usize],
                ]
            })
            .collect()
    }
}

struct Low {
    owner: Vec<usize>,
    selected: Vec<bool>,
    hot: Vec<bool>,
    prev: Vec<usize>,
    next: Vec<usize>,
    record: Vec<Record>,
    tag: Vec<i32>,
    x: Vec<i64>,
}
impl Low {
    fn new(c: &Charts) -> Self {
        let set = |name: &str, count: usize| {
            let mut found = HashSet::new();
            for s in lines(name) {
                let [h] = ints(&s);
                assert!(h < 104290 && found.insert(h));
            }
            assert_eq!(found.len(), count);
            found
        };
        let s = set("selected.txt", 14004);
        let hot = set("statall", 877);
        assert!(hot.is_subset(&s));
        let mut a = Self {
            owner: vec![],
            selected: vec![],
            hot: vec![],
            prev: vec![],
            next: vec![],
            record: vec![],
            tag: vec![],
            x: lines("slots.txt")
                .map(|r| r.split_ascii_whitespace().next().unwrap().parse().unwrap())
                .collect(),
        };
        for (h, l) in lines("below").enumerate() {
            let tag = l
                .split_ascii_whitespace()
                .nth(1)
                .unwrap()
                .parse::<i32>()
                .unwrap();
            let r = c.owner(&l);
            let n = r.len();
            let start = a.record.len();
            for (k, e) in r.into_iter().enumerate() {
                a.owner.push(h);
                a.tag.push(tag);
                a.selected.push(s.contains(&h));
                a.hot.push(hot.contains(&h));
                a.prev.push(start + (k + n - 1) % n);
                a.next.push(start + (k + 1) % n);
                a.record.push(e);
            }
        }
        assert_eq!(a.record.len(), N);
        assert_eq!(a.x.len(), N);
        assert_eq!(a.owner.last(), Some(&104289));
        assert_eq!(a.selected.iter().filter(|&&b| b).count(), 87243);
        a
    }
    fn marked(&self, i: usize) -> bool {
        self.record[i][2] == BL
    }
    fn exposed(&self, i: usize, b: usize) -> usize {
        if b == 0 { self.next[i] } else { self.prev[i] }
    }
}

struct Edges(Vec<u8>);
impl Edges {
    fn new() -> Self {
        let data = fs::read("wide.edges").unwrap();
        assert_eq!(data.len(), (EDGES + 2) * 12);
        assert_eq!(
            std::array::from_fn(|i| u32_at(&data, i)),
            [104290, N, EDGES + 1, 0, 0, 0]
        );
        Self(data)
    }
    fn at(&self, k: usize) -> [usize; 3] {
        assert!((1..=EDGES).contains(&k));
        let b = &self.0[12 * (1 + k)..];
        std::array::from_fn(|j| u32_at(b, j))
    }
}

struct Prices {
    v: Vec<i64>,
    other: Vec<i64>,
    j: Vec<i64>,
    peak: i64,
}
impl Prices {
    fn new() -> Self {
        let mut v = vec![0; 13_300_000];
        let mut other = vec![0; 9_000_000];
        let mut j = vec![0; 7_200_000];
        let mut seen = vec![0u8; v.len()];
        let mut rows = lines("values.txt");
        assert_eq!(rows.next().unwrap().parse::<i128>().unwrap(), D1);
        let mut peaks = [0i64; 3];
        for s in rows {
            let mut f = s.split_ascii_whitespace();
            let (ix, arr) = match f.next().unwrap() {
                "V" => (0, &mut v),
                "v" => (1, &mut other),
                "J" => (2, &mut j),
                _ => panic!("bad value row"),
            };
            let id = f.next().unwrap().parse::<usize>().unwrap();
            let value = f.next().unwrap().parse::<i64>().unwrap();
            assert!(f.next().is_none() && seen[id] & (1 << ix) == 0);
            seen[id] |= 1 << ix;
            arr[id] = value;
            peaks[ix] = peaks[ix].max(value.checked_abs().unwrap());
        }
        println!("Largest absolute V, v and J numerators {peaks:?}");
        Self {
            v,
            other,
            j,
            peak: *peaks.iter().max().unwrap(),
        }
    }
    fn exterior(&self, l: &Low, u: usize) -> i64 {
        if l.selected[u] {
            self.v[N + u]
        } else {
            self.other[2 * u + 1]
        }
    }
}

fn main() {
    workers();
    std::env::set_current_dir(std::env::args_os().nth(1).expect("release data directory")).unwrap();
    let charts = Charts::new();
    let low = Low::new(&charts);
    let edge = Edges::new();
    let price = Prices::new();
    let exposure = observations::check(&charts, &low, &edge, &price);
    compensation::check(&charts, &low, &price, &exposure);
    let critical = target::check(&charts, &low, &edge, &price, &exposure);
    omissions::check(&charts, &low, &edge, &price, &exposure, critical);
    let fit = windows::Windows::new(&charts);
    let high = readings::High::new(&charts);
    let book = readings::Book::new(&charts, &low, &high, &price, &exposure, &fit);
    long::check(&low, &price, &exposure, &book);
    common::check(&charts, &low, &edge, &book, &exposure);
    common::unlisted(&charts, &low, &edge, &price, &book, &fit, &high);
    mixed::check(&charts, &low, &edge, &price, &exposure, &fit, &book);
    triangle::check(&charts, &low, &high, &fit, &book, &exposure);
    println!("All radial comparisons PASS");
}
