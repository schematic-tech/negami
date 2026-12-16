//! Reverse cyclic verification of high-owner payments from the low exposures.
//! Numerical units are ppb unless scaled by D (duty table integer denominator),
//! or by U in the angular ledger. We read the latter from the release tables.
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fs,
    io::{BufRead, BufReader, Read},
};
type I = i64;
type Rec = [u16; 6];
const B: u16 = 1296;
const U: I = 2_395_008;
const D: I = 28_800_000;
const K: I = 2_060_000;
const T: I = 103;
const Q: I = 547;
const CAP: I = 9_100_000;
const H0: usize = 199323;
const GIFT: [(usize, usize); 4] = [(84037, 4), (84717, 4), (302464, 3), (217109, 3)];
const L: usize = 654907;
const NL: usize = 104290;
const NH: usize = 542030;
const NS: usize = 3463089;
const NE: usize = 28997079;
#[inline]
fn exchange([a, b, c, d, e, f]: Rec) -> Rec {
    [d, e, f, a, b, c]
}
fn lines(f: &str) -> impl Iterator<Item = String> {
    BufReader::new(fs::File::open(f).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn row(s: &str) -> Vec<I> {
    s.split_ascii_whitespace()
        .map(|v| v.parse::<I>().unwrap())
        .collect()
}
fn parse<const N: usize>(s: &str) -> [I; N] {
    row(s).try_into().unwrap()
}
fn u32at(b: &[u8], i: usize) -> u32 {
    u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap())
}
fn i32at(b: &[u8], i: usize) -> I {
    (u32at(b, i) as i32) as I
}
fn i64at(b: &[u8], i: usize) -> I {
    i64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap())
}
fn jl(x: I) -> I {
    (x.max(0) + 1) / 2
}
fn membership(f: &str, n: usize) -> HashSet<usize> {
    let mut ret = HashSet::new();
    for line in lines(f) {
        assert!(ret.insert(line.parse().unwrap()));
    }
    assert_eq!(ret.len(), n);
    ret
}
struct Group {
    star: Vec<u16>,
    layer: Vec<Vec<u16>>,
    inv: [usize; 96],
    mul: [[usize; 96]; 96],
}
impl Group {
    fn new() -> Self {
        let dict = include_str!("../../generated/dictionary.tsv");
        let mut keys = vec![];
        let mut star = vec![];
        for l in dict.lines() {
            let mut f = l.split('\t');
            assert_eq!(f.next().unwrap().parse::<usize>().unwrap(), keys.len());
            star.push(f.next().unwrap().parse::<u16>().unwrap());
            let p = f
                .next()
                .unwrap()
                .split_once('[')
                .unwrap()
                .1
                .split_once(']')
                .unwrap()
                .0;
            let words = p
                .bytes()
                .filter(|c| c.is_ascii_digit())
                .map(|c| (c - b'0') as usize)
                .collect::<Vec<_>>();
            assert!(words.len().is_multiple_of(2));
            keys.push(words);
        }
        let index = keys
            .iter()
            .enumerate()
            .map(|(j, x)| (x.clone(), j as u16))
            .collect::<HashMap<_, _>>();
        assert_eq!(index.len(), B as usize);
        for (i, x) in keys.iter().enumerate() {
            assert_eq!(index[&x.iter().copied().rev().collect::<Vec<_>>()], star[i]);
        }
        star.push(B);
        let mut perm = vec![];
        for i in 0..6 {
            for j in 0..6 {
                for k in 0..6 {
                    if i / 2 == j / 2 || j / 2 == k / 2 || k / 2 == i / 2 {
                        continue;
                    }
                    perm.push([i, i ^ 1, j, j ^ 1, k, k ^ 1]);
                }
            }
        }
        let layer = (0..96)
            .map(|g| {
                let mut r = keys
                    .iter()
                    .map(|x| {
                        let mut y = vec![];
                        for p in x.chunks_exact(2) {
                            let a = p.iter().map(|&v| perm[g % 48][v]).collect::<Vec<_>>();
                            if g >= 48 {
                                y.splice(0..0, a);
                            } else {
                                y.extend(a);
                            }
                        }
                        index[&y]
                    })
                    .collect::<Vec<_>>();
                r.push(B);
                r
            })
            .collect::<Vec<_>>();
        let mul: [[usize; 96]; 96] = std::array::from_fn(|a| {
            std::array::from_fn(|b| {
                perm.iter()
                    .position(|p| *p == perm[b % 48].map(|v| perm[a % 48][v]))
                    .unwrap()
                    + 48 * ((a / 48) ^ (b / 48))
            })
        });
        let inv = std::array::from_fn(|a| mul[a].iter().position(|&x| x == 0).unwrap());
        for a in 0..96 {
            for b in 0..96 {
                for i in 0..=B as usize {
                    assert_eq!(layer[a][layer[b][i] as usize], layer[mul[a][b]][i]);
                }
            }
        }
        Self {
            star,
            layer,
            inv,
            mul,
        }
    }
    #[inline]
    fn act(&self, g: usize, r: Rec) -> Rec {
        let mut t = r.map(|x| self.layer[g][x as usize]);
        if g >= 48 {
            t.swap(0, 2);
            t.swap(3, 5);
        }
        t
    }
    fn ordered(&self, g: usize, a: Rec, b: Rec) -> [Rec; 2] {
        let t = [self.act(g, a), self.act(g, b)];
        if g >= 48 { [t[1], t[0]] } else { t }
    }
}
#[derive(Clone, Copy)]
struct Slot {
    who: usize,
    pre: usize,
    nex: usize,
    r: Rec,
    marked: bool,
    x: I,
    sel: bool,
    core: bool,
}
struct H {
    start: usize,
    n: usize,
    den: I,
    sharp: bool,
}
struct Data {
    c: Group,
    l: Vec<Slot>,
    h: Vec<Slot>,
    rows: Vec<H>,
    b: HashMap<usize, I>,
    req_i: HashSet<usize>,
    req_p: HashMap<usize, I>,
    req_w: HashMap<[u32; 3], (I, I)>,
    trade: HashMap<[usize; 5], I>,
    arm: HashMap<[usize; 6], I>,
    qq: HashMap<[usize; 4], I>,
    omega: Vec<u8>,
    minp: Vec<u8>,
    wall: HashMap<[u32; 3], I>,
}
impl Data {
    fn new() -> Self {
        let c = Group::new();
        let ss = membership("selected.txt", 14004);
        let ts = membership("statall", 877);
        let restricted = membership("q139.allow", 16437);
        assert!(
            ts.is_subset(&ss) && ss.iter().all(|&x| x < NL) && restricted.iter().all(|&x| x < NH)
        );
        let mut l = vec![];
        let mut h = vec![];
        let mut rows = vec![];
        let mut old = lines("caps.txt");
        for (high, vec, file, sfile) in [
            (false, &mut l, "low.txt", "slots.txt"),
            (true, &mut h, "high.txt", "donor.txt"),
        ] {
            let mut xs = lines(sfile);
            let mut hist = BTreeMap::new();
            for (who, line) in lines(file).enumerate() {
                let w = row(&line);
                let f = &w[5..];
                assert!(f.len().is_multiple_of(2));
                let n = f.len() / 2;
                assert!((4..=24).contains(&n));
                let start = vec.len();
                let marks = f.chunks_exact(2).filter(|a| a[1] == B as I).count();
                *hist.entry(n).or_insert(0usize) += 1;
                if high {
                    let den = w[0] + 209000 * U * (12 - 2 * n as I - marks as I);
                    assert!(w[0] >= 9_650_000 * U * n as I && w[0] < 39_000_000 * U * n as I);
                    rows.push(H {
                        start,
                        n,
                        den,
                        sharp: restricted.contains(&who),
                    });
                    if who == H0 {
                        assert_eq!(n, 5);
                        assert_eq!(marks, 2);
                        assert_eq!((f[3], f[9]), (B as I, B as I));
                    }
                }
                for i in 0..n {
                    let pre = (i + n - 1) % n;
                    let nex = (i + 1) % n;
                    assert!((0..B as I).contains(&f[2 * i]));
                    assert!((0..=B as I).contains(&f[2 * i + 1]));
                    let z = f[2 * i] as u16;
                    let a = f[2 * pre + 1] as u16;
                    let b = f[2 * i + 1] as u16;
                    let r = [
                        if a == B { B } else { f[2 * pre] as u16 },
                        z,
                        if b == B { B } else { f[2 * nex] as u16 },
                        b,
                        c.star[z as usize],
                        c.star[a as usize],
                    ];
                    let x = row(&xs.next().unwrap())[0];
                    let marked = b == B;
                    if high {
                        let previous = parse::<1>(&old.next().unwrap())[0];
                        assert!(x <= previous);
                        if marked {
                            assert_eq!(x, previous);
                        }
                        assert!(x >= if marked { 9_100_000 } else { 4_100_000 });
                    } else {
                        assert!(x <= if marked { 7_499_259 } else { 18_199_303 });
                    }
                    vec.push(Slot {
                        who,
                        pre: start + pre,
                        nex: start + nex,
                        r,
                        marked,
                        x,
                        sel: !high && ss.contains(&who),
                        core: !high && ts.contains(&who),
                    });
                }
            }
            assert!(xs.next().is_none());
            println!("{file} counts by degree {hist:?}");
            assert_eq!(hist.values().sum::<usize>(), if high { NH } else { NL });
        }
        assert!(old.next().is_none());
        assert_eq!((l.len(), h.len(), rows.len()), (L, NS, NH));
        let mut duty = lines("duty.txt");
        assert_eq!(row(&duty.next().unwrap()), [D]);
        let mut b = HashMap::new();
        for a in duty {
            if let Some(a) = a.strip_prefix("b ") {
                let [key, price] = parse(a);
                assert!(b.insert(key as usize, price).is_none());
                assert!(price.abs() <= 200_000_000 * D);
            }
        }
        let br = |k: usize| b.get(&k).copied().unwrap_or(0);
        let mut req_i = HashSet::new();
        let mut req_p = HashMap::new();
        let mut req_w = HashMap::new();
        let mut duties = HashSet::new();
        let mut req = lines("active.req");
        while let Some(a) = req.next() {
            let [k, _, _, _, amt, mid, p, q] = parse(&a);
            let key = k as usize;
            match key / 100_000_000 {
                4 => {
                    assert!(
                        req_p
                            .insert(key - 400_000_000, amt)
                            .is_none_or(|old| old == amt)
                    );
                }
                5 => {
                    assert!(
                        req_w
                            .insert([mid as u32, p as u32, q as u32], (amt, br(key)))
                            .is_none()
                    );
                    duties.insert(key);
                    assert_eq!(row(&req.next().unwrap())[0], k + 100_000_000);
                }
                6 => {
                    assert!(req_i.insert(key - 600_000_000));
                }
                _ => panic!(),
            }
        }
        assert_eq!(
            (req_i.len(), req_p.len(), req_w.len(), duties.len()),
            (315, 21350, 145980, 2434)
        );
        let active = membership("active.direct", 99);
        let mut summary = BTreeMap::new();
        let mut count = [0; 3];
        for (&k, &v) in &b {
            let key = match k {
                0..654907 => {
                    assert!(l[k].core);
                    0
                }
                210_000_000..220_000_000 => {
                    let s = k - 210_000_000;
                    assert!(l[s / 2].core && !l[Self::corner(&l, s)].marked);
                    210
                }
                300_000_000..400_000_000 => 300,
                400_000_000..500_000_000 => {
                    assert!(req_p.contains_key(&(k - 400_000_000)));
                    400
                }
                500_000_000..600_000_000 => {
                    assert!(duties.contains(&k));
                    500
                }
                600_000_000..700_000_000 => {
                    assert!(req_i.contains(&(k - 600_000_000)));
                    600
                }
                700_000_000..=700_000_001 => {
                    assert!(v >= 0);
                    700
                }
                710_000_000..720_000_000 => {
                    let s = k - 710_000_000;
                    assert!(active.contains(&s) && l[s].core);
                    710
                }
                720_000_461 => {
                    assert_eq!(v, 0);
                    720
                }
                730_000_000..740_000_000 => {
                    assert!(v >= 0);
                    730
                }
                740_000_000..750_000_000 => {
                    let s = k - 740_000_000;
                    if v != 0 {
                        assert!(l[s].core && l[s].marked != l[l[s].pre].marked && v > 0);
                    }
                    740
                }
                // Other indices do not occur in any high charge.
                654_907..1_964_721 | 220_000_000..222_000_000 => 999,
                _ => panic!("unexpected duty index {k}"),
            };
            let p = summary.entry(key).or_insert([0usize; 3]);
            p[if v == 0 {
                1
            } else if v < 0 {
                0
            } else {
                2
            }] += 1;
        }
        assert_eq!(br(720_000_461), 0);
        assert_eq!(br(700_000_001), 0);
        println!("Duty blocks, columns negative, zero, positive");
        for (label, counts) in summary {
            if label == 999 {
                println!("outside high formulas {counts:?}");
            } else {
                println!("{label} {counts:?}");
            }
        }
        println!("z0 numerator {}", br(700_000_000));
        let omega = fs::read("oePW7.bin").unwrap();
        assert_eq!(omega.len(), 59309814 * 4);
        assert!((0..59309814).all(|i| (0..=8500000).contains(&i32at(&omega, i))));
        let mut others = BTreeSet::new();
        for &s in &req_i {
            assert!(b.contains_key(&(600_000_000 + s)));
            assert!(!l[Self::corner(&l, s)].marked);
            if !l[s / 2].sel {
                assert_eq!(br(600_000_000 + s), 0);
                assert!(i32at(&omega, 58_000_000 + s) > 0);
                others.insert(s);
            }
            count[if l[s / 2].core {
                0
            } else if l[s / 2].sel {
                1
            } else {
                2
            }] += 1;
        }
        println!("specified I by T/S-minus-T/O {count:?} omitted {others:?}");
        assert_eq!(
            others.into_iter().collect::<Vec<_>>(),
            vec![39223, 39224, 39225, 39226, 78861, 78862, 124061, 124062]
        );
        let mut qq = HashMap::new();
        let mut records = lines("qq.txt");
        assert_eq!(row(&records.next().unwrap()), [D]);
        for a in records {
            let [v, k, u, g, val] = parse(&a);
            let [v, k, u, g] = [v, k, u, g].map(|a| a as usize);
            let j = rows[v].start + k;
            assert!(k < rows[v].n && h[j].marked && h[h[j].pre].marked && val > 0);
            assert_eq!(c.act(g, h[j].r), exchange(l[u].r));
            assert!(qq.insert([v, k, u, g], val).is_none());
        }
        assert_eq!(qq.len(), 2662);
        let mut trade = HashMap::new();
        let mut arm = HashMap::new();
        for a in lines("active.trade") {
            let [v, i, t, u, g, k] = parse(&a);
            assert!(matches!(k.abs(), 700_000_000 | 700_000_001));
            assert!(t == 0 || t == 1);
            assert!(
                trade
                    .insert(
                        [v, i, t, u, g].map(|x| x as usize),
                        k.signum() * br(k.unsigned_abs() as usize)
                    )
                    .is_none()
            );
        }
        for a in lines("active.arms") {
            let [k, v, i, u, g, j, y] = parse(&a);
            assert!((730_000_000..740_000_000).contains(&k));
            assert!(
                arm.insert([v, i, u, g, j, y].map(|x| x as usize), br(k as usize))
                    .is_none()
            );
        }
        assert_eq!((trade.len(), arm.len()), (170, 8051));
        let minp = fs::read("minhighfull.bin").unwrap();
        assert_eq!(minp.len(), 16 * NE);
        for (&s, &v) in &req_p {
            assert!(i64at(&minp, s) < (v + 30_000_000) * U);
        }
        let mut wall = HashMap::new();
        for a in lines("wall.rules") {
            let [i, p, q, x] = parse(&a);
            assert!(wall.insert([i as u32, p as u32, q as u32], x).is_none());
        }
        assert_eq!(wall.len(), 2323376);
        Self {
            c,
            l,
            h,
            rows,
            b,
            req_i,
            req_p,
            req_w,
            trade,
            arm,
            qq,
            omega,
            minp,
            wall,
        }
    }
    #[inline]
    fn corner(l: &[Slot], s: usize) -> usize {
        if s % 2 == 1 { s / 2 } else { l[s / 2].pre }
    }
    #[inline]
    fn duty(&self, k: usize) -> I {
        self.b.get(&k).copied().unwrap_or(0)
    }
    #[inline]
    fn om(&self, k: usize) -> I {
        i32at(&self.omega, k)
    }
}
include!("extras.rs");
include!("conditions.rs");
include!("domain.rs");
include!("spokes.rs");
include!("calc.rs");
include!("order.rs");
struct Paths {
    windows: String,
    work: String,
    edges: String,
    threads: usize,
}
impl Paths {
    fn lanes(&self) -> usize {
        self.threads.min(8)
    }
}

fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    assert_eq!(args.len(), 4, "expected RELEASE_WORK CROSS_DIR THREADS");
    let root = &args[1];
    let out = &args[2];
    assert!(std::path::Path::new(root).is_absolute() && std::path::Path::new(out).is_absolute());
    let paths = Paths {
        windows: format!("{root}/base/language-tables"),
        work: out.clone(),
        edges: format!("{root}/arms/audit/high/edges.bin"),
        threads: args[3].parse().unwrap(),
    };
    assert!(paths.threads > 0);
    std::env::set_current_dir(format!("{root}/d")).unwrap();
    let d = Data::new();
    order(&d);
    trades(&d);
    domain(&d, &paths);
    let marks = MarkSet::build(&d);
    let claims = Claims::read(&d, &marks);
    singleton_increments(&d, &claims);
    calc(&d, &marks, &claims, &paths);
    println!("PASS");
}
