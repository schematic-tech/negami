//! Independent arithmetic for the two-consecutive-low runs.
//! The outer loop visits the original register in order. It reconstructs
//! all expected tape keys rather than iterating over price test reports.
#[allow(dead_code)]
#[path = "../../lib/turns/support.rs"]
mod support;
use std::{
    collections::{BTreeMap, HashMap},
    fs::File,
    io::{BufRead, BufReader, Read},
};
type Z = i128;
type R = [u16; 6];
type Map<K, V> = HashMap<K, V>;

const STAR: R = [1296; 6];
const M: Z = 179625600000;
const D: Z = 28800000;
const U: Z = 2395008;
const K: Z = 2060000;
const N: usize = 654907;
const LAST: usize = 28997078;
const NEVER: Z = -(1 << 120);
fn txt(path: &str) -> impl Iterator<Item = String> {
    BufReader::new(File::open(path).unwrap_or_else(|_| panic!("no {path}")))
        .lines()
        .map(Result::unwrap)
}
fn parse(s: &str) -> Vec<Z> {
    s.split(|c: char| !c.is_ascii_digit() && c != '-')
        .filter(|s| !s.is_empty())
        .map(|s| s.parse::<Z>().unwrap())
        .collect()
}
fn ids(path: &str) -> Vec<usize> {
    txt(path).map(|s| s.parse().unwrap()).collect()
}
fn fields(path: &str, d: Z, mut emit: impl FnMut(u8, usize, Z)) {
    let mut r = txt(path);
    assert_eq!(r.next().unwrap().parse::<Z>().unwrap(), d);
    assert_eq!(M % d, 0);
    for l in r {
        let mut a = l.split_ascii_whitespace();
        let ch = a.next().unwrap().as_bytes()[0];
        let id = a.next().unwrap().parse().unwrap();
        let v = a.next().unwrap().parse::<Z>().unwrap();
        assert_eq!(a.next(), None);
        emit(ch, id, v * (M / d))
    }
}
fn i32at(x: &[u8], j: usize) -> i32 {
    i32::from_le_bytes(x[j * 4..j * 4 + 4].try_into().unwrap())
}
fn i64at(x: &[u8], j: usize) -> i64 {
    i64::from_le_bytes(x[j * 8..j * 8 + 8].try_into().unwrap())
}
struct FileRows<const LEN: usize>(BufReader<File>);
impl<const LEN: usize> FileRows<LEN> {
    fn open(path: &str) -> Self {
        Self(BufReader::with_capacity(
            1024 * 1024,
            File::open(path).unwrap(),
        ))
    }
    fn next(&mut self) -> [u8; LEN] {
        let mut a = [0; LEN];
        self.0.read_exact(&mut a).unwrap();
        a
    }
    fn done(&mut self) {
        assert!(self.0.fill_buf().unwrap().is_empty());
    }
}
struct Tape {
    f: FileRows<32>,
    n: usize,
}
impl Tape {
    fn new(path: &str, skip: u8) -> Self {
        let mut f = FileRows::open(path);
        let mut n = 0;
        loop {
            let s = f.0.fill_buf().unwrap();
            if s.is_empty() || s[0] != skip {
                break;
            }
            let a = f.next();
            assert_eq!(i32at(&a, 0), skip as i32);
            n += 1;
        }
        println!("{path} leading other requests {n}");
        Self { f, n: 0 }
    }
    fn take(&mut self, k: usize, b: usize, s: usize) -> Z {
        let x = self.f.next();
        self.n += 1;
        let got: [usize; 4] = std::array::from_fn(|i| usize::try_from(i32at(&x, i)).unwrap());
        assert_eq!(got, [80, k, b, s], "tape index {}", self.n);
        i128::from_le_bytes(x[16..].try_into().unwrap())
    }
}
#[derive(Clone, Default)]
struct Slot {
    who: usize,
    mark: bool,
    selected: bool,
    hot: bool,
    enabled: bool,
    prev: usize,
    next: usize,
    e: R,
    x: Z,
    y: Z,
    level: Z,
    base: [Z; 2],
    h_tri: Z,
    e37: [Z; 2],
    exc: u8,
    angle: bool,
    coin: bool,
}
struct Atlas {
    perm: Vec<Vec<u16>>,
    inv: [usize; 96],
}
fn flip([a, b, c, d, e, f]: R) -> R {
    [d, e, f, a, b, c]
}
impl Atlas {
    fn make() -> (Self, Vec<Slot>) {
        let mut d = support::Dict::new();
        d.rev.push(1296);
        d.inv.push(1296);
        let mut perm = d.maps;
        assert_eq!(perm.len(), 48);
        for q in &mut perm {
            q.push(1296);
        }
        for i in 0..48 {
            perm.push(d.rev.iter().map(|&j| perm[i][j as usize]).collect());
        }
        let inv = std::array::from_fn(|g| {
            (g / 48 * 48..g / 48 * 48 + 48)
                .find(|&h| (0..=1296).all(|j| perm[h][perm[g][j] as usize] as usize == j))
                .unwrap()
        });
        let atlas = Self { perm, inv };
        let mut a = Vec::<Slot>::new();
        let mut flags = vec![[false; 2]; 104290];
        for (k, f) in ["selected.txt", "statall"].iter().enumerate() {
            for i in ids(f) {
                assert!(!std::mem::replace(&mut flags[i][k], true));
            }
        }
        for (who, row) in txt("wide.rows").enumerate() {
            let [selected, hot] = flags[who];
            assert!(!hot || selected);
            let v: Vec<_> = row
                .split_ascii_whitespace()
                .skip(5)
                .map(|w| w.parse::<u16>().unwrap())
                .collect();
            let z = a.len();
            let n = v.len() / 2;
            assert!(n >= 4 && n <= 24 && n * 2 == v.len());
            for j in 0..n {
                let p = (j + n - 1) % n;
                let b = (j + 1) % n;
                let mark = v[2 * j + 1] == 1296;
                let e = [
                    if v[2 * p + 1] == 1296 { 1296 } else { v[2 * p] },
                    v[2 * j],
                    if mark { 1296 } else { v[2 * b] },
                    v[2 * j + 1],
                    d.inv[v[2 * j] as usize],
                    d.inv[v[2 * p + 1] as usize],
                ];
                a.push(Slot {
                    who,
                    selected,
                    hot,
                    enabled: selected,
                    mark,
                    e,
                    prev: z + p,
                    next: z + b,
                    ..Default::default()
                });
            }
        }
        assert_eq!(a.len(), N);
        for row in txt("passive.txt") {
            let x = parse(&row);
            if x[2] == 0 && x[3..] == [1296; 6] {
                let i = x[1] as usize;
                assert!(!a[i].selected);
                a[i].enabled = true;
            }
        }
        assert_eq!(a.iter().filter(|v| v.selected).count(), 87243);
        assert_eq!(a.iter().filter(|v| v.enabled).count(), 94607);
        for (i, line) in txt("slots.txt").enumerate() {
            a[i].x = parse(&line)[0];
        }
        fields("values.txt", D, |ch, k, v| match ch {
            b'v' if k < 2 * N && k % 2 == 1 => {
                assert!(!a[k / 2].selected);
                a[k / 2].level = v;
            }
            b'V' if (N..2 * N).contains(&k) => {
                assert!(a[k - N].selected);
                a[k - N].level = v;
            }
            _ => (),
        });
        for l in txt("e119exc.txt") {
            let x = parse(&l);
            a[x[0] as usize].exc = x[1] as u8;
        }
        let mut single = FileRows::<8>::open("e37single.bin");
        for i in 0..N {
            let row = single.next();
            a[i].e37 = [i32at(&row, 0) as Z, i32at(&row, 1) as Z];
            if !a[i].selected && (a[i].mark || a[a[i].prev].mark) {
                assert!(!a[i].enabled);
                if a[i].mark {
                    assert_eq!(a[i].level, 0);
                    assert_eq!(a[a[i].next].level, 0);
                }
            }
        }
        single.done();
        (atlas, a)
    }
    fn act(&self, g: usize, mut e: R) -> R {
        if g >= 48 {
            e[..3].reverse();
            e[3..].reverse();
        }
        e.map(|w| self.perm[g][w as usize])
    }
}
#[derive(Default)]
struct Prices {
    h: Map<usize, Z>,
    ex: Map<usize, Z>,
    ask: Map<usize, Z>,
    adjust: Map<(usize, usize, usize), Z>,
    old: Map<(usize, usize, usize), (Z, usize)>,
    angles: Map<(usize, bool, usize), Z>,
    z: Map<(usize, bool, [usize; 4]), Z>,
    x: Map<(usize, bool, R), Z>,
    w: Map<[usize; 4], Z>,
    y: Map<[usize; 4], Z>,
}
fn get<T: std::hash::Hash + Eq>(map: &Map<T, Z>, k: T) -> Z {
    map.get(&k).copied().unwrap_or(0)
}
impl Prices {
    fn make(a: &mut [Slot]) -> (Self, Vec<Z>) {
        let mut c = Self::default();
        let mut p = vec![0; LAST + 1];
        fields("closed.txt", M, |ch, i, x| {
            assert!(x != 0);
            let k = match ch {
                b'y' => &mut a[i].y,
                b'p' => &mut p[i],
                _ => panic!(),
            };
            assert_eq!(std::mem::replace(k, x), 0);
        });
        assert!(a.iter().all(|v| v.y != 0));
        assert_eq!(p[0], 0);
        fields("duty.txt", D, |kind, i, v| {
            let t = match kind {
                b'b' => &mut c.h,
                b'e' => &mut c.ex,
                _ => panic!(),
            };
            assert!(t.insert(i, v).is_none());
        });
        for s in txt("active.req") {
            let r = parse(&s);
            let id = r[0] as usize;
            if (400000000..500000000).contains(&id) {
                let key = id - 400000000;
                if let Some(z) = c.ask.insert(key, r[4]) {
                    assert_eq!(z, r[4]);
                }
            }
        }
        assert_eq!(c.ask.len(), 21350);
        let mut direct = vec![false; N];
        for k in ids("active.direct") {
            direct[k] = true;
        }
        for (k, v) in a.iter_mut().enumerate() {
            let mut h = K * M;
            let mut e = K * M;
            if v.hot {
                h += get(&c.h, k);
                e += get(&c.ex, k);
            } else {
                e += 1657500 * M;
            }
            if direct[k] {
                assert!(v.hot);
                h += get(&c.h, 710000000 + k);
            }
            let deduction = get(&c.h, 740000000 + k);
            if deduction != 0 {
                assert!(v.hot);
                assert_ne!(v.mark, v.e[0] == 1296);
            }
            v.base = [h, e];
            v.h_tri = h - 2 * deduction;
        }
        for r in txt("gamma.txt") {
            let w = parse(&r);
            assert!(c
                .adjust
                .insert((w[0] as usize, w[1] as usize, w[2] as usize), w[3])
                .is_none());
        }
        for r in txt("pairs.txt") {
            let w = parse(&r);
            assert!(c
                .old
                .insert(
                    (w[0] as usize, w[1] as usize, w[2] as usize),
                    (w[3], w[4] as usize)
                )
                .is_none());
        }
        for r in txt("angle.fees") {
            let w = parse(&r);
            let i = w[0] as usize;
            if w[2] != 0 || w[4] != 0 {
                continue;
            }
            a[i].angle = true;
            assert!(c
                .angles
                .insert((i, w[1] != 0, w[3] as usize), w[5])
                .is_none());
        }
        let mut req = Map::new();
        fields("wings.txt", D, |t, j, r| {
            if matches!(t, b'Z' | b'W' | b'X' | b'Y') && r != 0 {
                assert!(r > 0);
                assert!(req.insert((t, j), r).is_none());
            }
        });
        let mut sw = 0;
        for f in ["tt.txt", "exterior.txt"] {
            for l in txt(f) {
                let t = l.as_bytes()[0];
                let s = parse(&l);
                let v = s[0] as usize;
                let Some(val) = req.remove(&(t, v)) else {
                    continue;
                };
                let sig = |p: usize| {
                    std::array::from_fn::<usize, 4, _>(|j| {
                        s.get(p + j)
                            .copied()
                            .unwrap_or_default()
                            .try_into()
                            .unwrap()
                    })
                };
                match t {
                    b'Z' => {
                        let id = s[1] as usize;
                        a[id / 2].coin = true;
                        let k = if l.contains(" I ") {
                            [0, s[2] as usize, s[3] as usize, s[4] as usize]
                        } else {
                            assert!(l.contains(" P "));
                            sig(2)
                        };
                        assert!(c.z.insert((id / 2, id % 2 == 0, k), val).is_none());
                    }
                    b'X' => {
                        let u = s[1] as usize;
                        let rec = std::array::from_fn(|j| s[j + 3] as u16);
                        a[u].coin = true;
                        assert!(s[2].abs() == 1);
                        assert!(c.x.insert((u, s[2] == 1, rec), val).is_none());
                    }
                    b'W' => {
                        assert!(l.contains(" P "));
                        assert!(c.w.insert(sig(1), val).is_none());
                    }
                    b'Y' => {
                        if s[1] == 80 {
                            assert!(c.y.insert(sig(2), val).is_none());
                        } else {
                            assert_eq!(s[1], 87);
                            sw += 1;
                        }
                    }
                    _ => panic!(),
                }
            }
        }
        assert!(req.is_empty());
        println!(
            "nonzero transfer entries W Z Y_pair Y_other X {} {} {} {} {}",
            c.w.len(),
            c.z.len(),
            c.y.len(),
            sw,
            c.x.len()
        );
        (c, p)
    }
}
// A side is described by its first-end bit. The second and exposed
// sides are computed separately, in their respective native readings.
#[derive(Clone, Copy, Debug)]
struct End {
    corner: usize,
    open: usize,
    later: bool,
}
impl End {
    fn new(a: &[Slot], i: usize, before: bool) -> Self {
        if before {
            Self {
                corner: a[i].prev,
                open: a[i].prev,
                later: true,
            }
        } else {
            Self {
                corner: i,
                open: a[i].next,
                later: false,
            }
        }
    }
    fn side(self) -> usize {
        2 * self.open + usize::from(self.later)
    }
}
#[derive(Default)]
struct Count {
    count: usize,
    zero: usize,
    min: Option<(Z, usize, usize, usize)>,
}
impl Count {
    fn record(&mut self, k: usize, side: usize, m: usize, value: Z) {
        assert!(value >= 0, "negative {value} at k={k}, b={side}, m={m}");
        self.count += 1;
        self.zero += usize::from(value == 0);
        let row = (value, k, side, m);
        if self.min.is_none_or(|v| v > row) {
            self.min = Some(row);
        }
    }
}
fn main() {
    let arg = std::env::args_os().nth(1).expect("input directory");
    std::env::set_current_dir(arg).unwrap();
    let (maps, mut slots) = Atlas::make();
    let (mut costs, p) = Prices::make(&mut slots);
    let mut ed = FileRows::<12>::open("wide.edges");
    let mut sides = FileRows::<16>::open("wide.sides");
    let mut oeh = FileRows::<8>::open("oePW7.bin");
    let mut oee = FileRows::<8>::open("ee85.bin");
    let mut e3 = FileRows::<8>::open("e3exact.bin");
    let mut minhigh = FileRows::<16>::open("minhighfull.bin");
    let mut q2 = FileRows::<20>::open("q2expanded.bin");
    let mut q139 = FileRows::<16>::open("q139.bin");
    let mut tp = Tape::new("radial.pwb", 87);
    let mut tq = Tape::new("radial.iq", 73);
    let h = ed.next();
    for (i, n) in [104290, N, LAST + 1].into_iter().enumerate() {
        assert_eq!(i32at(&h, i), n as i32);
    }
    let mut raw = 0;
    let mut marked = 0;
    let mut matched = 0;
    let mut tr_abs = [0; 2];
    let mut qr_abs = [0; 2];
    let mut bill = [0; 3];
    let mut extrema = BTreeMap::<[usize; 4], Count>::new();
    let mut fold = [0; 2];
    let mut oldk = None;
    let mut nsym = 0;
    for k in 0..=LAST {
        let data = ed.next();
        let leg = sides.next();
        let ev = e3.next();
        let hi = minhigh.next();
        let pair = [oeh.next(), oee.next()];
        if k == 0 {
            assert_eq!(data, [0; 12]);
            continue;
        }
        let [i, j, o] = std::array::from_fn(|z| usize::try_from(i32at(&data, z)).unwrap());
        let g = o >> 3;
        assert!(oldk.is_none_or(|old| old < (i, j, g)));
        oldk = Some((i, j, g));
        assert_eq!(maps.act(g, slots[j].e), flip(slots[i].e));
        assert!((i, g) <= (j, maps.inv[g]));
        let fixed = i == j && maps.inv[g] == g;
        let tied = fixed && g < 48;
        assert_eq!((o & 4) != 0, tied);
        if i64at(&leg, 0) == i64::MAX {
            assert_eq!(p[k], 0);
            continue;
        }
        raw += 1;
        let (base, tag) = costs.old.remove(&(i, j, g)).unwrap_or_default();
        if fixed {
            fold[usize::from(!tied)] += 1;
        }
        if tied {
            assert_eq!((base, p[k]), (0, 0));
        }
        for b in 0..2 {
            let ends = [
                End::new(&slots, i, b != 0),
                End::new(&slots, j, (b == 0) ^ (g >= 48)),
            ];
            let first = &slots[ends[0].corner];
            let second = &slots[ends[1].corner];
            let ax = first.mark;
            assert_eq!(ax, second.mark);
            assert_eq!(ax, (o & (2 >> b)) != 0);
            let selected = usize::from(first.selected) + usize::from(second.selected);
            let hots = usize::from(first.hot) + usize::from(second.hot);
            let active = ends.iter().any(|e| slots[e.open].enabled);
            let sign = if b == 0 { 1 } else { -1 };
            let default = first.x + second.x + sign * base;
            let demand = 2 * (first.y + second.y + sign * p[k] + default * M);
            let key = 2 * k + b;
            let alias = 2 * k + if tied { 0 } else { b };
            let mut probes = [None; 4];
            let mut actual = 0;
            if ax {
                marked += 1;
                let r = q2.next();
                let a = q139.next();
                assert_eq!(i32at(&r, 0), key as i32);
                assert_eq!(i32at(&a, 0), key as i32);
                assert_eq!(active, selected > 0);
                for mask in 0..4 {
                    let slack = i32at(&r, 1 + mask) as Z;
                    let more = if mask < 3 {
                        i32at(&a, 1 + mask) as Z
                    } else {
                        0
                    };
                    assert!(slack >= 0 && more >= 0);
                    if slack == 0 {
                        qr_abs[0] += 1;
                        continue;
                    }
                    let v = if active {
                        tq.take(k, b, mask)
                    } else {
                        -2 * M * (slack + more)
                    };
                    if v == NEVER {
                        qr_abs[1] += 1;
                        continue;
                    }
                    probes[mask] = Some(v);
                }
            } else {
                let turn = |end: End| {
                    let c = &slots[end.corner];
                    if tag == 0 {
                        return c.x;
                    }
                    let (t, u) = if end.later { (0, tag) } else { (tag, 0) };
                    costs.adjust[&(end.corner, t, u)]
                };
                actual = turn(ends[0]) + turn(ends[1]) + sign * base;
                let value = i64at(&hi, b) as Z;
                if tied {
                    assert_eq!(value, i64at(&hi, 0) as Z);
                    assert_eq!(i32at(&ev, b), i32at(&ev, 0));
                }
                if active {
                    let z = tp.take(k, b, 0);
                    if z == NEVER {
                        tr_abs[1] += 1;
                    } else {
                        probes[0] = Some(z);
                    }
                } else if value < (1 << 59) {
                    assert_eq!(selected, 0);
                    probes[0] = Some(0);
                } else {
                    tr_abs[0] += 1;
                }
                let mut e = 0;
                for t in ends {
                    let price = slots[t.open].level;
                    e += if t.later { price } else { -price };
                }
                probes[3] = Some(2 * e);
            }
            for (m, z) in probes.into_iter().enumerate() {
                let Some(mut need) = z else {
                    continue;
                };
                need += demand;
                let mut got = 0;
                for (idx, e) in ends.into_iter().enumerate() {
                    let v = &slots[e.open];
                    let kind = (m >> idx) & 1;
                    got += if kind == 0 && !ax {
                        v.h_tri
                    } else {
                        v.base[kind]
                    };
                    if kind == 1 && v.angle {
                        let key = if ax { 0 } else { key };
                        let duty = costs
                            .angles
                            .get(&(e.open, e.later, key))
                            .copied()
                            .unwrap_or_else(|| get(&costs.angles, (e.open, e.later, 0)));
                        need += 2 * duty;
                        if duty != 0 {
                            bill[0] += 1;
                        }
                    }
                }
                if ax {
                    got += 4 * M * K;
                    if m == 0 {
                        got += 2 * M * (547 + default.max(0));
                    } else {
                        let mut q = 0;
                        for (idx, e) in ends.into_iter().enumerate() {
                            if (m >> idx) & 1 == 0 {
                                let flag = if e.later { 8 } else { 4 };
                                if slots[e.open].exc & flag != 0 {
                                    q = 1100000;
                                }
                            }
                        }
                        got += 2
                            * M
                            * Z::from(m.count_ones())
                            * (32700000 + 174166 + 758750 + 1100000 - q);
                    }
                } else {
                    let ext = m == 3;
                    let row = [k, ends[0].corner, ends[1].corner, m];
                    if selected == 2 {
                        let r = get(&costs.w, row) + if ext { get(&costs.y, row) } else { 0 };
                        got += 2 * r;
                        bill[1] += usize::from(r != 0);
                    }
                    for (idx, e) in ends.into_iter().enumerate() {
                        let s = &slots[e.open];
                        if !s.selected || !s.coin {
                            continue;
                        }
                        let wing = if selected == 2 {
                            row
                        } else {
                            [0, s.who, e.corner, m]
                        };
                        let mut tax = get(&costs.z, (e.open, e.later, wing));
                        if ext {
                            let view = if selected == 2 {
                                let g2 = if idx == 0 { g } else { maps.inv[g] };
                                let other = &slots[ends[1 - idx].open];
                                maps.act(g2, flip(other.e))
                            } else {
                                STAR
                            };
                            tax += get(&costs.x, (e.open, e.later, view));
                        }
                        need += 2 * tax;
                        bill[2] += usize::from(tax > 0);
                    }
                    let typ = usize::from(ext);
                    let mut extra = if hots == 2 {
                        0
                    } else {
                        M * (i32at(&pair[typ], alias % 2) as Z - i128::from(ext && hots == 1))
                    };
                    if ext {
                        extra += get(&costs.ex, 300000000 + alias);
                        for e in ends {
                            extra += slots[e.open].e37[e.side() % 2] * M;
                        }
                        got += 2
                            * (extra
                                + M * (103 + actual.max(0) + i32at(&ev, alias % 2) as Z + 174166));
                    } else {
                        let r = i64at(&hi, b) as Z;
                        assert!(
                            r >= 0 && r < (1 << 59),
                            "finite high lower bound k {k} {b} {r}"
                        );
                        let r = r * (M / U);
                        let w = (actual + 103) * M;
                        if let Some(&t) = costs.ask.get(&alias) {
                            matched += 1;
                            extra += get(&costs.h, 400000000 + alias);
                            // At a targeted H use exactly its promised bill and the
                            // nonnegative fractional remainder of 12 r3 / U.
                            let min = r - 30_000_000 * M;
                            if min > t * M {
                                nsym += 1;
                            }
                            got += 2 * (extra + w.max((t * M).min(min)));
                        } else {
                            extra += get(&costs.h, 300000000 + alias);
                            got += 2 * (extra + w.max(r - 30_000_000 * M));
                        }
                    }
                }
                let residual = got - need;
                if residual < 0 {
                    println!("failed k{k} b{b} m{m} input{} {} raw{default} need{need} got{got} res{residual}",ends[0].corner,ends[1].corner);
                }
                extrema
                    .entry([if ax { 4 } else { 3 }, selected, m, usize::from(active)])
                    .or_default()
                    .record(k, b, m, residual);
            }
        }
    }
    for i in [&mut ed] {
        i.done();
    }
    sides.done();
    e3.done();
    minhigh.done();
    q2.done();
    q139.done();
    for mut entry in [oeh, oee] {
        for _ in LAST * 2 + 2..58_000_000 + 2 * N {
            let mut t = [0; 4];
            entry.0.read_exact(&mut t).unwrap();
        }
        entry.done();
    }
    tp.f.done();
    tq.f.done();
    assert!(costs.old.is_empty());
    assert_eq!(raw, 19354374);
    assert_eq!(marked, 6908629);
    assert_eq!(tp.n, 13202458);
    println!(
        "eligible {raw} fixed {fold:?} marked {marked} charged requests P3 {} P4 {}",
        tp.n, tq.n
    );
    println!("excluded T {tr_abs:?} Q {qr_abs:?} targeted {matched} clipped {nsym}");
    println!("nonzero exterior transport, receipt, wing {bill:?}");
    let mut all = 0;
    for (key, z) in extrema {
        let (v, k, b, m) = z.min.unwrap();
        all += z.count;
        println!("{key:?} {} {} min {v} at {k} {b} {m}", z.count, z.zero);
    }
    println!("{all} inequalities passed in units of 1/{} ppb", 2 * M);
}
