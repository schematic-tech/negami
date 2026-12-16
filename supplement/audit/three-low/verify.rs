//! Independent arithmetic for a quadrangle with three successive selected lows.
#[allow(dead_code, unused_imports)]
#[path = "../../lib/quads/pricer.rs"]
mod four;
#[allow(dead_code)]
#[path = "../../lib/turns/support.rs"]
mod support;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, Read};
type U = usize;
type Key = [U; 3];
type E = [u16; 6];
const B: u16 = 1296;
const BLANK: E = [B; 6];
const N: U = 654907;
const M: i128 = 179_625_600_000;
const K: i128 = 2_060_000;
const VOID: i128 = -(1i128 << 120);
fn rows(path: &str) -> impl Iterator<Item = String> + use<> {
    BufReader::new(File::open(path).unwrap_or_else(|_| panic!("open {path}")))
        .lines()
        .map(Result::unwrap)
}
fn numbers(s: &str) -> Vec<i64> {
    s.split(|c: char| !c.is_ascii_digit() && c != '-')
        .filter(|f| !f.is_empty())
        .map(|w| w.parse().unwrap())
        .collect()
}
fn num(path: &str) -> impl Iterator<Item = Vec<i64>> + use<> {
    rows(path).map(|s| numbers(&s))
}
fn first(path: &str) -> Vec<U> {
    num(path).map(|r| r[0] as U).collect()
}
fn prices(path: &str) -> impl Iterator<Item = (u8, U, i128)> + use<> {
    let mut v = rows(path);
    let scale: i128 = v.next().unwrap().parse().unwrap();
    assert!(scale > 0 && M % scale == 0);
    v.map(move |s| {
        let mut it = s.split_ascii_whitespace();
        let kind = it.next().unwrap().as_bytes()[0];
        let key = it.next().unwrap().parse().unwrap();
        let amount = it.next().unwrap().parse::<i128>().unwrap();
        assert!(it.next().is_none());
        (kind, key, amount * (M / scale))
    })
}
fn next<const L: usize>(f: &mut BufReader<File>) -> [u8; L] {
    let mut b = [0; L];
    f.read_exact(&mut b).unwrap();
    b
}
fn int(v: &[u8]) -> usize {
    u32::from_le_bytes(v[..4].try_into().unwrap()) as usize
}
fn key(v: &[u8]) -> Key {
    std::array::from_fn(|j| int(&v[j * 4..]))
}
fn sw([a, b, c, d, e, f]: E) -> E {
    [d, e, f, a, b, c]
}
fn values<T: Copy + TryFrom<i64>, const L: usize>(v: &[i64]) -> [T; L] {
    std::array::from_fn(|i| T::try_from(v[i]).ok().unwrap())
}
struct Charts {
    dict: support::Dict,
    inverse: [usize; 96],
    best: Vec<usize>,
    allowed: HashSet<[u16; 4]>,
}
impl Charts {
    fn new() -> Self {
        let mut d = support::Dict::new();
        d.inv.push(B);
        d.rev.push(B);
        for v in &mut d.maps {
            v.push(B);
        }
        let inverse = std::array::from_fn(|g| {
            (0..48)
                .find(|&h| (0..1296).all(|u| d.maps[h][d.maps[g % 48][u] as usize] as usize == u))
                .unwrap()
                + 48 * (g / 48)
        });
        let arg = (0..B as usize)
            .map(|i| {
                let least = (0..48).map(|h| d.maps[h][i]).min().unwrap();
                (0..48)
                    .filter(|&h| d.maps[h][i] == least)
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let best = arg.iter().map(|v| v[0]).collect();
        let mut allowed = HashSet::new();
        for &q in four::prepare().terms() {
            let [a, b, c, e] = q;
            for angles in [q, [e, c, b, a].map(|t| d.rev[t as usize])] {
                for &g in &arg[angles[1] as usize] {
                    let [l, x, y, r] = angles.map(|v| d.maps[g][v as usize]);
                    for u in [l, B] {
                        for v in [r, B] {
                            allowed.insert([u, x, y, v]);
                        }
                    }
                }
            }
        }
        println!(
            "Exterior four-word patterns in minimum centre frames {}",
            allowed.len()
        );
        Self {
            dict: d,
            inverse,
            best,
            allowed,
        }
    }
    fn view(&self, mut e: E, g: usize) -> E {
        if g >= 48 {
            e.swap(0, 2);
            e.swap(3, 5);
            e = e.map(|x| self.dict.rev[x as U]);
        }
        e.map(|x| self.dict.maps[g % 48][x as U])
    }
    fn cycle(&self, v: &[i64]) -> Vec<E> {
        let r = &v[5..];
        let n = r.len() / 2;
        assert!(r.len() == 2 * n && (4..=24).contains(&n));
        (0..n)
            .map(|i| {
                let j = (i + n - 1) % n;
                let next = ((i + 1) % n) * 2;
                let t = r[2 * i] as u16;
                let y = r[2 * i + 1] as u16;
                [
                    if r[2 * j + 1] == i64::from(B) {
                        B
                    } else {
                        r[2 * j] as u16
                    },
                    t,
                    if y == B { B } else { r[next] as u16 },
                    y,
                    self.dict.inv[t as usize],
                    self.dict.inv[r[2 * j + 1] as usize],
                ]
            })
            .collect()
    }
    fn permits(&self, a: E, b: E) -> bool {
        let tr = &self.dict.maps[self.best[a[1] as usize]];
        self.allowed
            .contains(&[a[0], a[1], b[1], b[2]].map(|i| tr[i as usize]))
    }
}
#[derive(Clone, Copy)]
struct Arm {
    code: U,
    angle: U,
    i: U,
    g: U,
    positive: bool,
    opposite: E,
    initial: i128,
    corrected: i128,
}
struct Geometry {
    ch: Charts,
    low: Vec<E>,
    heat: Vec<bool>,
    next: Vec<U>,
    prev: Vec<U>,
    sides: Vec<[Vec<Arm>; 2]>,
    original: Vec<i128>,
    updated: Vec<i128>,
}
impl Geometry {
    fn collect() -> Self {
        let ch = Charts::new();
        let selected = first("selected.txt").into_iter().collect::<HashSet<_>>();
        let hot = first("statall").into_iter().collect::<HashSet<_>>();
        let mut active = vec![];
        let mut heat = vec![];
        let mut low = vec![];
        let mut next = vec![];
        let mut prev = vec![];
        for (i, row) in num("wide.rows").enumerate() {
            let offset = low.len();
            let c = ch.cycle(&row);
            for k in 0..c.len() {
                active.push(selected.contains(&i));
                heat.push(hot.contains(&i));
                next.push(offset + (k + 1) % c.len());
                prev.push(offset + (k + c.len() - 1) % c.len());
            }
            low.extend(c);
        }
        let original = num("slots.txt")
            .map(|v| i128::from(v[0]) * M)
            .collect::<Vec<_>>();
        let mut updated = vec![0; N];
        let mut prices = vec![0; 28_997_079];
        let mut used = vec![false; N];
        let mut yes = vec![false; prices.len()];
        for (c, k, v) in self::prices("closed.txt") {
            match c {
                b'y' => {
                    assert!(!std::mem::replace(&mut used[k], true));
                    updated[k] = v;
                }
                b'p' => {
                    assert!(!std::mem::replace(&mut yes[k], true));
                    prices[k] = v;
                }
                _ => panic!(),
            }
        }
        assert!(used.iter().all(|&q| q));
        assert_eq!((low.len(), original.len(), updated.len()), (N, N, N));
        let mut old = HashMap::new();
        for row in num("pairs.txt") {
            let k: Key = values(&row);
            assert!(old.insert(k, i128::from(row[3]) * M).is_none());
        }
        let select = std::fs::read("selected.mask").unwrap();
        let mut side_file = BufReader::new(File::open("wide.sides").unwrap());
        let edges = std::fs::read("wide.edges").unwrap();
        assert_eq!(select.len(), 28_997_079);
        assert_eq!(edges.len(), (select.len() + 1) * 12);
        assert_eq!(prices.len(), select.len());
        let mut count = 0;
        let mut sides = vec![[vec![], vec![]]; N];
        for (k, v) in edges[12..].chunks_exact(12).enumerate() {
            let live =
                i64::from_le_bytes(self::next::<16>(&mut side_file)[..8].try_into().unwrap())
                    != i64::MAX;
            if k == 0 {
                assert_eq!(select[k], 0);
                continue;
            }
            let [s, t, flags] = key(v);
            let g = flags / 8;
            if !active[s] || !active[t] || !live {
                assert_eq!(select[k], 0);
                continue;
            }
            assert_eq!(select[k], 1);
            count += 1;
            assert_eq!(sw(low[s]), ch.view(low[t], g));
            let fee = old.get(&[s, t, g]).copied().unwrap_or(0);
            if s == t && g == ch.inverse[g] && g < 48 {
                assert_eq!((fee, prices[k]), (0, 0));
            }
            for (id, a, b, h) in [(2 * k, s, t, g), (2 * k + 1, t, s, ch.inverse[g])] {
                if id % 2 == 1 && a == b && g == h {
                    continue;
                }
                for (w, corner) in [(0, a), (1, prev[a])] {
                    let after = (w == 0) == (h < 48);
                    let other = if after { prev[b] } else { b };
                    assert_eq!(low[corner][3] == B, low[other][3] == B);
                    if low[corner][3] != B {
                        continue;
                    }
                    let exposed = if after { prev[b] } else { next[b] };
                    // The default and correction side fees are read at the first native
                    // end of the contact. Reversing the directed presentation
                    // interchanges side exactly for direct charts.
                    let sign = if (w == 0) ^ ((id & 1) == 1 && g < 48) {
                        1
                    } else {
                        -1
                    };
                    sides[corner][w].push(Arm {
                        code: id,
                        angle: other,
                        i: exposed,
                        g: h,
                        positive: after,
                        opposite: sw(ch.view(low[exposed], h)),
                        initial: sign * fee,
                        corrected: sign * prices[k],
                    });
                }
            }
        }
        assert_eq!(count, 1_159_587);
        assert!(side_file.fill_buf().unwrap().is_empty());
        let paths = sides.iter().map(|x| x[0].len() * x[1].len()).sum::<usize>();
        println!("Selected eligible contacts {count}, SSS paths {paths}");
        assert_eq!(paths, 10_055_267);
        Self {
            ch,
            low,
            heat,
            next,
            prev,
            sides,
            original,
            updated,
        }
    }
}

#[derive(Default)]
struct Charges {
    receipt: HashMap<Key, i128>,
    wing: HashMap<(usize, bool, E), i128>,
    angle: HashMap<(usize, bool, Key), i128>,
    grants: HashMap<(u8, U), i128>,
    direct: HashSet<U>,
    targets: HashMap<Key, (U, i128)>,
    high: HashMap<Key, i128>,
    level: Vec<i128>,
}
impl Charges {
    fn new() -> Self {
        let mut a = Self::default();
        a.level = vec![0; N];
        for (c, id, v) in prices("values.txt") {
            if c == b'V' && (N..2 * N).contains(&id) {
                a.level[id - N] = v;
            }
        }
        for (c, id, v) in prices("duty.txt") {
            if c == b'b' || c == b'e' {
                assert!(a.grants.insert((c, id), v).is_none());
            }
        }
        a.direct = first("active.direct").into_iter().collect();
        for x in num("active.req") {
            let id = x[0] as usize;
            if !(500_000_000..600_000_000).contains(&id) {
                continue;
            }
            let grant = (id, i128::from(x[4]) * M);
            let k: Key = values(&x[5..]);
            if let Some(other) = a.targets.insert(k, grant) {
                assert_eq!(grant, other)
            }
        }
        for x in num("wall.rules") {
            let k: Key = values(&x);
            assert!(a.high.insert(k, i128::from(x[3]) * M).is_none());
        }
        let mut coin = HashMap::new();
        for (c, id, v) in prices("wings.txt") {
            if c == b'X' || c == b'Y' {
                assert!(v >= 0);
                if v > 0 {
                    assert!(coin.insert((c, id), v).is_none());
                }
            }
        }
        for s in rows("exterior.txt") {
            let n = numbers(&s);
            let c = s.as_bytes()[0];
            let Some(v) = coin.remove(&(c, n[0] as usize)) else {
                continue;
            };
            match c {
                b'X' => {
                    let k = (n[1] as usize, n[2] > 0, values(&n[3..]));
                    assert!(a.wing.insert(k, v).is_none());
                }
                b'Y' if n[1] == 87 => {
                    assert_eq!(n[5], 1);
                    assert!(a.receipt.insert(values(&n[2..]), v).is_none());
                }
                b'Y' => assert_eq!(n[1], 80),
                _ => panic!(),
            }
        }
        assert!(coin.is_empty());
        for txt in rows("angle.fees") {
            let v = txt
                .split_ascii_whitespace()
                .map(|n| n.parse::<i128>().unwrap())
                .collect::<Vec<_>>();
            if v[2] == 0 && v[3] != 0 {
                continue;
            }
            let k = std::array::from_fn(|j| v[2 + j] as usize);
            let name = (v[0] as usize, v[1] != 0, k);
            assert!(a.angle.insert(name, v[5]).is_none());
        }
        println!(
            "High rules {}, targets {}, marked wing receipts {}",
            a.high.len(),
            a.targets.len(),
            a.receipt.len()
        );
        a
    }
    fn duty(&self, c: u8, id: usize) -> i128 {
        self.grants.get(&(c, id)).copied().unwrap_or(0)
    }
    fn direct_extra(&self, a: &Geometry, i: usize, out: bool) -> i128 {
        let value = match (a.heat[i], out) {
            (true, true) => self.duty(b'e', i),
            (true, false) => self.duty(b'b', i),
            (false, true) => 1_657_500 * M,
            (false, false) => 0,
        };
        value
            + if !out && self.direct.contains(&i) {
                self.duty(b'b', 710_000_000 + i)
            } else {
                0
            }
    }
    fn end(&self, u: Arm, role: Key) -> (i128, i128) {
        let price = self.level[u.i];
        let val = self
            .angle
            .get(&(u.i, u.positive, role))
            .or_else(|| self.angle.get(&(u.i, u.positive, [0; 3])))
            .copied()
            .unwrap_or(0);
        (if u.positive { price } else { -price }, val)
    }
}
#[derive(Default)]
struct Totals {
    n: u64,
    zero: u64,
    negative: u64,
    least: Option<(i128, Key)>,
}
impl Totals {
    fn add(&mut self, role: Key, margin: i128) {
        self.n += 1;
        self.zero += u64::from(margin == 0);
        if margin < 0 {
            self.negative += 1;
            if self.negative < 4 {
                println!("Deficit {role:?} {margin}")
            }
        }
        if self.least.is_none_or(|m| m > (margin, role)) {
            self.least = Some((margin, role));
        }
    }
    fn display(&self, label: &str) {
        println!(
            "{label} count {} zero {} negative {} minimum {:?}",
            self.n, self.zero, self.negative, self.least
        );
        assert_eq!((self.negative, self.zero), (0, 0));
        assert!(self.least.is_some());
    }
}
fn scan(a: &Geometry, f: &Charges) {
    let mut seen = HashSet::<Key>::new();
    let mut duplicate = 0usize;
    for v in std::fs::read("obs.bin").unwrap().chunks_exact(28) {
        if int(v) == 87 && int(&v[16..]) == 1 {
            if !seen.insert(key(&v[4..])) {
                duplicate += 1
            }
        }
    }
    println!("Enumerated W-E keys {} duplicates {duplicate}", seen.len());
    let mut hfile = BufReader::new(File::open("radial.pwb").unwrap());
    let mut efile = BufReader::new(File::open("e4exact.bin").unwrap());
    let mut high = Totals::default();
    let mut ext = Totals::default();
    let mut enumerated = Totals::default();
    let mut count = [0usize; 9];
    let mut by = HashMap::<U, u64>::new();
    let mut used = HashSet::new();
    for (i, ls) in a.sides.iter().enumerate() {
        for &l in &ls[0] {
            for &r in &ls[1] {
                let id = [i, l.code, r.code];
                let correction = a.updated[i]
                    + a.updated[l.angle]
                    + a.updated[r.angle]
                    + l.corrected
                    + r.corrected;
                let baseline = 4 * K * M - 2 * correction;
                let h = next::<32>(&mut hfile);
                assert_eq!(int(&h), 87);
                assert_eq!(key(&h[4..]), id);
                let level = i128::from_le_bytes(h[16..32].try_into().unwrap());
                if level == VOID {
                    count[0] += 1;
                } else {
                    let (gift, reserve) = if let Some(&(j, v)) = f.targets.get(&id) {
                        count[1] += 1;
                        let g = f.duty(b'b', j);
                        count[8] += usize::from(g < 0);
                        count[2] += usize::from(g > 0);
                        (g, v)
                    } else {
                        count[3] += 1;
                        let v = f.high[&id];
                        assert!(v >= 0);
                        (0, v)
                    };
                    let direct = f.direct_extra(a, l.i, false) + f.direct_extra(a, r.i, false);
                    let margin = baseline + direct + 2 * (547 * M + reserve + gift) - level;
                    high.add(id, margin);
                }
                let e = next::<16>(&mut efile);
                assert_eq!(key(&e), id);
                let bonus = i128::from(i32::from_le_bytes(e[12..].try_into().unwrap()));
                let have = seen.remove(&id);
                let valid = a.ch.permits(r.opposite, l.opposite);
                count[4 + 2 * usize::from(valid) + usize::from(have)] += 1;
                if valid && !have && count[6] < 4 {
                    println!("Missing {id:?}")
                }
                if !valid && !have {
                    continue;
                }
                let original = a.original[i]
                    + a.original[l.angle]
                    + a.original[r.angle]
                    + l.initial
                    + r.initial;
                let direct = f.direct_extra(a, l.i, true) + f.direct_extra(a, r.i, true);
                let (v, fl) = f.end(l, id);
                let (w, fr) = f.end(r, id);
                let y = f.receipt.get(&id).copied().unwrap_or(0);
                if y != 0 {
                    used.insert(id);
                }
                for (arm, lev) in [(l, fl), (r, fr)] {
                    if lev != 0 {
                        *by.entry(arm.i).or_default() += 1;
                    }
                }
                let margin = baseline
                    + direct
                    + 2 * ((32_700_000 + 174_166 + bonus) * M - original - v - w - fl - fr + y);
                if valid {
                    ext.add(id, margin);
                }
                if have {
                    enumerated.add(id, margin);
                }
            }
        }
    }
    assert!(efile.fill_buf().unwrap().is_empty());
    println!(
        "Impossible H, targeted H, positive target, unmodified H, E (00,01,10,11), negative target {count:?} unused {} receipts {} angle slots {}",
        seen.len(),
        used.len(),
        by.len()
    );
    println!(
        "Marked charge multiplicities {:?}",
        by.into_iter().collect::<BTreeMap<_, _>>()
    );
    assert!(seen.is_empty() && used.len() == f.receipt.len() && count[5] == 0 && count[6] == 0);
    high.display("H");
    ext.display("E four words");
    enumerated.display("E enumerated");
}
fn main() {
    let argv = std::env::args().collect::<Vec<_>>();
    std::env::set_current_dir(&argv[1]).unwrap();
    let a = Geometry::collect();
    let f = Charges::new();
    transfers(&a, &f);
    scan(&a, &f);
    println!("PASS");
}

// The transfer Y is a receipt from X on triangular sides opposite
// the two radial ends. Generate all wing records, including wildcards.
type End = (usize, bool);
struct Tails {
    lists: HashMap<u128, Vec<(u64, usize)>>,
}
impl Tails {
    fn new() -> Self {
        fn add(v: &mut Vec<usize>, seen: &mut [bool; 6], out: &mut Vec<[usize; 6]>) {
            if v.len() == 6 {
                out.push(v.as_slice().try_into().unwrap());
                return;
            }
            for s in 1..=5 {
                if !seen[s] {
                    seen[s] = true;
                    v.push(s);
                    add(v, seen, out);
                    v.pop();
                    seen[s] = false;
                }
            }
        }
        let mut all = vec![];
        add(&mut vec![0], &mut [false; 6], &mut all);
        let mut lists = HashMap::<u128, Vec<(u64, usize)>>::new();
        let mut cases = 0;
        for ord in all {
            let mut adjacent = vec![];
            for i in 0..6 {
                let (a, b) = (ord[i], ord[(i + 1) % 6]);
                if a / 2 != b / 2 {
                    adjacent.push((a, b));
                }
            }
            for mask in 0..(1usize << adjacent.len()) {
                cases += 1;
                let mut blocked = 0u64;
                for (j, &(s, t)) in adjacent.iter().enumerate() {
                    if (mask >> j) & 1 != 0 {
                        blocked |= 1 << (6 * s + t);
                        blocked |= 1 << (6 * t + s);
                    }
                }
                let mut data = vec![];
                for &i in &ord {
                    let cap = 4
                        - (0..6)
                            .filter(|&j| (blocked >> (6 * i + j)) & 1 != 0)
                            .count();
                    for _ in 0..cap {
                        data.push(i as u128 + 1);
                    }
                }
                let n = data.len();
                for p in 0..n {
                    let mut key = 0u128;
                    for k in 0..n {
                        key = (key << 3) | data[(p + k) % n];
                        if k >= 2 {
                            lists.entry(key).or_default().push((blocked, n));
                        }
                    }
                }
            }
        }
        assert_eq!(cases, 4096);
        Self { lists }
    }
    fn fits(&self, ch: &Charts, words: &[u16]) -> bool {
        if words.len() < 3 {
            return true;
        }
        let mut key = 0u128;
        let mut darts = 0u64;
        let mut n = 0;
        for (j, &w) in words.iter().enumerate() {
            for &(x, y) in &ch.dict.words[w as usize] {
                let bit = 1u64 << (6 * x + y);
                if darts & bit != 0 {
                    return false;
                }
                darts |= bit;
                n += 1;
                key = (key << 3) | u128::from(x + 1);
            }
            let k = j + 1;
            let finished = k == words.len();
            if !finished && (k < 4 || words[k..] != words[..words.len() - k]) {
                continue;
            }
            if let Some(sets) = self.lists.get(&key) {
                if sets
                    .iter()
                    .any(|&(forbidden, len)| darts & forbidden == 0 && (finished || n == len))
                {
                    return true;
                }
            }
        }
        false
    }
}
fn transfers(a: &Geometry, f: &Charges) {
    let payments = f
        .receipt
        .iter()
        .map(|(&k, &v)| (k, v))
        .collect::<BTreeMap<_, _>>();
    let mut records = HashMap::<End, BTreeSet<E>>::new();
    let mut high = HashMap::<E, Vec<(End, usize)>>::new();
    let treated = num("levels.txt")
        .map(|r| r[1] as usize)
        .collect::<HashSet<_>>();
    let arm = |[i, p, q]: Key| {
        std::array::from_fn::<_, 2, _>(|j| {
            *a.sides[i][j].iter().find(|s| s.code == [p, q][j]).unwrap()
        })
    };
    let exposure = |u: usize, after: bool| if after { a.next[u] } else { a.prev[u] };
    for &id in payments.keys() {
        for r in arm(id) {
            let u = r.i;
            let t = !r.positive;
            assert_eq!(a.low[if t { u } else { a.prev[u] }][3] != B, true);
            if records.contains_key(&(u, t)) {
                continue;
            }
            records.insert((u, t), BTreeSet::from([BLANK]));
            let near = exposure(u, t);
            if treated.contains(&near) {
                for g in 0..96 {
                    let v = a.ch.view(sw(a.low[near]), a.ch.inverse[g]);
                    high.entry(v).or_default().push(((u, t), g));
                }
            }
        }
    }
    let selected = std::fs::read("selected.mask").unwrap();
    let data = std::fs::read("wide.edges").unwrap();
    let mut wings = 0;
    for (k, w) in data[12..].chunks_exact(12).enumerate() {
        if selected[k] == 0 {
            continue;
        }
        let [l, r, g] = key(w);
        let g = g / 8;
        for (p, q, h) in [(l, r, g), (r, l, a.ch.inverse[g])] {
            for t in [true, false] {
                let i = exposure(p, !t);
                if let Some(v) = records.get_mut(&(i, t)) {
                    let far = exposure(q, t == (h < 48));
                    v.insert(a.ch.view(sw(a.low[far]), h));
                    wings += 1;
                }
            }
        }
    }
    let mut high_count = 0;
    for row in num("high.txt") {
        let cycle = a.ch.cycle(&row);
        for (j, e) in cycle.iter().enumerate() {
            if let Some(v) = high.get(e) {
                for &(k, g) in v {
                    let p = if k.1 == (g < 48) {
                        (j + 1) % cycle.len()
                    } else {
                        (j + cycle.len() - 1) % cycle.len()
                    };
                    records
                        .get_mut(&k)
                        .unwrap()
                        .insert(a.ch.view(sw(cycle[p]), g));
                    high_count += 1;
                }
            }
        }
    }
    let tails = Tails::new();
    let mut total = [0usize; 3];
    for (&id, &v) in &payments {
        let [l, r] = arm(id);
        let mut shape = [0usize; 3];
        for &p in &records[&(l.i, !l.positive)] {
            for &q in &records[&(r.i, !r.positive)] {
                // Read in the middle low frame. Exterior clockwise encounters
                // the right leg before the left leg.
                let mut path = vec![];
                if q != BLANK {
                    path.push(a.ch.view(q, r.g));
                }
                path.extend([r.opposite, l.opposite]);
                if p != BLANK {
                    path.push(a.ch.view(p, l.g));
                }
                let mut words = vec![path[0][0]];
                for e in &path {
                    words.push(e[1]);
                }
                words.push(path.last().unwrap()[2]);
                words.retain(|&t| t != B);
                shape[0] += 1;
                if !tails.fits(&a.ch, &words) {
                    shape[1] += 1;
                    continue;
                }
                let earned =
                    |u: Arm, z: E| f.wing.get(&(u.i, !u.positive, z)).copied().unwrap_or(0);
                let sum = earned(l, p) + earned(r, q);
                assert!(sum >= v, "Y receipt {id:?} {p:?} {q:?}, sum {sum} need {v}");
                shape[2] += usize::from(sum == v);
            }
        }
        println!("Y receipt {id:?} (pairs, excluded, tight) {shape:?}");
        for (x, y) in total.iter_mut().zip(shape) {
            *x += y;
        }
    }
    println!("Wing lookups {wings} selected {high_count} high, total {total:?}");
}
