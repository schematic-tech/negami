// Check the adjacencies funding the W and Y wing credits.
// Native sides use true for after.
#[path = "../../lib/turns/support.rs"]
mod support;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs::{File, read},
    io::{BufRead, BufReader},
};
use support::Dict;
type Label = [usize; 5];
type Rec = [u16; 6];
type Amt = i128;
const BL: u16 = 1296;
const NIL: Rec = [BL; 6];
const I: usize = 73;
const P: usize = 80;
const Q: usize = 87;
fn lines(path: &str) -> impl Iterator<Item = String> + use<> {
    BufReader::new(File::open(path).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn nums(s: &str) -> Vec<usize> {
    s.split(|c: char| !c.is_ascii_digit())
        .filter(|x| !x.is_empty())
        .map(|x| x.parse().unwrap())
        .collect()
}
fn exch([a, b, c, d, e, f]: Rec) -> Rec {
    [d, e, f, a, b, c]
}
struct Charts {
    dict: Dict,
    inv: [usize; 96],
    prod: [[usize; 96]; 96],
}
impl Charts {
    fn new() -> Self {
        let mut dict = Dict::new();
        dict.inv.push(BL);
        dict.rev.push(BL);
        for r in &mut dict.maps {
            r.push(BL)
        }
        let mut names = vec![];
        for a in 0..6 {
            for b in 0..6 {
                for c in 0..6 {
                    if a / 2 != b / 2 && a / 2 != c / 2 && b / 2 != c / 2 {
                        names.push([a, a ^ 1, b, b ^ 1, c, c ^ 1])
                    }
                }
            }
        }
        let prod: [[usize; 96]; 96] = std::array::from_fn(|a| {
            std::array::from_fn(|b| {
                let p = names[b % 48].map(|x| names[a % 48][x]);
                names.iter().position(|q| p == *q).unwrap() + 48 * ((a / 48) ^ (b / 48))
            })
        });
        let inv = std::array::from_fn(|g| prod[g].iter().position(|&v| v == 0).unwrap());
        Self { dict, inv, prod }
    }
    fn act(&self, g: usize, w: Rec) -> Rec {
        let [a, b, c, d, e, f] = w;
        let r = if g >= 48 {
            [c, b, a, f, e, d].map(|x| self.dict.rev[x as usize])
        } else {
            w
        };
        r.map(|x| self.dict.maps[g % 48][x as usize])
    }
    fn ring(&self, s: &str) -> Vec<Rec> {
        let a = s
            .split_ascii_whitespace()
            .skip(5)
            .map(|v| v.parse::<u16>().unwrap())
            .collect::<Vec<_>>();
        let n = a.len() / 2;
        assert_eq!(n * 2, a.len());
        assert!(n >= 4);
        let word = |k: usize| a[2 * (k % n)];
        let y = |k: usize| a[2 * (k % n) + 1];
        (0..n)
            .map(|k| {
                let j = k + n - 1;
                [
                    if y(j) == BL { BL } else { word(j) },
                    word(k),
                    if y(k) == BL { BL } else { word(k + 1) },
                    y(k),
                    self.dict.inv[word(k) as usize],
                    self.dict.inv[y(j) as usize],
                ]
            })
            .collect()
    }
}

#[derive(Debug, Clone, Copy, Eq, PartialEq, Ord, PartialOrd, Hash)]
struct Port {
    slot: usize,
    after: bool,
}
impl Port {
    fn opposite(self) -> Self {
        Self {
            after: !self.after,
            ..self
        }
    }
    fn code(self) -> usize {
        self.slot * 2 + (!self.after) as usize
    }
}
#[derive(Clone, Copy, Debug)]
struct Place {
    ends: [Port; 2],
    chart: usize,
}
struct Low {
    row: Vec<usize>,
    rec: Vec<Rec>,
    near: Vec<[usize; 2]>,
    chosen: Vec<bool>,
    edges: Vec<u8>,
    live: Vec<u8>,
}
impl Low {
    fn new(c: &Charts) -> Self {
        let mut row = vec![];
        let mut rec = vec![];
        let mut near = vec![];
        for (k, s) in lines("wide.rows").enumerate() {
            let r = c.ring(&s);
            let b = row.len();
            let n = r.len();
            for (i, e) in r.into_iter().enumerate() {
                row.push(k);
                rec.push(e);
                near.push([b + (i + n - 1) % n, b + (i + 1) % n])
            }
        }
        assert_eq!(row.len(), 654907);
        let mut chosen = vec![false; 104290];
        for s in lines("selected.txt") {
            let k: usize = s.trim().parse().unwrap();
            assert!(!std::mem::replace(&mut chosen[k], true))
        }
        assert_eq!(chosen.iter().filter(|&&x| x).count(), 14004);
        let edges = read("wide.edges").unwrap();
        let live = read("selected.mask").unwrap();
        assert_eq!(edges.len(), (live.len() + 1) * 12);
        assert_eq!(live.len(), 28997079);
        let l = Self {
            row,
            rec,
            near,
            chosen,
            edges,
            live,
        };
        assert_eq!(l.raw(0), [104290, 654907, 28997079]);
        assert_eq!(l.raw(1), [0; 3]);
        l
    }
    fn raw(&self, index: usize) -> [usize; 3] {
        std::array::from_fn(|i| {
            let k = index * 12 + i * 4;
            u32::from_le_bytes(self.edges[k..k + 4].try_into().unwrap()) as usize
        })
    }
    fn link(&self, k: usize) -> [usize; 3] {
        let [s, t, z] = self.raw(k + 1);
        [s, t, z / 8]
    }
    fn selected(&self, x: usize) -> bool {
        self.chosen[self.row[x]]
    }
    fn marked(&self, i: usize) -> bool {
        self.rec[i][2] == BL
    }
    fn corner(&self, s: usize, after: bool) -> usize {
        if after { s } else { self.near[s][0] }
    }
    fn other(&self, s: usize, after: bool) -> Port {
        Port {
            slot: self.near[s][after as usize],
            after: !after,
        }
    }
    fn pair(&self, k: usize, after: bool, tag: usize) -> (Label, Place) {
        let [a, b, g] = self.link(k);
        let second = after == (g >= 48);
        let m = self.corner(a, after);
        let n = self.corner(b, second);
        assert_eq!(self.marked(m), self.marked(n));
        (
            [P, k, m, n, tag],
            Place {
                ends: [self.other(a, after), self.other(b, second)],
                chart: g,
            },
        )
    }
    fn wing(&self, k: Label, charts: &Charts) -> Place {
        let [ty, i, p, q, h] = k;
        let r = match ty {
            P => {
                assert_eq!(self.live[i], 1);
                let (z, plan) = self.pair(i, self.link(i)[0] == p, h);
                assert_eq!(z, k);
                assert!(!self.marked(p));
                assert!(h == 0 || h == 3);
                plan
            }
            Q => {
                assert_eq!(h, 1);
                assert!(self.marked(i));
                let leg = |s: usize, j: usize, direction: bool| {
                    let [a, b, g] = self.link(s / 2);
                    assert_eq!(self.live[s / 2], 1);
                    let (u, v, w) = if s % 2 == 0 {
                        (a, b, g)
                    } else {
                        assert!(a != b || g != charts.inv[g]);
                        (b, a, charts.inv[g])
                    };
                    assert_eq!(u, j);
                    (self.other(v, direction == (w >= 48)), w)
                };
                let (x, g) = leg(p, i, true);
                let (y, f) = leg(q, self.near[i][1], false);
                Place {
                    ends: [x, y],
                    chart: charts.prod[charts.inv[g]][f],
                }
            }
            _ => unreachable!(),
        };
        for x in r.ends {
            assert!(self.selected(x.slot));
            assert!(!self.marked(self.corner(x.slot, !x.after)))
        }
        r
    }
}
#[derive(Default)]
struct Prices {
    w: BTreeMap<Label, Amt>,
    z: BTreeMap<(usize, Label), Amt>,
    y: BTreeMap<Label, Amt>,
    x: BTreeMap<(Port, Rec), Amt>,
}
impl Prices {
    fn new() -> Self {
        let mut out = Self::default();
        let mut cost = BTreeMap::new();
        let mut file = lines("wings.txt");
        assert_eq!(file.next().unwrap(), "28800000");
        for row in file {
            let mut it = row.split_ascii_whitespace();
            let ty = it.next().unwrap();
            if !matches!(ty, "W" | "Y" | "Z" | "X") {
                continue;
            }
            let id: usize = it.next().unwrap().parse().unwrap();
            let q: Amt = it.next().unwrap().parse().unwrap();
            assert!(it.next().is_none() && q >= 0);
            assert!(cost.insert((ty.as_bytes()[0], id), q).is_none());
        }
        let mut keys = BTreeSet::new();
        for file in ["tt.txt", "exterior.txt"] {
            for row in lines(file) {
                let nums = nums(&row);
                let k = row.as_bytes()[0];
                assert!(keys.insert((k, nums[0])));
                let v = cost.remove(&(k, nums[0])).unwrap_or(0);
                if v == 0 {
                    continue;
                }
                let old = match k {
                    b'W' => {
                        assert!(row.contains(" P "));
                        let [_id, e, i, j, h] = nums.try_into().unwrap();
                        out.w.insert([P, e, i, j, h], v)
                    }
                    b'Z' => {
                        let tag = if row.contains(" I ") {
                            let [_id, _side, r, i, h] = nums[..].try_into().unwrap();
                            [I, r, i, h, 0]
                        } else {
                            assert!(row.contains(" P "));
                            let [_id, _side, e, i, j, h] = nums[..].try_into().unwrap();
                            [P, e, i, j, h]
                        };
                        out.z.insert((nums[1], tag), v)
                    }
                    b'Y' => {
                        let tag: Label = nums[1..6].try_into().unwrap();
                        assert!(tag[0] == Q || tag[0] == P && tag[4] == 3);
                        out.y.insert(tag, v)
                    }
                    b'X' => {
                        let sign: i32 = row.split(',').nth(1).unwrap().trim().parse().unwrap();
                        assert!(sign == 1 || sign == -1);
                        let site = Port {
                            slot: nums[1],
                            after: sign == 1,
                        };
                        let e: [usize; 6] = nums[3..].try_into().unwrap();
                        out.x
                            .insert((site, e.map(|a| u16::try_from(a).unwrap())), v)
                    }
                    _ => unreachable!(),
                };
                assert!(old.is_none());
            }
        }
        assert!(cost.values().all(|&v| v == 0));
        println!(
            "W {} Z {} Y {} X {}",
            out.w.len(),
            out.z.len(),
            out.y.len(),
            out.x.len()
        );
        out
    }
    fn zfee(&self, p: Port, k: Label) -> Amt {
        self.z.get(&(p.code(), k)).copied().unwrap_or(0)
    }
    fn xfee(&self, p: Port, x: Rec) -> Amt {
        self.x.get(&(p, x)).copied().unwrap_or(0)
    }
}

type Zset = BTreeMap<(Port, usize), BTreeSet<(Label, Rec)>>;
type Xset = BTreeMap<Port, BTreeSet<Rec>>;
fn options(c: &Charts, l: &Low, q: &Prices) -> (Zset, Xset) {
    let mut z = Zset::new();
    let mut x = Xset::new();
    let mut wanted = vec![false; l.row.len()];
    for &k in q.w.keys() {
        for v in l.wing(k, c).ends {
            let p = v.opposite();
            wanted[p.slot] = true;
            z.entry((p, k[4] / 3)).or_default();
        }
    }
    for &k in q.y.keys() {
        for v in l.wing(k, c).ends {
            let p = v.opposite();
            wanted[p.slot] = true;
            x.entry(p).or_default().insert(NIL);
        }
    }
    // Include singletons with either kind of other neighbour. A mixed S,O
    // triangle uses the equal-bit option and the unspecified observation.
    for (&(p, mode), set) in &mut z {
        let i = l.corner(p.slot, p.after);
        for h in 0..4 {
            if (h >> usize::from(!p.after)) & 1 == mode {
                set.insert(([I, l.row[i], i, h, 0], NIL));
            }
        }
        assert!(set.contains(&([I, l.row[i], i, 3 * mode, 0], NIL)));
    }
    let mut live = 0;
    for id in 1..l.live.len() {
        if l.live[id] == 0 {
            continue;
        }
        assert_eq!(l.live[id], 1);
        live += 1;
        let [u, v, g] = l.link(id);
        assert!(l.selected(u) && l.selected(v));
        assert_eq!(exch(l.rec[u]), c.act(g, l.rec[v]));
        for flag in [false, true] {
            let (tag, pl) = l.pair(id, flag, 0);
            if l.marked(tag[2]) {
                continue;
            }
            for d in 0..2 {
                let key = pl.ends[d];
                if !wanted[key.slot] {
                    continue;
                }
                let far = pl.ends[1 - d];
                let h = if d == 0 { g } else { c.inv[g] };
                let obs = exch(c.act(h, l.rec[far.slot]));
                if let Some(set) = x.get_mut(&key) {
                    set.insert(obs);
                }
                for mode in 0..2 {
                    if let Some(set) = z.get_mut(&(key, mode)) {
                        let mut label = tag;
                        label[4] = 3 * mode;
                        set.insert((label, obs));
                    }
                }
            }
        }
    }
    assert_eq!(live, 1159587);
    println!(
        "selected contacts {live}, W queries {}, Y queries {}",
        z.len(),
        x.len()
    );
    let mut visits = 0usize;
    let ids = lines("levels.txt")
        .map(|s| nums(&s)[1])
        .collect::<BTreeSet<_>>();
    let rr = read("reach.bin").unwrap();
    assert_eq!(rr.len() % 12, 0);
    let reach = rr
        .chunks_exact(12)
        .map(|t| std::array::from_fn(|i| u16::from_le_bytes([t[2 * i], t[2 * i + 1]])))
        .collect::<Vec<Rec>>();
    assert_eq!(reach[0], NIL);
    let named = reach.iter().copied().collect::<BTreeSet<_>>();
    let mut wanted_high: HashMap<Rec, Vec<(Port, usize)>> = HashMap::new();
    let mut enabled = 0;
    for &p in x.keys() {
        let hi = l.near[p.slot][p.after as usize];
        if !ids.contains(&hi) {
            continue;
        }
        enabled += 1;
        for g in 0..96 {
            wanted_high
                .entry(c.act(c.inv[g], exch(l.rec[hi])))
                .or_default()
                .push((p, g));
        }
    }
    for row in lines("high.txt") {
        let r = c.ring(&row);
        for (s, &v) in r.iter().enumerate() {
            let Some(opt) = wanted_high.get(&v) else {
                continue;
            };
            for &(p, g) in opt {
                let j = if p.after == (g < 48) {
                    (s + 1) % r.len()
                } else {
                    (s + r.len() - 1) % r.len()
                };
                let e = exch(c.act(g, r[j]));
                assert!(named.contains(&e));
                x.get_mut(&p).unwrap().insert(e);
                visits += 1
            }
        }
    }
    println!("Y queries with named H slot {enabled}, raw high matches {visits}");
    (z, x)
}

// A necessary consecutive-word test at a common exterior owner.
// Use the complete six-block order, storing turn lengths and dart masks
// on the fly. Index each interval by its first 24 tail labels.
struct Windows(HashMap<u128, Vec<(u64, bool)>>);
impl Windows {
    fn new() -> Self {
        fn orders(a: &mut [u8; 6], k: usize, w: &mut Windows, n: &mut usize) {
            if k < 6 {
                for i in k..6 {
                    a.swap(k, i);
                    orders(a, k + 1, w, n);
                    a.swap(k, i)
                }
                return;
            }
            for mask in 0..64 {
                let mut legal = true;
                let mut used = 0u64;
                for i in 0..6 {
                    if mask >> i & 1 == 1 {
                        let (x, y) = (a[i], a[(i + 1) % 6]);
                        if x / 2 == y / 2 {
                            legal = false;
                            break;
                        }
                        used |= (1u64 << (6 * x + y)) | (1u64 << (6 * y + x));
                    }
                }
                if !legal {
                    continue;
                }
                *n += 1;
                let mut line = vec![];
                for &x in a.iter() {
                    for y in 0..6 {
                        if x / 2 != y / 2 && used >> (6 * x + y) & 1 == 0 {
                            line.push(x)
                        }
                    }
                }
                for k in 0..line.len() {
                    let mut key = 1u128;
                    for t in 0..line.len() {
                        key = 8 * key + line[(k + t) % line.len()] as u128;
                        w.0.entry(key)
                            .or_default()
                            .push((used, t + 1 == line.len()));
                    }
                }
            }
        }
        let mut w = Self(HashMap::new());
        let mut n = 0;
        orders(&mut [0, 1, 2, 3, 4, 5], 1, &mut w, &mut n);
        assert_eq!(n, 4096);
        w
    }
    fn passes(&self, c: &Charts, words: &[u16]) -> bool {
        // If the list wraps to a slot already used, try every such period.
        for period in (4..words.len()).chain([words.len()]) {
            if words[period..] != words[..words.len() - period] {
                continue;
            }
            let mut m = 0u64;
            let mut tape = 1u128;
            let mut good = true;
            for &t in &words[..period] {
                for &(x, y) in &c.dict.words[t as usize] {
                    let d = 1u64 << (6 * x + y);
                    if m & d != 0 {
                        good = false;
                    }
                    m |= d;
                    tape = 8 * tape + u128::from(x)
                }
            }
            if good
                && self.0.get(&tape).is_some_and(|v| {
                    v.iter()
                        .any(|&(blocked, full)| m & blocked == 0 && (period == words.len() || full))
                })
            {
                return true;
            }
        }
        false
    }
}
fn distinct(c: &Charts, records: [Rec; 4]) -> bool {
    let mut table = [BL; 36];
    for e in records {
        for &v in &e[..3] {
            if v == BL {
                continue;
            }
            for &(a, b) in &c.dict.words[v as usize] {
                let i = (6 * a + b) as usize;
                if table[i] != BL && table[i] != v {
                    return false;
                }
                table[i] = v
            }
        }
    }
    true
}
fn chain(low: &Low, c: &Charts, p: Place, a: Rec, b: Rec) -> Vec<u16> {
    let [x, y] = p.ends;
    let mut v = vec![
        a,
        exch(low.rec[x.slot]),
        exch(c.act(p.chart, low.rec[y.slot])),
        c.act(p.chart, b),
    ];
    if x.after {
        v.reverse()
    }
    v.retain(|&r| r != NIL);
    let mut tail = vec![v[0][0]];
    for r in &v {
        tail.push(r[1])
    }
    tail.push(v.last().unwrap()[2]);
    tail.retain(|&r| r != BL);
    tail
}
fn main() {
    std::env::set_current_dir(std::env::args().nth(1).unwrap()).unwrap();
    let c = Charts::new();
    let low = Low::new(&c);
    let pr = Prices::new();
    let (z, x) = options(&c, &low, &pr);
    let mut trials = 0usize;
    let mut reject = 0usize;
    let mut min = Amt::MAX;
    let mut bad = 0;
    for (&k, &pay) in &pr.w {
        let p = low.wing(k, &c);
        let [u, v] = p.ends.map(Port::opposite);
        let mask = k[4] / 3;
        for &(ka, a) in &z[&(u, mask)] {
            for &(kb, b) in &z[&(v, mask)] {
                trials += 1;
                if !distinct(
                    &c,
                    [
                        exch(low.rec[u.slot]),
                        exch(c.act(p.chart, low.rec[v.slot])),
                        a,
                        c.act(p.chart, b),
                    ],
                ) {
                    reject += 1;
                    continue;
                }
                let diff = pr.zfee(u, ka) + pr.zfee(v, kb) - pay;
                min = min.min(diff);
                if diff < 0 {
                    bad += 1;
                    if bad < 4 {
                        println!("W anomaly {k:?} {u:?} {v:?} {ka:?} {kb:?} diff={diff}")
                    }
                }
            }
        }
    }
    println!("W trials {trials} excluded {reject} min {min} bad {bad}");
    let windows = Windows::new();
    let mut trials = 0usize;
    let mut reject = 0usize;
    let mut min = Amt::MAX;
    let mut other = 0;
    for (&k, &pay) in &pr.y {
        let p = low.wing(k, &c);
        let [u, v] = p.ends.map(Port::opposite);
        for &a in &x[&u] {
            for &b in &x[&v] {
                trials += 1;
                let words = chain(&low, &c, p, a, b);
                if !windows.passes(&c, &words) {
                    reject += 1;
                    continue;
                }
                let diff = pr.xfee(u, a) + pr.xfee(v, b) - pay;
                min = min.min(diff);
                if diff < 0 {
                    other += 1;
                    if other < 7 {
                        println!(
                            "Y anomaly {k:?} {u:?} {v:?} {a:?} {b:?} diff={diff} X{}{} Y{pay}",
                            pr.xfee(u, a),
                            pr.xfee(v, b)
                        )
                    }
                }
            }
        }
    }
    println!("Y trials {trials} excluded {reject} min {min} bad {other}");
    assert_eq!((bad, other), (0, 0));
    println!("PASS");
}
