// Standalone comparison of the signed opening prices. No solver or verifier code.
// Inside sums all amounts are signed i128 in 2*Lambda units, except X and p_D
// (whole ppb) and the explicitly typed input arrays.
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    fs,
    path::Path,
};

mod alternating;
mod joint;
mod prices;
mod runs;
mod walls;
use prices::*;

const N: usize = 654_907;
const KLEN: usize = 28_997_079; // including dummy 0
const PPB: i128 = 359_251_200_000;
const U: i128 = 2_395_008;
const D1: i128 = 28_800_000;
const K: i128 = 2_060_000 * PPB;
const T: i128 = 103 * PPB;
const Q: i128 = 547 * PPB;
const E: i128 = 32_700_000 * PPB;
const EACH: i128 = 174_166 * PPB;
const VOID: i128 = -(1 << 120);
const BLANK: u16 = 1296;
type Record = [u16; 6];
const ANY: Record = [BLANK; 6];
type Triple = [usize; 3];
type Face = [usize; 5];
const I: usize = b'I' as usize;
const P: usize = b'P' as usize;
const W: usize = b'W' as usize;

fn text(path: &str) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"))
}
fn binary(path: &str) -> Vec<u8> {
    fs::read(path).unwrap_or_else(|e| panic!("{path}: {e}"))
}
fn fields(line: &str) -> impl Iterator<Item = &str> {
    line.split(|c: char| c.is_ascii_whitespace() || "(),[]".contains(c)).filter(|s| !s.is_empty())
}
fn number(s: &str) -> i128 {
    s.parse().unwrap()
}
fn index(s: &str) -> usize {
    s.parse().unwrap()
}
fn ints<const N: usize>(s: &str) -> [i128; N] {
    let mut t = fields(s);
    let v = std::array::from_fn(|_| number(t.next().unwrap()));
    assert!(t.next().is_none());
    v
}
fn word(b: &[u8], i: usize) -> usize {
    u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap()) as usize
}
fn array<const N: usize, T>(file: &str, len: usize, decode: fn([u8; N]) -> T) -> Vec<T> {
    let raw = binary(file);
    assert_eq!(raw.len(), len * N, "{file}");
    raw.chunks_exact(N).map(|b| decode(b.try_into().unwrap())).collect()
}
fn exchange([a, b, c, d, e, f]: Record) -> Record {
    [d, e, f, a, b, c]
}

// Generate charts in dictionary order from the opposite pairs, including
// the reflection in the second block. A word is an ordered list of edges.
struct Charts {
    action: Vec<Vec<u16>>,
    inverse: [usize; 96],
    opposite: Vec<u16>,
}
impl Charts {
    fn declaration(&self, v: &[i128]) -> Vec<Record> {
        let d = (v.len() - 5) / 2;
        assert!((4..=24).contains(&d));
        assert_eq!(v.len(), 5 + 2 * d);
        let t = |s: usize| u16::try_from(v[5 + 2 * (s % d)]).unwrap();
        let y = |s: usize| u16::try_from(v[6 + 2 * (s % d)]).unwrap();
        (0..d)
            .map(|j| {
                let m = j + d - 1;
                let left = if y(m) == BLANK { BLANK } else { t(m) };
                let right = if y(j) == BLANK { BLANK } else { t(j + 1) };
                assert!(t(j) < BLANK);
                [left, t(j), right, y(j), self.opposite[t(j) as usize], self.opposite[y(m) as usize]]
            })
            .collect()
    }
    fn new(tables: &Path) -> Self {
        let mut perms = Vec::new();
        for a in 0..6 {
            for b in 0..6 {
                for c in 0..6 {
                    if a / 2 != b / 2 && a / 2 != c / 2 && b / 2 != c / 2 {
                        perms.push([a, a ^ 1, b, b ^ 1, c, c ^ 1]);
                    }
                }
            }
        }
        assert_eq!(perms.len(), 48);
        let inverse = std::array::from_fn(|g| {
            let h = perms.iter().position(|p| (0..6).all(|i| p[perms[g % 48][i]] == i)).unwrap();
            h + (g / 48) * 48
        });
        let mut words = Vec::new();
        for line in fs::read_to_string(tables.join("dictionary.tsv")).unwrap().lines() {
            let (head, tail) = line.split_once("pairs: [").unwrap();
            assert_eq!(index(fields(head).next().unwrap()), words.len());
            let nums: Vec<_> = fields(tail.split_once(']').unwrap().0).map(index).collect();
            assert_eq!(nums.len() % 2, 0);
            words.push(nums.chunks_exact(2).map(|p| (p[0], p[1])).collect::<Vec<_>>());
        }
        assert_eq!(words.len(), BLANK as usize);
        words.push(Vec::new());
        let ids: HashMap<_, _> = words.iter().enumerate().map(|(i, w)| (w.clone(), i as u16)).collect();
        assert_eq!(ids.len(), words.len());
        let opposite =
            words.iter().map(|w| ids[&w.iter().rev().map(|&(a, b)| (b, a)).collect::<Vec<_>>()]).collect();
        let action = (0..96)
            .map(|g| {
                let p = perms[g % 48];
                words
                    .iter()
                    .map(|w| {
                        let mut key: Vec<_> = w.iter().map(|&(a, b)| (p[a], p[b])).collect();
                        if g >= 48 {
                            key.reverse();
                        }
                        ids[&key]
                    })
                    .collect()
            })
            .collect();
        Self { action, inverse, opposite }
    }
    fn chart(&self, g: usize, mut r: Record) -> Record {
        if g >= 48 {
            r[0..3].reverse();
            r[3..6].reverse();
        }
        r.map(|x| self.action[g][x as usize])
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct End {
    slot: usize,
    after: bool,
}
impl End {
    fn side(self) -> usize {
        2 * self.slot + self.after as usize
    }
    fn sign(self) -> i128 {
        if self.after { 1 } else { -1 }
    }
    fn turn(self, low: &[Slot]) -> usize {
        if self.after { self.slot } else { low[self.slot].prev }
    }
}
struct Slot {
    row: usize,
    prev: usize,
    next: usize,
    record: Record,
    selected: bool,
    stat: bool,
    enabled: bool,
    observed: bool,
    x: i128,
    y: i128,
    exterior: i128, // signed exterior value before applying orientation
    q: [i128; 2],
    high: [Option<i128>; 2],
    exception: usize,
}
impl Slot {
    fn marked(&self) -> bool {
        self.record[2] == BLANK
    }
}
fn low_slots(g: &Charts) -> Vec<Slot> {
    let rows = |file: &str, n| {
        let v: HashSet<_> = text(file).lines().map(index).collect();
        assert_eq!(v.len(), n);
        assert!(v.iter().all(|&i| i < 104_290));
        v
    };
    let selected = rows("selected.txt", 14004);
    let stat = rows("statall", 877);
    assert!(stat.is_subset(&selected));
    let mut low = Vec::with_capacity(N);
    let mut balances = Vec::new();
    for (row, line) in text("below").lines().enumerate() {
        let v: Vec<_> = fields(line).map(number).collect();
        let records = g.declaration(&v);
        let d = records.len();
        let n = low.len();
        let mut curvature = 12 - 2 * d as i128;
        for (j, record) in records.into_iter().enumerate() {
            let m = j + d - 1;
            curvature -= i128::from(record[2] == BLANK);
            let sel = selected.contains(&row);
            low.push(Slot {
                row,
                prev: n + m % d,
                next: n + (j + 1) % d,
                record,
                selected: sel,
                stat: stat.contains(&row),
                enabled: sel,
                observed: false,
                x: 0,
                y: 0,
                exterior: 0,
                q: if sel { [0; 2] } else { [33_000_000 * PPB; 2] },
                high: [None; 2],
                exception: 0,
            });
        }
        balances.push(v[0] * (PPB / U) + 209_000 * curvature * PPB);
    }
    assert_eq!(balances.len(), 104_290);
    assert_eq!(low.len(), N);
    let x = text("slots.txt");
    assert_eq!(x.lines().count(), N);
    for (l, line) in low.iter_mut().zip(x.lines()) {
        l.x = ints::<2>(line)[0];
    }
    let ys = array("prices.Y", N, i128::from_le_bytes);
    for (l, y) in low.iter_mut().zip(ys) {
        l.y = 2 * y;
        balances[l.row] += PPB * l.x + l.y;
    }
    let low_min = *balances.iter().min().unwrap();
    let tight = balances.iter().filter(|&&x| x == 0).count();
    assert_eq!((low_min, tight), (0, 14004));
    println!(
        "Owner balances {} tight {tight} range {low_min}..{}",
        balances.len(),
        balances.iter().max().unwrap()
    );
    attach_levels(&mut low);
    low
}

// k is one-based. The contact sign is positive AFTER its first slot.
// At an outer end an internal after side exposes the next slot before it.
fn exposed(low: &[Slot], internal: usize, after: bool) -> End {
    End { slot: if after { low[internal].next } else { low[internal].prev }, after: !after }
}
#[derive(Default, Clone, Copy)]
struct Edge {
    u: u32,
    v: u32,
    chart: u8,
    fixed: bool,
    eligible: bool,
    old: i32,
    tag: u32,
}
impl Edge {
    fn key(self) -> Triple {
        [self.u as usize, self.v as usize, self.chart as usize]
    }
    fn direct(self) -> bool {
        self.chart < 48
    }
    fn ends(self, low: &[Slot], after: bool) -> [End; 2] {
        [exposed(low, self.u as usize, after), exposed(low, self.v as usize, after ^ self.direct())]
    }
}
fn contacts(low: &[Slot], g: &Charts) -> (Vec<Edge>, Vec<i128>) {
    let raw = binary("wide.edges");
    let side = binary("wide.sides");
    let chosen = binary("selected.mask");
    assert_eq!([word(&raw, 0), word(&raw, 1), word(&raw, 2)], [104_290, N, KLEN]);
    assert_eq!(raw.len(), 12 * (KLEN + 1));
    assert_eq!(side.len(), 16 * KLEN);
    assert_eq!(chosen.len(), KLEN);
    let mut price = array("prices.P", KLEN, i128::from_le_bytes);
    // Verify dense views against the original sparse prices, including all omitted zeros.
    let sparse = text("closed.txt");
    let mut lines = sparse.lines();
    assert_eq!(number(lines.next().unwrap()) * 2, PPB);
    let mut seen = vec![false; KLEN];
    let mut y_seen = vec![false; N];
    for line in lines {
        let mut t = fields(line);
        let kind = t.next().unwrap();
        let k = index(t.next().unwrap());
        let value = number(t.next().unwrap());
        assert!(t.next().is_none());
        assert_ne!(value, 0);
        match kind {
            "y" => {
                assert!(!std::mem::replace(&mut y_seen[k], true));
                assert_eq!(low[k].y, 2 * value);
            }
            "p" => {
                assert!(!std::mem::replace(&mut seen[k], true));
                assert_eq!(price[k], value);
            }
            _ => unreachable!(),
        }
    }
    assert!(y_seen.into_iter().all(|ok| ok));
    let mut edge = vec![Edge::default(); KLEN];
    let mut eligible = 0;
    let mut previous = None;
    for k in 1..KLEN {
        let r = &raw[12 * (k + 1)..];
        let [u, v, c] = [word(r, 0), word(r, 1), word(r, 2)];
        let h = c / 8;
        let key = [u, v, h];
        let rev = [v, u, g.inverse[h]];
        assert!(key <= rev && previous.is_none_or(|p| p < key));
        previous = Some(key);
        assert_eq!(g.chart(h, low[v].record), exchange(low[u].record));
        let fixed = key == rev;
        assert_eq!(c & 4 != 0, fixed && h < 48);
        assert_eq!(c & 1 != 0, low[low[u].prev].marked());
        assert_eq!(c & 2 != 0, low[u].marked());
        let ok = i64::from_le_bytes(side[16 * k..16 * k + 8].try_into().unwrap()) != i64::MAX;
        assert_eq!(chosen[k], u8::from(ok && low[u].selected && low[v].selected));
        assert_eq!(seen[k], price[k] != 0);
        if !ok || fixed && h < 48 {
            assert_eq!(price[k], 0);
        }
        edge[k] =
            Edge { u: u as u32, v: v as u32, chart: h as u8, fixed, eligible: ok, ..Default::default() };
        price[k] *= 2;
        eligible += usize::from(ok);
    }
    assert_eq!((price[0], eligible), (0, 19_354_374));
    let mut keys = HashSet::new();
    for line in text("pairs.txt").lines() {
        let [u, v, h, x, t] = ints::<5>(line);
        let key = [u, v, h].map(|a| usize::try_from(a).unwrap());
        assert!(keys.insert(key));
        let k = 1 + edge[1..].binary_search_by_key(&key, |e| e.key()).unwrap();
        let e = &mut edge[k];
        e.old = x.try_into().unwrap();
        e.tag = t.try_into().unwrap();
        if e.fixed && e.direct() {
            assert_eq!(e.old, 0);
        }
    }
    println!(
        "Contacts {} eligible {eligible} default keys {} signed corrections {}",
        KLEN - 1,
        keys.len(),
        seen.into_iter().filter(|x| *x).count()
    );
    (edge, price)
}

struct Data {
    low: Vec<Slot>,
    charts: Charts,
    edges: Vec<Edge>,
    p: Vec<i128>,
    book: Book,
}
impl Data {
    fn direct(&self, s: End, exterior: bool) -> i128 {
        let slot = &self.low[s.slot];
        let full = K + match (exterior, slot.stat) {
            (true, true) => self.book.duty(b'e', s.slot),
            (true, false) => 1_657_500 * PPB,
            (false, true) => self.book.duty(b'b', s.slot) + self.book.duty(b'b', 710_000_000 + s.slot),
            (false, false) => 0,
        };
        assert_eq!(full % 2, 0);
        let trim = if exterior || self.low[s.turn(&self.low)].marked() {
            0
        } else {
            self.book.duty(b'b', 740_000_000 + s.slot)
        };
        full / 2 - trim
    }
    fn signed_e(&self, s: End) -> i128 {
        s.sign() * self.low[s.slot].exterior
    }
    fn q(&self, s: End) -> i128 {
        self.low[s.slot].q[s.after as usize]
    }
}

struct Radial<'a>(&'a [u8]);
impl Radial<'_> {
    fn row(&self) -> Option<([usize; 4], i128)> {
        if self.0.is_empty() {
            return None;
        }
        let key = std::array::from_fn(|i| word(self.0, i));
        let c = i128::from_le_bytes(self.0[16..32].try_into().unwrap());
        Some((key, c))
    }
    fn pop(&mut self, key: [usize; 4]) -> i128 {
        let (found, v) = self.row().unwrap();
        assert_eq!(found, key, "Unexpected radial key");
        self.0 = &self.0[32..];
        assert!(v == VOID || v.abs() < (1 << 100));
        v
    }
    fn at(&self, prefix: &[usize]) -> bool {
        self.row().is_some_and(|(k, _)| k.starts_with(prefix))
    }
}

#[derive(Default, Debug, Clone, Copy)]
struct Bill {
    // The signed radial bound and allowances are paired in each comparison.
    // "low" includes both X and Z. "allow" is gross of the default X.
    low: i128,
    radial: i128,
    wing: i128,
    angle: i128,
    direct: i128,
    allow: i128,
}
impl Bill {
    fn surplus(self) -> i128 {
        self.direct + self.allow - (self.low + self.radial + self.wing + self.angle)
    }
}
#[derive(Default)]
struct Stats {
    count: usize,
    least: Option<(i128, Face)>,
    witness: Bill,
    totals: [i128; 6],
}
impl Stats {
    fn test(&mut self, key: Face, b: Bill) {
        let m = b.surplus();
        assert!(m > 0, "nonpositive margin {m} at {key:?}: {b:?}");
        if self.least.is_none_or(|(v, k)| (m, key) < (v, k)) {
            self.least = Some((m, key));
            self.witness = b;
        }
        self.count += 1;
        for (n, x) in self.totals.iter_mut().zip([b.low, b.radial, b.wing, b.angle, b.direct, b.allow]) {
            *n += x;
        }
    }
}

type Report = BTreeMap<String, Stats>;
fn main() {
    let work = std::env::args_os().nth(1).unwrap();
    let work = Path::new(&work);
    assert!(work.is_absolute());
    std::env::set_current_dir(work.join("d")).unwrap();
    assert_eq!(PPB % U, 0);
    assert_eq!(PPB % (2 * D1), 0);
    let tables = work.join("base/language-tables");
    let charts = Charts::new(&tables);
    let low = low_slots(&charts);
    let (edges, p) = contacts(&low, &charts);
    let book = Book::read();
    let data = Data { low, charts, edges, p, book };
    let pw = binary("radial.pwb");
    let iq = binary("radial.iq");
    let mut pw = Radial(&pw);
    let mut iq = Radial(&iq);
    let mut report = Report::new();
    let raw = binary("radial.hh");
    let mut hh = Radial(&raw);
    runs::singletons(&data, &mut hh, &mut iq, &mut report);
    walls::selected(&data, &mut pw, &mut report, &tables);
    runs::pairs(&data, &mut pw, &mut iq, &mut report);
    assert!(pw.0.is_empty() && iq.0.is_empty());
    runs::long(&data, &mut report);
    joint::verify(&data);
    alternating::verify(&data, &tables);
    // The independent calculations finish before reading the principal transcript.
    compare(report, work);
}

fn compare(stats: Report, work: &Path) {
    let primary = fs::read_to_string(work.join("open/check.log")).unwrap();
    let mut matched = HashSet::new();
    let mut count = 0;
    let mut family = BTreeMap::new();
    for line in primary.lines() {
        let Some((label, body)) = line.split_once(" n") else { continue };
        let Some((n, rest)) = body.split_once(" eq0 bad0 large0 min") else { continue };
        let (amount, site) = rest.split_once(' ').unwrap();
        let recorded: Face = fields(site).map(index).collect::<Vec<_>>().try_into().unwrap();
        let s = &stats[label];
        let (m, key) = s.least.unwrap();
        println!("{label} {} min {m} at {key:?}", s.count);
        assert!(matched.insert(label));
        assert_eq!(s.count, index(n), "{label}");
        assert_eq!(m, number(amount), "{label}");
        assert_eq!(key, recorded, "{label}");
        count += s.count;
        let group = if label.starts_with("Long") {
            "long"
        } else if key[0] == W {
            "W"
        } else if key[0] == I {
            if label.as_bytes()[1] == b'3' { "I3" } else { "I4" }
        } else if label.starts_with("P4") || label.starts_with("Mq") || label == "OO-Q" {
            "P4"
        } else {
            "P3"
        };
        let entry = family.entry(group).or_insert((0usize, i128::MAX, key, Bill::default(), [0i128; 6]));
        entry.0 += s.count;
        if m < entry.1 {
            entry.1 = m;
            entry.2 = key;
            entry.3 = s.witness;
        }
        for (a, x) in entry.4.iter_mut().zip(s.totals) {
            *a += x;
        }
    }
    assert_eq!(matched.len(), stats.len());
    assert_eq!(family.len(), 6);
    for (group, (n, min, site, bill, totals)) in family {
        println!("{group} {n} min {min} at {site:?} {bill:?}");
        println!("  signed totals [low, radial, wing, angle, direct, allow] {totals:?}");
    }
    println!("PASS {} classes {count} comparisons", matched.len());
}
