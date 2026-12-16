// Reuse the pre-existing ledger, including its side and compatibility checks.
#[path = "../../lib/ledger/ledger.rs"]
mod ledger;
use std::sync::atomic::{AtomicUsize, Ordering};
const ONE: i128 = 2_395_008;
const DEN: i128 = 359_251_200_000;
const MISSING: i128 = -(1 << 120);
struct Owner {
    tag: i32,
    shift: i64,
    data: Vec<u16>,
}
struct Allow {
    grant: HashMap<(usize, usize), i64>,
    exception: i64,
    budget: Vec<i64>,
    slots: Vec<i64>,
}
impl Allow {
    fn new(unit: i64) -> Self {
        let mut t = file("duty.txt");
        assert_eq!(t.next().unwrap().parse::<i64>().unwrap(), unit);
        let mut table = HashMap::new();
        for l in t.filter(|s| s.starts_with("b ")) {
            let p = numbers(&l);
            assert!(table.insert(p[0] as usize, p[1]).is_none());
        }
        let mut grant = HashMap::new();
        for l in file("links.txt").filter(|s| s.split_ascii_whitespace().nth(1) == Some("I")) {
            let v = numbers(&l);
            let amount = table[&(v[0] as usize)];
            assert!(amount >= 0);
            if let Some(p) = grant.insert((v[1] as usize, v[2] as usize), amount) {
                assert_eq!(amount, p);
            }
        }
        let budget = file("donor.txt")
            .map(|s| s.parse::<i64>().unwrap())
            .collect();
        let slots = file("slots.txt").map(|s| numbers(&s)[0]).collect();
        Self {
            grant,
            budget,
            slots,
            exception: table[&720000461],
        }
    }
}
struct Fields {
    r: Reading,
    prices: Prices,
    rad: Radial,
    allow: Allow,
    highhead: Vec<usize>,
    owners: Vec<Owner>,
    tag: Vec<i32>,
    compose: [[u8; 96]; 96],
}
#[derive(Clone, Copy)]
struct Arm {
    low: i32,
    other: i32,
    g: usize,
    amount: i128,
}
#[derive(Clone)]
struct Case {
    i: usize,
    parts: Vec<[Vec<Arm>; 2]>,
    raw: usize,
    aux: usize,
}
fn map_parallel<A: Sync, R: Send>(
    input: &[A],
    count: usize,
    worker: impl Fn(&A) -> R + Sync,
) -> Vec<R> {
    let cursor = AtomicUsize::new(0);
    let mut data = std::thread::scope(|s| {
        let mut jobs = vec![];
        for _ in 0..count {
            jobs.push(s.spawn(|| {
                let mut ret = vec![];
                loop {
                    let k = cursor.fetch_add(1, Ordering::Relaxed);
                    if k >= input.len() {
                        break;
                    }
                    ret.push((k, worker(&input[k])));
                }
                ret
            }));
        }
        jobs.into_iter()
            .flat_map(|h| h.join().unwrap())
            .collect::<Vec<_>>()
    });
    data.sort_unstable_by_key(|p| p.0);
    data.into_iter().map(|p| p.1).collect()
}
impl Fields {
    fn new() -> Self {
        let r = Reading::new();
        let prices = Prices::new(&r);
        let rad = Radial::new(&r);
        let allow = Allow::new(prices.unit);
        let mut highhead = vec![N];
        let mut tag = vec![];
        let mut owners = vec![];
        for (j, l) in file("below").chain(file("high.txt")).enumerate() {
            let v = numbers(&l);
            let data = v[5..].iter().map(|&x| x as u16).collect::<Vec<_>>();
            let t = v[1] as i32;
            if j >= 104290 {
                highhead.push(highhead.last().unwrap() + data.len() / 2);
                tag.push(t);
            }
            owners.push(Owner {
                tag: t,
                shift: v[0],
                data,
            });
        }
        assert_eq!(*highhead.last().unwrap(), N + allow.budget.len());
        let compose = std::array::from_fn(|g| {
            std::array::from_fn(|h| {
                let k = (0..48)
                    .find(|&k| {
                        (0..B as usize)
                            .all(|u| r.image[k][u] == r.image[g % 48][r.image[h % 48][u] as usize])
                    })
                    .unwrap();
                (k + 48 * ((g / 48) ^ (h / 48))) as u8
            })
        });
        Self {
            r,
            prices,
            rad,
            allow,
            highhead,
            owners,
            tag,
            compose,
        }
    }
    // A triangle in the low frame. The two slots of the high turn are
    // its low contact and its chord contact, in opposite orders at the two ends.
    fn problem(&self, &i: &usize) -> Case {
        let a = &self.r;
        let cap = 103 + (self.allow.slots[i].max(0) + 1) / 2;
        let mut raw = 0;
        let mut aux = 0;
        let mut grouped = BTreeMap::<E, [Vec<Arm>; 2]>::new();
        for t in 0..2 {
            let u = if t == 1 { i } else { a.next[i] };
            let mut allowed = [HashMap::new(), HashMap::new()];
            let mut lookup = HashMap::new();
            let active = self.prices.rules[u].is_some();
            for g in 0..96 {
                let native = a.view(a.inv[g], exch(a.low[u]));
                let Some(list) = a.by_native.get(&native) else {
                    continue;
                };
                for &(h, k) in list {
                    let id = (h, k, g as u8);
                    let row = &a.high[h as usize];
                    let n = row.len();
                    let obs = a.adjacent(h as usize, k as usize, g);
                    if (0..2).any(|v| {
                        !*allowed[v]
                            .entry(obs[v])
                            .or_insert_with(|| self.rad.accepts(a, u, v, obs[v]))
                    }) {
                        continue;
                    }
                    raw += 1;
                    let sense = if g < 48 { 1 } else { -1 };
                    let at = |j: i32| (k as i32 + sense * j).rem_euclid(n as i32) as usize;
                    let start = -(t as i32);
                    let word = std::array::from_fn::<_, 4, _>(|j| {
                        a.view(g, row[at(start + j as i32 - 1)])
                    });
                    let low = self.highhead[h as usize] + k as usize;
                    let other = self.highhead[h as usize] + at(1 - 2 * t as i32);
                    assert_eq!(word[1 + t], exch(a.low[u]));
                    assert_eq!(word[2 - t], obs[t]);
                    let payid =
                        self.highhead[h as usize] + at(if g < 48 { start } else { start + 1 });
                    let mut amount = if active {
                        let p = self.prices.bounds(u, id, obs, &mut [0; 8]);
                        let grant =
                            p.js.into_iter()
                                .flatten()
                                .filter_map(|j| self.allow.grant.get(&(2 * u + t, j)).copied())
                                .max()
                                .unwrap_or(0);
                        (if t == 1 { p.upper } else { -p.lower }) - grant
                    } else {
                        aux += 1;
                        0
                    };
                    if i == 461 && t == 1 && id == (287521, 0, 6) {
                        amount += self.allow.exception;
                    }
                    let fee = amount as i128 * (DEN / self.prices.unit as i128)
                        - DEN * i128::from(cap.min(self.allow.budget[payid - N]));
                    let arm = Arm {
                        low: low as i32,
                        other: other as i32,
                        g,
                        amount: fee,
                    };
                    let key = (word, self.tag[h as usize]);
                    lookup
                        .entry(key)
                        .and_modify(|q: &mut Arm| {
                            if q.amount < fee {
                                *q = arm
                            }
                        })
                        .or_insert(arm);
                }
            }
            for ((word, _), v) in lookup {
                let key = if t == 1 { word[1] } else { exch(word[2]) };
                grouped.entry(key).or_default()[1 - t].push(v);
            }
        }
        let parts = grouped.into_values().collect();
        Case { i, parts, raw, aux }
    }
    fn edge(&self, u: i32, v: i32, g: usize, after: bool) -> u64 {
        let inv = self.r.inv[g];
        let (a, b, p, q) = if (u, g) <= (v, inv) {
            (u, v, g, after)
        } else {
            (v, u, inv, after == (g >= 48))
        };
        assert!(a >= 0 && b >= 0 && a < 1 << 22 && b < 1 << 22);
        ((a as u64) << 30) | ((b as u64) << 8) | ((p as u64) << 1) | u64::from(!q)
    }
    fn middle(&self, v: Arm, w: Arm) -> u64 {
        let k = self.compose[self.r.inv[v.g]][w.g] as usize;
        self.edge(v.other, w.other, k, v.g < 48)
    }
    fn needed(&self, q: &Case) -> Vec<u64> {
        let mut keys = vec![];
        for [left, right] in &q.parts {
            if left.is_empty() || right.is_empty() {
                continue;
            }
            for &v in left {
                keys.push(self.edge(q.i as i32, v.low, v.g, true) >> 1);
            }
            for &w in right {
                keys.push(self.edge(self.r.next[q.i] as i32, w.low, w.g, false) >> 1);
            }
            for &v in left {
                for &w in right {
                    keys.push(self.middle(v, w) >> 1);
                }
            }
        }
        keys.sort_unstable();
        keys.dedup();
        keys
    }
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    assert_eq!(args.len(), 4);
    let n = args[3].parse::<usize>().unwrap();
    assert!(n > 0);
    let cwd = std::env::current_dir().unwrap();
    let dir = std::fs::canonicalize(&args[1]).unwrap();
    std::env::set_current_dir(&dir).unwrap();
    let p = Fields::new();
    let index = (0..N)
        .filter(|&i| {
            !p.r.mark[i] && (p.prices.rules[i].is_some() || p.prices.rules[p.r.next[i]].is_some())
        })
        .collect::<Vec<_>>();
    let tests = map_parallel(&index, n, |i| p.problem(i));
    let raw = tests.iter().map(|q| q.raw).sum::<usize>();
    let grouped = tests
        .iter()
        .flat_map(|q| &q.parts)
        .map(|[v, w]| v.len() + w.len())
        .sum::<usize>();
    let aux = tests.iter().map(|q| q.aux).sum::<usize>();
    let pairs = tests
        .iter()
        .flat_map(|q| &q.parts)
        .map(|[v, w]| v.len() * w.len())
        .sum::<usize>();
    println!(
        "Triangle jobs {}, occurrences {raw}, profiles {grouped}, auxiliary {aux}, matching pairs {pairs}",
        tests.len()
    );
    let comparison = dir.join(&args[2]);
    std::env::set_current_dir(cwd).unwrap();
    let mut needed = map_parallel(&tests, n, |q| p.needed(q))
        .into_iter()
        .flatten()
        .collect::<Vec<_>>();
    needed.sort_unstable();
    needed.dedup();
    println!("Distinct ledger calls {}", needed.len());
    let mut keys = Vec::with_capacity(needed.len() + 1);
    keys.push([0; 3]);
    for &v in &needed {
        let i = (v >> 29) as u32;
        let j = ((v >> 7) & 0x3fffff) as u32;
        keys.push([i, j, 8 * (v as u32 & 127)]);
    }
    let ledger = ledger::evaluate(dir.to_str().unwrap(), &p.owners, &keys, n);
    let read = |v: u64| {
        let k = needed.binary_search(&(v >> 1)).unwrap() + 1;
        let a = ledger[k];
        (a[0] != i64::MAX).then_some(a[(v & 1) as usize])
    };
    let results = map_parallel(&tests, n, |q| {
        let i = q.i;
        let j = p.r.next[i];
        let mut found = MISSING;
        let mut legal = 0usize;
        for [left, right] in &q.parts {
            if left.is_empty() || right.is_empty() {
                continue;
            }
            let left = left
                .iter()
                .filter_map(|&v| read(p.edge(i as i32, v.low, v.g, true)).map(|c| (v, c)))
                .collect::<Vec<_>>();
            let right = right
                .iter()
                .filter_map(|&v| read(p.edge(j as i32, v.low, v.g, false)).map(|c| (v, c)))
                .collect::<Vec<_>>();
            for &(v, x) in &left {
                for &(w, y) in &right {
                    let Some(z) = read(p.middle(v, w)) else {
                        continue;
                    };
                    let raw = -(i128::from(x) + i128::from(y) + i128::from(z));
                    assert!(raw >= 0);
                    let amount = v.amount + w.amount + i128::from(p.allow.slots[i]) * DEN
                        - raw * (DEN / ONE);
                    found = found.max(amount);
                    legal += 1;
                }
            }
        }
        (i, found, legal)
    });
    let records = std::fs::read(comparison).unwrap();
    assert_eq!(records.len(), tests.len() * 32);
    let mut sum = [0usize; 3];
    for (row, (i, x, nlegal)) in records.chunks_exact(32).zip(results) {
        let head = std::array::from_fn::<_, 4, _>(|k| {
            u32::from_le_bytes(row[4 * k..4 * k + 4].try_into().unwrap())
        });
        assert_eq!(head, [b'I' as u32, i as u32, 0, 0]);
        let v = i128::from_le_bytes(row[16..].try_into().unwrap());
        assert_eq!(v, x, "corner {i}");
        sum[0] += nlegal;
        sum[1] += usize::from(v != MISSING);
        sum[2] += usize::from(v == MISSING);
    }
    println!("Legal triangles, finite maxima, empty maxima {sum:?}");
    println!("PASS");
}
