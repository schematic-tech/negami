/* ADJUST */
const PRICE_DEN: i128 = 359_251_200_000;
const NONE: i128 = -(1 << 120);
type Peaks = HashMap<E, [i64; 3]>;
type Roster = HashMap<usize, [Peaks; 2]>;
const DEAD: i64 = i64::MIN;
fn ints<const T: usize>(s: &[u8]) -> [i32; T] {
    std::array::from_fn(|j| i32::from_le_bytes(s[4 * j..4 * j + 4].try_into().unwrap()))
}
fn key(s: &[u8]) -> E {
    std::array::from_fn(|j| u16::from_le_bytes(s[2 * j..2 * j + 2].try_into().unwrap()))
}
fn binary(p: &str, n: usize) -> Vec<u8> {
    let b = std::fs::read(p).unwrap();
    assert!(b.len().is_multiple_of(n));
    b
}
struct Tape {
    data: Vec<u8>,
    at: usize,
    counts: [[usize; 2]; 2],
}
impl Tape {
    fn open(path: &str) -> Self {
        Self {
            data: binary(path, 32),
            at: 0,
            counts: [[0; 2]; 2],
        }
    }
    fn check(&mut self, letter: u8, i: usize, j: usize, k: usize, v: i128) {
        let row = &self.data[self.at..self.at + 32];
        self.at += 32;
        let id = ints::<4>(row);
        assert_eq!(id, [letter as i32, i as i32, j as i32, k as i32]);
        let encoded = i128::from_le_bytes(row[16..].try_into().unwrap());
        assert_eq!(v, encoded, "record {id:?}");
        self.counts[usize::from(letter == b'P')][usize::from(v != NONE)] += 1;
    }
}
struct Coverage {
    rules: Roster,
    exterior: Vec<i64>,
    reach: HashMap<E, usize>,
    legacy: HashSet<usize>,
    extra: i64,
    unit: i128,
    labels: HashMap<usize, usize>,
}
impl Coverage {
    fn enumerate(r: &Reading, p: &Prices) -> Self {
        let legacy = file("levels.txt")
            .map(|s| numbers(&s)[1] as usize)
            .collect::<HashSet<_>>();
        let labels = file("updates.txt")
            .filter(|s| s.starts_with("Q "))
            .map(|s| {
                let t = numbers(&s);
                (t[1] as usize, 20_000_000 + t[0] as usize)
            })
            .collect();
        let reach = binary("reach.bin", 12)
            .chunks_exact(12)
            .enumerate()
            .map(|(i, b)| (key(b), i))
            .collect();
        let mut charges = file("duty.txt");
        assert_eq!(charges.next().unwrap().parse::<i64>().unwrap(), p.unit);
        let debit = charges
            .filter(|s| s.starts_with("b "))
            .map(|s| {
                let n = numbers(&s);
                (n[0], n[1])
            })
            .collect::<HashMap<_, _>>();
        let extra = debit[&720000461];
        let mut grant = HashMap::new();
        for l in file("links.txt").filter(|s| s.split_ascii_whitespace().nth(1) == Some("I")) {
            let n = numbers(&l);
            let val = debit[&n[0]];
            assert!(val >= 0);
            if let Some(old) = grant.insert((n[1] as usize, n[2] as usize), val) {
                assert_eq!(old, val);
            }
        }
        let mut rules = HashMap::new();
        let fit = Radial::new(r);
        let mut stat = [0; 8];
        let mut keys = 0;
        let mut visits = 0;
        for &i in &p.order {
            let mut slot: [Peaks; 2] = [HashMap::new(), HashMap::new()];
            let mut checked = [HashMap::new(), HashMap::new()];
            for g in 0..96 {
                let native = r.view(r.inv[g], exch(r.low[i]));
                let Some(list) = r.by_native.get(&native) else {
                    continue;
                };
                for &(h, k) in list {
                    let obs = r.adjacent(h as usize, k as usize, g);
                    if (0..2).any(|t| {
                        !*checked[t]
                            .entry(obs[t])
                            .or_insert_with(|| fit.accepts(r, i, t, obs[t]))
                    }) {
                        continue;
                    }
                    visits += 1;
                    let result = p.bounds(i, (h, k, g as u8), obs, &mut stat);
                    for (t, v) in [-result.lower, result.upper].into_iter().enumerate() {
                        let f = result
                            .js
                            .into_iter()
                            .flatten()
                            .filter_map(|j| grant.get(&(2 * i + t, j)).copied())
                            .max()
                            .unwrap_or(0);
                        let q = if t == 0 {
                            -result.marked[0]
                        } else {
                            result.marked[1]
                        };
                        let peak = slot[t].entry(obs[t]).or_insert([DEAD; 3]);
                        for (x, y) in peak.iter_mut().zip([v, q, v - f]) {
                            *x = (*x).max(y);
                        }
                    }
                }
            }
            keys += slot[0].len() + slot[1].len();
            assert!(rules.insert(i, slot).is_none());
        }
        println!("Admitted incidences {visits}, signed record groups {keys}");
        let exterior = (0..N)
            .map(|i| {
                if p.selected[i] {
                    p.fixed[N + i]
                } else {
                    p.passive.get(2 * i + 1).copied().unwrap_or(0)
                }
            })
            .collect();
        assert_eq!(PRICE_DEN % i128::from(p.unit), 0);
        Self {
            rules,
            exterior,
            reach,
            legacy,
            extra,
            unit: PRICE_DEN / i128::from(p.unit),
            labels,
        }
    }
    fn best(&self, i: usize, t: usize, marked: bool) -> i64 {
        self.rules.get(&i).map_or(0, |slots| {
            slots[t]
                .values()
                .map(|q| q[usize::from(marked)])
                .max()
                .unwrap_or(DEAD)
        })
    }
    fn direct(&self, p: &Prices, i: usize, t: usize, e: E) -> i32 {
        let id = p.rules[i].as_ref().unwrap().sides[t].base[&e];
        let name = *self.labels.get(&id).unwrap_or(&id);
        (name as i32 + 1) * if t == 0 { -1 } else { 1 }
    }
    fn cost(&self, left: i64, right: i64, bonus: i64) -> i128 {
        if left == DEAD || right == DEAD {
            NONE
        } else {
            self.unit * (i128::from(left) + i128::from(right)) - PRICE_DEN * i128::from(bonus)
        }
    }
    fn single(&self, p: &Prices, r: &Reading, file: &mut Tape, extra: &Adjust) {
        let mut top = vec![NONE; N];
        let mut pairs = 0;
        {
            let marks = binary("q1exact.bin", 32);
            assert_eq!(marks.len(), 32 * 29_290_023);
            let extra_rows = binary("q145.bin", 4);
            assert_eq!(extra_rows.len() * 8, marks.len());
            let mut hits = 0usize;
            for (row, inc) in marks.chunks_exact(32).zip(extra_rows.chunks_exact(4)) {
                let i = ints::<1>(row)[0] as usize;
                assert!(r.mark[i]);
                let base = i64::from(ints::<1>(&row[28..])[0]);
                let allowance = extra.amount(i, key(&row[4..16]), key(&row[16..28]), base);
                assert_eq!(allowance - base, i64::from(ints::<1>(inc)[0]));
                assert!(base >= 0 && allowance >= base);
                hits += usize::from(allowance == base);
                if !p.selected[i] {
                    continue;
                }
                let j = r.next[i];
                if let (Some(a), Some(b)) = (
                    self.rules[&i][1].get(&key(&row[4..16])),
                    self.rules[&j][0].get(&key(&row[16..28])),
                ) {
                    pairs += 1;
                    top[i] = top[i].max(self.cost(a[0], b[0], allowance));
                }
            }
            println!("Q1 checked increments {} zero {hits}", marks.len() / 32);
        }
        let mut counts = [0; 4];
        for i in 0..N {
            let j = r.next[i];
            let fixed = [self.exterior[i], -self.exterior[j]];
            if !p.selected[i]
                && (r.mark[i]
                    || (!self.rules.contains_key(&i)
                        && !self.rules.contains_key(&j)
                        && fixed == [0, 0]))
            {
                continue;
            }
            if r.mark[i] {
                file.check(b'I', i, 0, 0, top[i]);
                counts[0] += usize::from(top[i] != NONE);
            }
            for (mask, u, t, f) in [(1, j, 0, fixed[0]), (2, i, 1, fixed[1])] {
                let f = f + if mask == 2 && i == 461 { self.extra } else { 0 };
                let mut by = BTreeMap::new();
                if r.mark[i] || !self.rules.contains_key(&u) {
                    by.insert(0, self.best(u, t, false));
                } else {
                    for (&obs, peak) in &self.rules[&u][t] {
                        let group = if self.legacy.contains(&u) {
                            self.reach[&exch(obs)]
                        } else {
                            0
                        };
                        let v = by.entry(group).or_insert(DEAD);
                        *v = (*v).max(peak[2]);
                    }
                    if by.is_empty() {
                        by.insert(0, DEAD);
                    }
                }
                counts[mask] += by.len();
                for (g, peak) in by {
                    file.check(b'I', i, mask, g, self.cost(f, peak, 0));
                }
            }
            counts[3] += 1;
            file.check(b'I', i, 3, 0, self.cost(fixed[0], fixed[1], 0));
        }
        println!("Q1 literal pairs {pairs}, active Q1, mixed masks and double exterior {counts:?}");
    }
}
fn alias(k: i32, x: i32, y: i32) -> [i32; 3] {
    if x + y == 0 {
        [k, 0, 0]
    } else {
        [k, x.min(y), x.max(y)]
    }
}
fn reserve(r: &Reading, contacts: &[u8]) -> HashMap<[i32; 3], i64> {
    let extras = binary("extra.bin", 8)
        .chunks_exact(8)
        .map(|b| {
            let [i, v] = ints::<2>(b);
            assert!(v > 0);
            (i as usize, i64::from(v))
        })
        .collect::<HashMap<_, _>>();
    let mut gains = HashMap::new();
    let mut ban = HashSet::new();
    for (t, raw) in binary("obs.bin", 28).chunks_exact(28).enumerate() {
        let [letter, k, i, _, m, x, y] = ints::<7>(raw);
        if letter != b'P' as i32 || m != 0 || !r.mark[i as usize] {
            continue;
        }
        let first = ints::<1>(&contacts[k as usize * 12..])[0];
        let key = alias(2 * k + i32::from(i != first), x, y);
        if let Some(&v) = extras.get(&t) {
            let g = gains.entry(key).or_insert(v);
            *g = (*g).min(v);
        } else {
            ban.insert(key);
        }
    }
    gains.retain(|k, _| !ban.contains(k));
    gains
}
fn chord(
    r: &Reading,
    x: E,
    y: E,
    side: usize,
    chart: usize,
    step: &HashMap<[u16; 2], HashSet<u16>>,
) -> bool {
    let mut q = [exch(x), r.view(chart, exch(y))];
    if side == 1 {
        q.reverse();
    }
    let [u, v] = [q[0], r.view(48, q[1])];
    assert_eq!((u[2], v[2]), (B, B));
    let Some(a) = step.get(&[u[0], u[1]]) else {
        return false;
    };
    let Some(b) = step.get(&[v[0], v[1]]) else {
        return false;
    };
    a.iter()
        .any(|&m| b.contains(&r.dict.inv[r.dict.rev[m as usize] as usize]))
}
fn paired(r: &Reading, p: &Prices, record: &Coverage, tape: &mut Tape, extra: &Adjust) {
    let raw = binary("wide.edges", 12);
    let contacts = &raw[12..];
    let gains = reserve(r, contacts);
    let mut mixed = HashMap::<i32, Vec<(E, i64)>>::new();
    for s in file("mqprice") {
        let a = numbers(&s);
        mixed
            .entry(a[0] as i32)
            .or_default()
            .push((plain(&a[1..7]), a[7]));
    }
    let mut step = HashMap::<[u16; 2], HashSet<u16>>::new();
    for &[x, y, z] in support::pricer::prepare().terms() {
        for (g, v) in r.image.iter().enumerate() {
            let [a, b, c] = (if g < 48 { [x, y, z] } else { [z, y, x] }).map(|i| v[i as usize]);
            for k in [a, B] {
                step.entry([k, b]).or_default().insert(c);
            }
        }
    }
    let q2 = binary("q2expanded.bin", 20);
    assert_eq!(q2.len() / 20, extra.paired.len());
    let mut count = [0usize; 7];
    for (row, adj) in q2.chunks_exact(20).zip(&extra.paired) {
        let [index, a, b, c, d] = ints::<5>(row);
        let [u1, x, y, z] = adj.map(|u| i32::try_from(u).unwrap());
        assert_eq!(u1, index);
        let k = index as usize / 2;
        let f = (index % 2) as usize;
        let [l, u, s] = ints::<3>(&contacts[12 * k..]);
        let g = (s / 8) as usize;
        let t = f ^ usize::from(g < 48);
        let endpoint = |v: i32, h| {
            if h == 0 {
                r.next[v as usize]
            } else {
                r.prev[v as usize]
            }
        };
        let i = endpoint(l, f);
        let j = endpoint(u, t);
        if !p.selected[i] && !p.selected[j] {
            continue;
        }
        let price = [a, b, c, d];
        let inc = [x, y, z, 0];
        for m in 0..4 {
            if price[m] == 0 {
                continue;
            }
            count[m] += 1;
            assert!(price[m] > 0);
            let offer = i64::from(price[m]) + i64::from(inc[m]);
            assert!(offer >= 0);
            let mut value = NONE;
            if m == 0 && p.selected[i] && p.selected[j] {
                for (&q, bounds) in &record.rules[&j][t] {
                    let e = r.view(g, exch(q));
                    if let Some(other) = record.rules[&i][f].get(&e) {
                        let label =
                            alias(index, record.direct(p, i, f, e), record.direct(p, j, t, q));
                        let extra = *gains.get(&label).unwrap_or(&0);
                        count[5] += usize::from(extra > 0);
                        value = value.max(record.cost(bounds[1], other[1], offer + extra));
                    }
                }
            } else if m == 0 && mixed.contains_key(&index) {
                let (slot, side) = if p.selected[i] { (i, f) } else { (j, t) };
                for &(label, fee) in &mixed[&index] {
                    if let Some(bounds) = record.rules[&slot][side].get(&label) {
                        assert!(fee >= i64::from(price[m]));
                        value = value.max(record.cost(bounds[1], 0, i64::from(inc[m]) + fee));
                    }
                }
            } else if m == 3 && !chord(r, r.low[i], r.low[j], f, g, &step) {
                count[4] += 1;
            } else {
                let block = |k: usize, s: usize, pos: usize| {
                    if m & (1 << pos) != 0 {
                        record.exterior[k] * if s == 0 { -1 } else { 1 }
                    } else {
                        record.best(k, s, m == 0)
                    }
                };
                value = record.cost(block(i, f, 0), block(j, t, 1), offer);
            }
            count[6] += usize::from(value == NONE);
            tape.check(b'P', k, f, m, value);
        }
    }
    println!(
        "Positive Q2 extras {}, masks, excluded exteriors, raised and absent {count:?}",
        gains.len()
    );
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    assert_eq!(args.len(), 4);
    std::env::set_current_dir(&args[1]).unwrap();
    let r = Reading::new();
    let p = Prices::new(&r);
    let coverage = Coverage::enumerate(&r, &p);
    let mut tape = Tape::open(&args[2]);
    let donor = Adjust::read(&r, &args[3]);
    let raw = binary("q139.bin", 16);
    assert_eq!(raw.len(), donor.paired.len() * 16);
    for (v, b) in donor.paired.iter().zip(raw.chunks_exact(16)) {
        assert_eq!(*v, ints::<4>(b).map(i64::from));
    }
    drop(raw);
    coverage.single(&p, &r, &mut tape, &donor);
    paired(&r, &p, &coverage, &mut tape, &donor);
    assert_eq!(tape.at, tape.data.len());
    println!("I and P counts (absent, actual) {:?}", tape.counts);
    println!("PASS");
}
