#[derive(Clone, Copy)]
struct Slot {
    prev: u32,
    next: u32,
    e: E,
}
const NS: u32 = 654907;
const TARGET: i64 = 2060000;
const CREDIT: i64 = 2200000;
const RECIPIENTS: [(usize, usize); 4] = [(84037, 4), (84717, 4), (302464, 3), (217109, 3)];
const BASE: i64 = 2060000;
struct Test {
    id: usize,
    first_pass: bool,
    pays: Vec<bool>,
    start: usize,
    budget: i64,
    prices: Vec<i64>,
}
fn high_key(ch: &Charts, e: E, f: E) -> [E; 2] {
    let mut z = [[BL; 6]; 2];
    for r in [0u8, 48] {
        let [a, b] = if r == 0 { [e, f] } else { [f, e] };
        let pivot = ch.act(a, r)[1] as usize;
        for &j in &ch.min[pivot] {
            z = z.min([ch.act(a, r + j), ch.act(b, r + j)]);
        }
    }
    z
}
const LARGE: I = 60000004;
#[derive(Default)]
struct Asked {
    trade: HashMap<(usize, usize, usize, usize, usize), u32>,
    units: HashMap<usize, usize>,
    single: std::collections::HashSet<E>,
    di: std::collections::HashSet<u32>,
    p: HashMap<usize, I>,
    w: HashMap<[u32; 3], (u32, I)>,
    target: std::collections::HashSet<[E; 2]>,
}
impl Asked {
    fn new(d: &str, ch: &Charts, s: &[Slot]) -> Self {
        let mut ret = Self::default();
        for l in lines(d, "high.trade") {
            let [h, t, k, j, g, key] = parse(&l);
            assert!(key.abs() >= 700000000 && key.abs() < 800000000);
            if key > 0 {
                *ret.units.entry(h as usize).or_default() += 1;
            }
            let x = (h as usize, t as usize, k as usize, j as usize, g as usize);
            assert!(
                ret.trade
                    .insert(
                        x,
                        key.unsigned_abs() as u32 + if key < 0 { 1u32 << 31 } else { 0 }
                    )
                    .is_none()
            );
        }
        let mut reader = lines(d, "high.req");
        while let Some(line) = reader.next() {
            let [key, l, r, g, y, i, p, q] = parse(&line);
            let l = s[l as usize];
            let r = s[r as usize];
            if key >= 600000000 {
                let id = key as u32;
                assert!(ret.di.insert(id));
                ret.single.insert(ch.frames(x(l.e)).0);
                continue;
            }
            let (a, b) = if key < 500000000 {
                if let Some(prev) = ret.p.insert((key - 400000000) as usize, y) {
                    assert_eq!(prev, y);
                }
                (0, g as u8)
            } else {
                assert!(
                    ret.w
                        .insert([i as u32, p as u32, q as u32], (key as u32, y))
                        .is_none()
                );
                let [other, g, h, _, _, _, _, _] = parse(&reader.next().unwrap());
                assert_eq!(key + 100000000, other);
                (g as u8, h as u8)
            };
            let u = x(ch.act(l.e, a));
            let v = x(ch.act(r.e, b));
            for t in [[u, v], [v, u]] {
                ret.target.insert(high_key(ch, t[0], t[1]));
            }
        }
        println!(
            "requested {} {} physical key classes {}",
            ret.p.len(),
            ret.w.len(),
            ret.target.len()
        );
        ret
    }
}
struct Atlas {
    slots_on: Vec<bool>,
    goal: Asked,
    high: std::collections::HashSet<[E; 2]>,
    recipient: HashMap<E, Vec<E>>,
    tests: Vec<Test>,
    ch: Charts,

    slots: Vec<Slot>,
}
impl Atlas {
    fn new(dir: &str, path: &str) -> Self {
        let mut active = vec![false; 104290];
        for row in BufReader::new(File::open(path).unwrap()).lines() {
            let i = row.unwrap().parse::<usize>().unwrap();
            assert!(!active[i]);
            active[i] = true;
        }
        assert_eq!(active.iter().filter(|&&t| t).count(), 877);
        let ch = Charts::new();

        let mut slots = vec![];
        let mut tests = vec![];
        let mut slots_on = vec![];
        let mut goal = Asked::default();
        let mut priority: HashMap<E, u8> = HashMap::new();
        let mut old = lines(dir, "caps.txt");
        let mut fresh = lines(dir, "donor.txt");
        let mut positions = 0;
        let mut changed = 0;
        let mut smallest = I::MAX;
        let mut open = [I::MAX; 3];
        let mut eligible = std::collections::HashSet::new();
        for (id, line) in lines(dir, "high.txt").enumerate() {
            let Some(&(_, at)) = RECIPIENTS.iter().find(|p| p.0 == id) else {
                continue;
            };
            let data = line
                .split_whitespace()
                .skip(5)
                .map(|s| s.parse::<u16>().unwrap())
                .collect::<Vec<_>>();
            let r = record(&ch, &data, at);
            for g in 0..96 {
                eligible.insert(x(ch.act(r, g)));
            }
        }
        let mut high = std::collections::HashSet::new();
        let mut recipient = HashMap::<E, Vec<E>>::new();
        let mut offers = 0;
        let mut donors = 0;
        let (mut recipients, mut premium) = (0usize, 0usize);
        for (row, l) in lines(dir, "low.txt")
            .chain(lines(dir, "high.txt"))
            .enumerate()
        {
            let mut t = l.split_ascii_whitespace();
            let shift = t.next().unwrap().parse::<I>().unwrap();
            let _tag = t.next().unwrap().parse::<i32>().unwrap();
            let data = t
                .skip(3)
                .map(|x| x.parse::<u16>().unwrap())
                .collect::<Vec<_>>();
            let n = data.len() / 2;
            assert_eq!(2 * n, data.len());
            assert!((4..=24).contains(&n));
            let first = slots.len();
            if row < 104290 {
                for u in 0..n {
                    let r = record(&ch, &data, u);
                    let k = ch.frames(x(r)).0;
                    let good = active[row];
                    slots_on.push(good);
                    *priority.entry(k).or_default() |= 1u8 + u8::from(good);
                }
            } else {
                if row == 104290 {
                    assert_eq!(first, NS as usize);
                    goal = Asked::new(dir, &ch, &slots);
                }
                let mut prices = vec![];
                let mut marks = 0;
                for &y in data[1..].iter().step_by(2) {
                    let h = old.next().unwrap().parse::<I>().unwrap();
                    let hp = fresh.next().unwrap().parse::<I>().unwrap();
                    positions += 1;
                    changed += usize::from(h != hp);
                    if y == BL {
                        assert_eq!(hp, h);
                        assert!(hp >= 9100000);
                        marks += 1;
                    } else {
                        assert!((4100000..=h).contains(&hp));
                    }
                    prices.push(hp);
                }
                for u in 0..n {
                    if data[2 * u + 1] == BL {
                        high.insert(high_key(
                            &ch,
                            record(&ch, &data, u),
                            record(&ch, &data, (u + 1) % n),
                        ));
                    }
                }
                if row == 104290 + 199323 {
                    let e = record(&ch, &data, 4);
                    let f = record(&ch, &data, 0);
                    for g in 0..96 {
                        let [x, y] = if g < 48 { [e, f] } else { [f, e] };
                        recipient
                            .entry(ch.act(y, g))
                            .or_default()
                            .push(ch.act(x, g));
                    }
                }
                let c = 12 - (2 * n + marks) as i64;
                let budget = shift + U * (BASE + 209000 * c);
                let possible = (0..n)
                    .filter(|&u| eligible.contains(&record(&ch, &data, u)))
                    .count();
                let transfer = U * CREDIT * possible as i64;
                let flags = (0..n)
                    .map(|i| {
                        priority
                            .get(&ch.frames(record(&ch, &data, i)).0)
                            .copied()
                            .unwrap_or_default()
                    })
                    .collect::<Vec<_>>();
                let nm = (0..n)
                    .filter(|&j| {
                        let u = record(&ch, &data, j);
                        let v = record(&ch, &data, (j + 1) % n);
                        goal.target.contains(&high_key(&ch, u, v))
                            || data[2 * j + 1] != BL
                                && [u, v]
                                    .iter()
                                    .any(|&i| goal.single.contains(&ch.frames(i).0))
                    })
                    .count();
                let arms = (0..n).filter(|&i| flags[i] & 2 != 0).count();
                recipients += usize::from(arms > 0);
                premium += arms;
                let required = (TARGET * ((1 + n + marks) as i64 - possible as i64)
                    + LIMIT * arms as i64
                    + CAP * (n - marks) as i64
                    + (LARGE + 2) * nm as I
                    + 32000000 * goal.units.get(&(row - 104290)).copied().unwrap_or(0) as I)
                    * U;
                let margin = budget - U * prices.iter().sum::<I>() - transfer;
                smallest = smallest.min(margin);
                if possible > 0 {
                    offers += possible;
                    donors += 1;
                    open[0] = open[0].min(margin - required);
                }
                let first_pass = margin
                    < (TARGET * ((1 + n + marks) as i64 - possible as i64)
                        + 32_000_004 * arms as i64
                        + CAP * (n - marks) as i64)
                        * U;
                if margin >= required {
                    open[1] = open[1].min(margin);
                    if possible > 0 {
                        open[2] = open[2].min(margin - required);
                    }
                } else {
                    tests.push(Test {
                        first_pass,
                        id: row - 104290,
                        pays: (0..n)
                            .map(|i| eligible.contains(&record(&ch, &data, i)))
                            .collect(),
                        start: first,
                        budget,
                        prices,
                    });
                }
            }
            for j in 0..n {
                let a = (j + n - 1) % n;
                let b = (j + 1) % n;
                let left = data[2 * a + 1];
                let right = data[2 * j + 1];
                let w = data[2 * j];
                let e = [
                    if left == BL { BL } else { data[2 * a] },
                    w,
                    if right == BL { BL } else { data[2 * b] },
                    right,
                    ch.d.inv[w as usize],
                    ch.d.inv[left as usize],
                ];
                slots.push(Slot {
                    prev: (first + a) as u32,
                    next: (first + b) as u32,
                    e,
                });
            }
        }
        assert_eq!(positions, 3463089);
        assert!(old.next().is_none() && fresh.next().is_none());
        println!(
            "high positions {positions}, changes {changed}, initial least margin {smallest}, retested {}",
            tests.len()
        );
        println!("potential slots {offers} among {donors} high, minima {open:?}");
        assert!(open[2] >= 0);
        println!("opposite high classes {}", high.len());
        println!("priority slots {premium}, recipients {recipients}");
        Self {
            goal,
            ch,
            slots,
            tests,
            high,
            recipient,
            slots_on,
        }
    }
}
fn parse<const K: usize>(row: &str) -> [i64; K] {
    let mut iter = row.split_whitespace().map(|s| s.parse().unwrap());
    let a = std::array::from_fn(|_| iter.next().unwrap());
    assert!(iter.next().is_none());
    a
}
fn idx(v: i64) -> u32 {
    u32::try_from(v).unwrap()
}
#[derive(Clone, Copy)]
struct Link {
    to: u32,
    g: u8,
    z: i32,
}
struct Plan {
    raw_id: Vec<u32>,
    z: Vec<bool>,
    u: HashMap<[u32; 4], u32>,
    adj: Vec<Vec<Link>>,
    old: Vec<[i64; 3]>,
    x: Vec<I>,
    p: Vec<I>,
    label: Vec<u32>,
    gamma: HashMap<[u32; 3], I>,
}
impl Plan {
    fn new(dir: &str, a: &Atlas, incidences: &str) -> Self {
        let x = lines(dir, "slots.txt")
            .map(|l| parse::<2>(&l)[0])
            .collect::<Vec<_>>();
        assert_eq!(x.len(), NS as usize);
        let mut gamma = HashMap::new();
        for line in lines(dir, "gamma.txt") {
            let [k, r, s, c] = parse(&line);
            assert!(r > 0 || s > 0);
            assert!(gamma.insert([idx(k), idx(r), idx(s)], c).is_none());
        }
        let mut keys = HashMap::new();
        for line in lines(dir, "pairs.txt") {
            let [i, j, g, b, t] = parse(&line);
            assert!(keys.insert([idx(i), idx(j), idx(g)], (b, idx(t))).is_none());
        }
        let supplied = keys.len();
        let mut adj = vec![vec![]; a.slots.len()];
        // The independent incidence file gives every eligible low-low and
        // low-high contact. No high-high transition uses a contact price.
        let mut eligible = vec![false; a.slots.len()];
        for t in &a.tests {
            eligible[t.start..t.start + t.prices.len()].fill(true);
        }
        let mut p = vec![0];
        let mut label = vec![0];
        let mut ids = vec![0];
        let mut old = vec![[0; 3]];
        let mut tags = 0;
        let mut u = HashMap::new();
        let f = File::open(incidences).unwrap();
        let size = f.metadata().unwrap().len();
        assert_eq!(size, 6_213_663_440);
        let mut f = BufReader::with_capacity(1 << 20, f);
        let mut bytes = [0u8; 40];
        for _ in 0..size / 40 {
            f.read_exact(&mut bytes).unwrap();
            let [i, j, bits, raw_id] = std::array::from_fn(|i| {
                u32::from_le_bytes(bytes[4 * i..4 * i + 4].try_into().unwrap())
            });
            if j >= NS && !eligible[j as usize] {
                continue;
            }
            let k = old.len();
            old.push(std::array::from_fn(|t| {
                i64::from_le_bytes(bytes[16 + 8 * t..24 + 8 * t].try_into().unwrap())
            }));
            p.push(0);
            label.push(0);
            ids.push(2 * raw_id + u32::from(bits & 4 != 0));
            let g = (bits / 8) as u8;
            let h = a.ch.inv[g as usize];
            if j < NS
                && let Some((v, t)) = keys.remove(&[i, j, g as u32])
            {
                p[k] = v;
                label[k] = t;
                tags += usize::from(t != 0);
            }
            if bits & 4 != 0 {
                assert_eq!(p[k], 0);
                assert_eq!(old[k][0], old[k][1]);
            }

            if j < NS && a.slots_on[i as usize] && a.slots_on[j as usize] {
                for side in 0..2u32 {
                    if bits & (2 >> side) == 0 {
                        let id = 300000000 + 2 * raw_id + if bits & 4 != 0 { 0 } else { side };
                        let t = [i, j, u32::from(g), 1 - side];
                        let r = [j, i, u32::from(h), if g < 48 { side } else { 1 - side }];
                        for q in [t, r] {
                            if let Some(v) = u.insert(q, id) {
                                assert_eq!(v, id);
                            }
                        }
                    }
                }
            }
            let z = i32::try_from(k).unwrap();
            if j < NS {
                adj[i as usize].push(Link { to: j, g, z });
            }
            if (i, g) != (j, h) {
                adj[j as usize].push(Link {
                    to: i,
                    g: h,
                    z: if g < 48 { -z } else { z },
                });
            }
        }
        assert!(keys.is_empty(), "unmatched {}", keys.len());
        for v in &mut adj {
            v.sort_unstable_by_key(|w| (w.to, w.g));
            assert!(v.windows(2).all(|w| (w[0].to, w[0].g) < (w[1].to, w[1].g)));
        }
        println!(
            "Incidences {} priced {supplied} tagged {tags}",
            old.len() - 1
        );
        assert_eq!(u.len(), 82813);
        let z = a.slots_on.clone();
        Self {
            raw_id: ids,
            adj,
            old,
            x,
            p,
            label,
            gamma,
            z,
            u,
        }
    }
    fn corner(&self, t: u32, v: i32, w: i32) -> I {
        let l = self.label[v.unsigned_abs() as usize];
        let r = self.label[w.unsigned_abs() as usize];
        if l == 0 && r == 0 {
            self.x[t as usize]
        } else {
            self.gamma[&[t, l, r]]
        }
    }

    fn old(&self, z: i32) -> I {
        self.old[z.unsigned_abs() as usize][usize::from(z < 0)]
    }
    fn shift(&self, z: i32) -> I {
        self.p[z.unsigned_abs() as usize] * I::from(z.signum())
    }
}
