//! Face ledger on triangles. Use signed maps only for canonicalization.
//! Read every allowed reflected key explicitly, including both signs of pi.
use super::*;
use readings::High;
use windows::Windows;
pub const T: i64 = 45_737_200_000;
type Step = [Record; 2];
type Triple = [Record; 3];
type Corner = [Record; 4];
type Join = [Record; 5];
type Fees<const M: usize> = HashMap<[Record; M], i64>;

fn r<const M: usize>(f: &mut std::str::SplitAsciiWhitespace<'_>) -> [Record; M] {
    let key =
        std::array::from_fn(|_| std::array::from_fn(|_| f.next().unwrap().parse::<u16>().unwrap()));
    assert!(f.next().is_none());
    key
}
fn insert<K: std::hash::Hash + Eq>(t: &mut HashMap<K, i64>, k: K, value: i64) {
    if let Some(v) = t.insert(k, value) {
        assert_eq!(v, value);
    }
}
fn turn(c: &Charts, [u, v]: Step) -> Step {
    [c.rev(v), c.rev(u)]
}
fn root(c: &Charts, [u, v, w]: Triple) -> Triple {
    [c.rev(u), c.rev(w), c.rev(v)]
}
fn mirror(c: &Charts, [l, u, v, r]: Corner) -> Corner {
    [c.mirror(r), c.rev(v), c.rev(u), c.mirror(l)]
}
fn opposite([u, v, w, l, b]: Join) -> Join {
    [exchange(u), b, exchange(l), exchange(w), v]
}
fn reflect(c: &Charts, [u, v, w, l, b]: Join) -> Join {
    [c.rev(u), c.rev(w), c.rev(v), c.mirror(b), c.mirror(l)]
}
fn positive(f: &mut HashMap<Record, i64>, s: Record, value: i64) {
    let best = f.entry(s).or_default();
    *best = (*best).max(value);
}
fn lookup<const M: usize>(t: &Fees<M>, c: &Charts, key: [Record; M]) -> i64 {
    t.get(&c.norm(key)).copied().unwrap_or(0)
}

#[derive(Default)]
struct Initial {
    a: Fees<2>,
    j: Fees<3>,
    y: Fees<2>,
    h: HashMap<(i32, Corner), i64>,
    delta: Fees<4>,
    successors: HashMap<Record, Vec<(Record, i64)>>,
    first: HashMap<Record, i64>,
}
#[derive(Default)]
pub struct Sides {
    p: Fees<3>,
    lambda: HashMap<Record, i64>,
    f: Fees<3>,
    z: Fees<3>,
    supplement: Fees<3>,
    arm: Fees<4>,
    pi: HashMap<(i32, i32, Join), i64>,
}
fn load(c: &Charts) -> (Initial, Sides) {
    let mut a = Initial::default();
    let mut side = Sides::default();
    for line in lines("initial.txt") {
        let mut f = line.split_ascii_whitespace();
        let key = f.next().unwrap();
        let value = f.next().unwrap().parse().unwrap();
        match key {
            "P" => {
                let [e, l, v] = r(&mut f);
                for key in [[e, l, v], [c.mirror(e), c.mirror(v), c.mirror(l)]] {
                    insert(&mut side.p, c.norm(key), value);
                    positive(&mut side.lambda, c.norm([exchange(key[0])])[0], value);
                }
            }
            "A" => {
                let key = r(&mut f);
                for step in [key, turn(c, key)] {
                    insert(&mut a.a, c.norm(step), value);
                }
            }
            "J" => {
                let [u, v, w] = r(&mut f);
                for key in [[u, v, w], [c.rev(v), c.rev(u), c.rev(w)]] {
                    insert(&mut a.j, c.norm(key), value);
                }
            }
            "L" => {
                insert(&mut side.arm, c.norm(r(&mut f)), value);
            }
            "F" | "Z" => {
                let entry = r(&mut f);
                let target = if key == "F" { &mut side.f } else { &mut side.z };
                for k in [entry, root(c, entry)] {
                    insert(target, c.norm(k), value);
                }
            }
            // E cancels on each edge and Q is a marked corner amount.
            "E" | "Q" => {}
            _ => panic!("unexpected first-table entry {key}"),
        }
    }
    for line in lines("angles") {
        let mut f = line.split_ascii_whitespace();
        let key = f.next().unwrap();
        let value = f.next().unwrap().parse().unwrap();
        match key {
            "H" => {
                let j = f.next().unwrap().parse().unwrap();
                let k = r(&mut f);
                for v in [k, mirror(c, k)] {
                    insert(&mut a.h, (j, c.norm(v)), value);
                }
            }
            "Y" => {
                let k = r(&mut f);
                for v in [k, turn(c, k)] {
                    insert(&mut a.y, c.norm(v), value);
                }
            }
            _ => panic!("unexpected angular price"),
        }
    }
    for line in lines("roles") {
        let mut f = line.split_ascii_whitespace();
        assert_eq!(f.next(), Some("R"));
        let value = f.next().unwrap().parse().unwrap();
        let k = r(&mut f);
        for v in [k, root(c, k)] {
            insert(&mut side.supplement, c.norm(v), value);
        }
    }
    for line in lines("skew") {
        let mut f = line.split_ascii_whitespace();
        assert_eq!(f.next(), Some("P"));
        let value = f.next().unwrap().parse::<i64>().unwrap();
        let j = f.next().unwrap().parse().unwrap();
        let k = f.next().unwrap().parse().unwrap();
        let key = r(&mut f);
        for (p, q, z, v) in [(j, k, key, value), (k, j, opposite(key), -value)] {
            insert(&mut side.pi, (p, q, c.norm(z)), v);
            insert(&mut side.pi, (q, p, c.norm(reflect(c, z))), v);
        }
    }
    (a, side)
}

impl Initial {
    fn deductions(&mut self, c: &Charts, sides: &Sides) {
        // A nonzero delta needs two positive arms. Anchor the first arm
        // literally and align every possible second arm on the common
        // three records. Only the relabelling of the last flank remains.
        let mut arms = HashMap::<Triple, Vec<(Record, i64)>>::new();
        for (&[u, v, w, l], &x) in &sides.arm {
            assert!(x > 0 && x <= lookup(&self.j, c, [u, v, w]));
            arms.entry([u, v, w]).or_default().push((l, x));
        }
        for (&[u, v, w, l], &x) in &sides.arm {
            let j = lookup(&self.j, c, [u, v, w]);
            let b = [c.rev(v), c.rev(u), c.rev(w)];
            for &g in &c.heads[b[0][1] as usize] {
                let target = b.map(|e| c.act(g, e));
                let Some(opts) = arms.get(&target) else {
                    continue;
                };
                for &(flank, y) in opts {
                    let excess = x + y - j;
                    if excess <= 0 {
                        continue;
                    }
                    let r = c.mirror(c.act(c.inv[g], flank));
                    let k = [l, u, v, r];
                    let label = c.norm(k).min(c.norm(mirror(c, k)));
                    let value = self.delta.entry(label).or_default();
                    *value = (*value).max(excess);
                }
            }
        }
        assert_eq!(self.delta.len(), 28_448);
    }
    fn paths(&mut self, c: &Charts) {
        // Put every successor in every placement minimizing its first
        // record. The two directions already occur in the A table.
        for (&[u, v], &amount) in &self.a {
            assert_eq!(u, c.norm([u])[0]);
            positive(&mut self.first, u, amount);
            for &g in &c.heads[u[1] as usize] {
                if c.act(g, u) == u {
                    self.successors
                        .entry(u)
                        .or_default()
                        .push((c.act(g, v), amount));
                }
            }
        }
        for list in self.successors.values_mut() {
            list.sort_unstable();
            list.dedup();
        }
    }
    fn step(&self, c: &Charts, s: &Sides, [u, v]: Step) -> i64 {
        if let Some(&price) = self.a.get(&c.norm([u, v])) {
            return price;
        }
        let first = c.norm([v])[0];
        let inverse = c.norm([c.rev(u)])[0];
        let half = |r| (1 + self.first.get(&r).copied().unwrap_or(0)) / 2;
        let mut demand = half(first).max(half(inverse));
        if let Some(start) = self.successors.get(&first) {
            let &g = c.heads[v[1] as usize]
                .iter()
                .find(|&&g| c.act(g, v) == first)
                .unwrap();
            let end = c.act(g, u);
            for &(w, price) in start {
                if let Some(&last) = self.a.get(&c.norm([w, end])) {
                    demand = demand.max(price + last + lookup(&s.f, c, [w, end, first]));
                }
            }
        }
        -demand
    }
    fn alpha(&self, c: &Charts, s: &Sides, fit: &Windows, k: Corner, tag: i32) -> i64 {
        let [_, u, v, _] = k;
        assert!(fit.step(u, v));
        let base = self.step(c, s, [u, v]);
        let direct = c.norm(k);
        let delta = self
            .delta
            .get(&direct.min(c.norm(mirror(c, k))))
            .copied()
            .unwrap_or(0);
        let adj = if tag < 0 {
            -lookup(&self.y, c, [u, v])
        } else {
            self.h.get(&(tag, direct)).copied().unwrap_or(0)
        };
        base - delta + adj
    }
    fn charges(
        &self,
        c: &Charts,
        s: &Sides,
        fit: &Windows,
        record: &[Record],
        prev: &[usize],
        next: &[usize],
        tag: &[i32],
    ) -> Vec<i64> {
        let chunks = jobs(record.len(), 8192, |part| {
            part.map(|i| {
                let u = exchange(record[i]);
                if u[0] == BL {
                    return 0;
                }
                let j = next[i];
                self.alpha(
                    c,
                    s,
                    fit,
                    [record[prev[i]], u, record[j], record[next[j]]],
                    tag[i],
                )
            })
            .collect::<Vec<_>>()
        });
        chunks.into_iter().flatten().collect()
    }
}

pub fn read(c: &Charts, l: &Low, h: &High, fit: &Windows) -> (Sides, Vec<i64>, Vec<i64>) {
    let (mut a, s) = load(c);
    a.deductions(c, &s);
    a.paths(c);
    let low = a.charges(c, &s, fit, &l.record, &l.prev, &l.next, &l.tag);
    let high = a.charges(c, &s, fit, &h.record, &h.prev, &h.next, &h.tag);
    println!(
        "Native corner ledgers {} low {} high positive arm deductions {}",
        low.len(),
        high.len(),
        a.delta.len()
    );
    (s, low, high)
}

impl Sides {
    fn end(&self, c: &Charts, key: Triple) -> i64 {
        self.p
            .get(&c.norm(key))
            .copied()
            .unwrap_or_else(|| -self.lambda.get(&c.norm([key[0]])[0]).copied().unwrap_or(0))
    }
    fn amount(&self, c: &Charts, j: Join) -> i64 {
        let [u, v, w, l, b] = j;
        if u[0] == BL {
            return lookup(&self.z, c, [u, v, w]);
        }
        lookup(&self.f, c, [u, v, w])
            + lookup(&self.arm, c, [u, v, w, l])
            + lookup(&self.arm, c, [c.rev(u), c.rev(w), c.rev(v), c.mirror(b)])
    }
    // Return twice the actual side price. At a marked opposite side
    // W cancels entirely and only the two ends and the opposite root enter.
    pub fn twice(&self, c: &Charts, key: Join, a: i32, b: i32) -> i64 {
        let [u, v, w, left, right] = key;
        let other = opposite(key);
        let ends = self.end(c, [exchange(u), left, v]) + self.end(c, [u, exchange(w), right]);
        let opposite_price = self.amount(c, other);
        if other[0][0] == BL {
            let add = if a >= 0 && b >= 0 {
                lookup(&self.supplement, c, [other[0], other[1], other[2]])
            } else {
                0
            };
            return 2 * (ends - opposite_price - add);
        }
        let pi = if a >= 0 && b >= 0 {
            self.pi.get(&(a, b, c.norm(key))).copied().unwrap_or(0)
        } else {
            0
        };
        ends + self.amount(c, key) - opposite_price - 2 * pi
    }
}
