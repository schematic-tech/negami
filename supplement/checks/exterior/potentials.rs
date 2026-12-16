//! Signed potentials for every exterior exposure. The shared routines recover
//! owner scores, side charges and the physical windows in directed frames.
#![allow(dead_code)]
include!("../../cross/all-gains/core.rs");
include!("../../cross/all-gains/catalog.rs");
include!("../../cross/all-gains/tjoin.rs");
include!("../../cross/all-gains/marks.rs");

use std::collections::BTreeMap as Tree;
type Z = i128;
type Name = [usize; 3];
type Site = (usize, usize); // low slot and 0 before or 1 after
const UNIT: Z = 179_625_600_000;
const SCALE: Z = UNIT / U as Z;
const DEFAULT: Name = [0; 3];

struct Fees {
    fallback: Vec<Z>,
    named: Tree<Name, Tree<Site, Z>>,
}
impl Fees {
    fn read(file: &Path) -> Self {
        let mut fallback = vec![0; 2 * LOW];
        let mut named = Tree::<Name, Tree<Site, Z>>::new();
        let mut n = 0;
        for row in read_to_string(file).unwrap().lines() {
            let mut a = row.split_ascii_whitespace();
            let [s, b, i, p, q] = arr(|_| a.next().unwrap().parse::<usize>().unwrap());
            let cost = a.next().unwrap().parse::<Z>().unwrap();
            assert!(a.next().is_none() && s < LOW && b < 2 && cost.abs() < UNIT * 100_000_000);
            let name = [i, p, q];
            if name == DEFAULT {
                assert!(cost > 0);
                assert_eq!(std::mem::replace(&mut fallback[2 * s + b], cost), 0);
            } else {
                assert!(
                    named
                        .entry(name)
                        .or_default()
                        .insert((s, b), cost)
                        .is_none()
                );
            }
            n += 1;
        }
        let budget = fallback
            .chunks_exact(2)
            .map(|p| p[0] + p[1])
            .collect::<Vec<_>>();
        let live = budget.iter().filter(|&&v| v != 0).count();
        println!("Fee rows {n}, names {}, slots {live}", named.len());
        assert_eq!((n, named.len(), live), (374, 291, 64));
        let double = named.values().filter(|v| v.len() == 2).count();
        assert_eq!(
            (fallback.iter().filter(|&&z| z > 0).count(), double),
            (65, 18)
        );
        for row in named.values() {
            assert!((1..=2).contains(&row.len()));
            for (&(i, b), &c) in row {
                assert_ne!(fallback[2 * i + b], c);
            }
        }
        Self { fallback, named }
    }

    fn initial(&self, (i, b): Site) -> Z {
        -self.fallback[2 * i + b]
    }

    // Both exposed positions occur, including any unmodified one.
    // The resource and fee numerators here have denominator Lambda.
    fn constraint(&self, f: &Face, resource: Z) -> Option<Constraint> {
        assert!(resource >= 0);
        let [s, t] = f.sites;
        let cost = |a| {
            self.named[&f.name]
                .get(&a)
                .copied()
                .unwrap_or(-self.initial(a))
        };
        let rhs = -resource - cost(s) - cost(t);
        // A dropped row already holds at the two initial lower bounds.
        (rhs > self.initial(s) + self.initial(t)).then_some(Constraint { s, t, rhs })
    }
}
#[derive(Copy, Clone)]
struct Constraint {
    s: Site,
    t: Site,
    rhs: Z,
}

fn flip((i, b): Site) -> Site {
    (i, 1 - b)
}

// Find x(a)=-x(flip(a)) with x(a) >= -f(a) and x(s)+x(t) >= rhs.
// Raising lower bounds is just a search. Test the resulting witness directly.
fn certify(fees: &Fees, rows: &[Constraint]) -> bool {
    let mut lo = Tree::new();
    for r in rows {
        for s in [r.s, r.t, flip(r.s), flip(r.t)] {
            lo.insert(s, fees.initial(s));
        }
    }
    // In a feasible system no positive cycle exists. The initial values
    // already account for the source edges, so simple paths suffice.
    for _ in 0..=lo.len() {
        let mut changed = false;
        for r in rows {
            for (s, t) in [(r.s, r.t), (r.t, r.s)] {
                let bound = r.rhs + lo[&flip(t)];
                if bound > lo[&s] {
                    if bound + lo[&flip(s)] > 0 {
                        return false;
                    }
                    lo.insert(s, bound);
                    changed = true;
                }
            }
        }
        if !changed {
            let twice = |s| lo[&s] - lo[&flip(s)];
            for &s in lo.keys() {
                assert!(twice(s) >= 2 * fees.initial(s));
                assert_eq!(twice(s) + twice(flip(s)), 0);
            }
            for r in rows {
                assert!(twice(r.s) + twice(r.t) >= 2 * r.rhs)
            }
            return true;
        }
    }
    panic!("search did not converge")
}

// All faces in a common chart start at the exterior step.
// The two low turns follow it in the order of this triangle.
#[derive(Clone, Copy)]
struct Trio {
    key: K,
    first: Shape,
    second: Shape,
}
impl Trio {
    fn slack(&self, o: &Geo, q: &Tables, left: R, right: R, tag: i32) -> Option<V> {
        let [u, v, w] = self.key;
        let [a, b, c] = [[u, v, w], [v, w, u], [w, u, v]].map(|k| Root::new(o, q, k));
        let y = b.term(o, q, self.first);
        let z = c.term(o, q, self.second);
        let fixed = 12 * (T - a.root - b.root - c.root)
            + y.weight
            + z.weight
            + c.credit(o, q, z.incoming, y.outgoing)
                .expect("eligible internal contact");
        let x = a.term(o, q, Shape::new(o, q, [u, v, left, right], tag));
        let amount = fixed
            + x.weight
            + a.credit(o, q, x.incoming, z.outgoing)?
            + b.credit(o, q, y.incoming, x.outgoing)?;
        assert!(amount >= 0);
        Some(amount)
    }
}
#[derive(Clone, Copy)]
struct Face {
    name: Name,
    sites: [Site; 2],
    step: S,
    tri: Option<Trio>,
    raw: [V; 2], // marked excess plus the two internal halves, per status
    pay: V,      // ordinary paid amount e3 or omega
    ghost: V,    // general floor for a cold turn
}
struct Domain<'a> {
    o: &'a Geo,
    q: &'a Tables,
    l: &'a Low,
    exact: Vec<u8>,
    generic: Vec<u8>,
    marked: Map<S, [V; 2]>,
}
impl<'a> Domain<'a> {
    fn new(d: &Path, o: &'a Geo, q: &'a Tables, l: &'a Low) -> Self {
        let mut marked = Map::new();
        for name in ["ex140.txt", "outside-active.txt"] {
            for row in rows(d, name) {
                let (score, t, z) = decode(&row);
                let slots = o.slots(&z);
                let r = if name == "ex140.txt" {
                    (score / slots.len() as V / U - 39_000_000).min(BETA)
                } else {
                    BETA
                };
                assert!(r >= 0);
                for i in 0..slots.len() {
                    let [u, v, ..] = view(&slots, i);
                    if u[0] != BL {
                        continue;
                    }
                    for k in [[u, v], o.mirror_s([u, v])] {
                        let j = usize::from(t >= 0);
                        let a = marked.entry(o.dir(k)).or_insert([BETA, EMPTY]);
                        a[j] = a[j].min(r);
                    }
                }
            }
        }
        Self {
            o,
            q,
            l,
            marked,
            exact: binary(d, "e3exact.bin", 8 * (RAW + 1)),
            generic: binary(d, "e3ghost.bin", 8 * (RAW + 1)),
        }
    }

    fn face(&self, name: Name, records: &Tree<Site, Z>) -> Face {
        let (o, l, q) = (self.o, self.l, self.q);
        let [i, p, z] = name;
        if i == 0 {
            assert!(z == 0 && p / 2 > 0 && p / 2 <= RAW);
            let k = p / 2;
            let side = p % 2;
            let [s, t, flags] = l.raw(k);
            let g = flags / 8;
            let other = side ^ usize::from(g < 48);
            let aa = (l.exposed(s, side), side);
            let bb = (l.exposed(t, other), other);
            assert!(records.keys().all(|&a| a == aa || a == bb));
            assert_eq!(flags & (2 >> side), 0);
            assert_eq!(flags & 4, 0, "named triangle with fixed direct reversal");
            assert!(l.valid(k));
            let at = |ss, bit, f| {
                let n = l.at_turn(ss, bit);
                Shape::new(o, q, l.view(n), l.tag(n)).mapped(o, f)
            };
            let a = at(s, side, 0);
            let b = at(t, other, g);
            let (key, first, second) = if side == 0 {
                ([l.e(aa.0), o.act(g, x(l.e(bb.0))), x(l.e(s))], b, a)
            } else {
                ([o.act(g, l.e(bb.0)), x(l.e(aa.0)), l.e(s)], a, b)
            };
            assert!(o.face(key));
            let pay = i32_at(&self.exact, p);
            let ghost = i32_at(&self.generic, p);
            assert!(pay >= 0 && ghost >= 0 && pay <= BETA + ghost);
            Face {
                name,
                sites: [aa, bb],
                step: [key[0], key[1]],
                tri: Some(Trio { key, first, second }),
                raw: [0; 2],
                pay,
                ghost,
            }
        } else {
            let arm = |c: usize, k| {
                let [u, v, h] = l.raw(c / 2);
                let f = h / 8;
                let (s, t, g) = if c % 2 == 0 {
                    (u, v, f)
                } else {
                    (v, u, o.inverse(f))
                };
                assert!(l.valid(c / 2) && s == if k == 0 { i } else { l.next(i) });
                let bit = k ^ usize::from(g < 48);
                let r = l.exposed(t, bit);
                assert!(l.marked(l.at_turn(t, bit)));
                ((r, bit), o.act(g, l.e(r)), usize::from(l.tag(t) >= 0))
            };
            let (aa, u, ht) = arm(p, 0);
            let (bb, v, hs) = arm(z, 1);
            assert!(l.marked(i) && records.keys().all(|&a| a == aa || a == bb));
            let step = [v, x(u)];
            let cycle = marked_cycle(o, q, [x(u), x(l.e(i)), l.e(l.next(i)), v]);
            let grants = (l.grant(p / 2) + l.grant(z / 2)) / 2;
            let raw: [V; 2] =
                arr(|j| slack(&cycle, [ht, usize::from(l.tag(i) >= 0), hs, j]).max(0) + grants);
            let rate = self
                .marked
                .get(&o.dir(step))
                .copied()
                .unwrap_or([BETA, EMPTY]);
            let pay = (0..2)
                .filter(|&j| rate[j] != EMPTY)
                .map(|j| raw[j] / U + rate[j])
                .min()
                .unwrap()
                .min(MAX32);
            assert!(pay >= 0);
            Face {
                name,
                sites: [aa, bb],
                step,
                tri: None,
                raw,
                pay,
                ghost: raw[0] / U,
            }
        }
    }
}

fn unregistered(t: &Domain, fees: &Fees, faces: &[Face]) {
    let mut debt = vec![];
    let mut hits = 0;
    for f in faces {
        let mut d = Z::from(f.ghost + BETA - f.pay) * UNIT;
        let [u, v] = f.step;
        let distinguished = [x(u), v].iter().any(|&r| {
            (0..96).any(|h| {
                let e = t.o.act(h, r);
                [783, 733]
                    .iter()
                    .any(|&a| e == [a, 473, 219, 582, 814, 897])
            })
        });
        if distinguished {
            d += 17_000_000 * UNIT;
            hits += 1;
        }
        if let Some(e) = fees.constraint(f, d) {
            debt.push(e);
        }
    }
    println!("Named turns incident with a distinguished slot: {hits}");
    assert!(certify(fees, &debt));
    println!("Omitted declarations: {} constraints", debt.len());
}

fn registered(t: &Domain, fees: &Fees, faces: &[Face], work: &Path) {
    let o = t.o;
    let mut index = Map::<S, Vec<(usize, usize)>>::new();
    for (j, f) in faces.iter().enumerate() {
        for h in 0..96 {
            let k = if h < 48 { f.step } else { o.mirror_s(f.step) };
            index
                .entry(k.map(|e| o.tr(e, h % 48)))
                .or_default()
                .push((j, o.inverse(h)));
        }
    }
    let mut active = Map::new();
    for row in rows(&work.join("d"), "active") {
        let key = row[2..]
            .iter()
            .map(|&v| W::try_from(v).unwrap())
            .collect::<Vec<_>>();
        assert!(
            active
                .insert(key, (row[1], i32::try_from(row[0]).unwrap()))
                .is_none()
        );
    }
    assert_eq!(active.len(), 176942);
    println!("Registered step keys {}", index.len());
    let mut counts = [0u64; 9];
    let mut debt = Vec::new();
    for row in rows(&work.join("one"), "register") {
        counts[0] += 1;
        let z = row[1..]
            .iter()
            .map(|&v| W::try_from(v).unwrap())
            .collect::<Vec<_>>();
        let slots = o.slots(&z);
        let n = slots.len();
        let key = |i| [x(slots[i]), slots[(i + 1) % n]];
        if !(0..n).any(|i| index.contains_key(&key(i))) {
            continue;
        }
        counts[1] += 1;
        let tag = active.get(&z).map_or(-1, |&(initial, tag)| {
            assert_eq!(initial, row[0]);
            tag
        });
        let score = adjusted_score(o, t.q, &slots, tag, row[0]);
        if score < 39_000_000 * U * n as V {
            continue;
        }
        counts[2] += 1;
        let alpha = if score < 55_000_000 * U * n as V {
            score / n as V - 39_000_000 * U
        } else {
            BETA * U
        };
        assert!(alpha >= 0);
        debt.clear();
        for i in 0..n {
            let Some(hits) = index.get(&key(i)) else {
                continue;
            };
            counts[3] += 1;
            for &(j, h) in hits {
                counts[4] += 1;
                let f = &faces[j];
                let raw = if let Some(tr) = f.tri {
                    counts[5] += 1;
                    let [u, v, left, right] = o.act_view(h, view(&slots, i));
                    assert_eq!([u, v], f.step);
                    let Some(sl) = tr.slack(o, t.q, left, right, tag) else {
                        continue;
                    };
                    counts[6] += 1;
                    sl
                } else {
                    f.raw[usize::from(tag >= 0)]
                };
                // Only the unused ordinary face amount may fund this fee.
                let resource = Z::from(alpha + raw - U * f.pay).max(0) * SCALE;
                debt.extend(fees.constraint(f, resource));
            }
        }
        if !debt.is_empty() {
            counts[7] += 1;
            counts[8] += debt.len() as u64;
            assert!(certify(fees, &debt));
        }
    }
    assert_eq!(
        counts,
        [
            15_655_409, 116553, 103574, 109161, 162674, 161326, 128568, 7807, 9661
        ]
    );
    println!("Register, touched, exterior {:?}", &counts[..3]);
    println!(
        "Matched turns, placements, exact triangle trials, retained {:?}",
        &counts[3..7]
    );
    println!("Registered systems and constraints {:?}", &counts[7..]);
}

fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    assert_eq!(args.len(), 2, "potentials WORK");
    let work = Path::new(&args[1]);
    let d = &work.join("d");
    let fees = Fees::read(&d.join("angle.fees"));
    let o = &Geo::new(&work.join("base/language-tables"));
    let mut prices = Tables::read(o, d);
    prices.arms(o);
    prices.patha(o);
    prices.pathb(o);
    let l = &Low::new(d, o);
    let t = Domain::new(d, o, &prices, l);
    let faces = fees
        .named
        .iter()
        .map(|(&name, v)| t.face(name, v))
        .collect::<Vec<_>>();
    let pairs = faces.iter().filter(|f| f.tri.is_some()).count();
    let repeated = faces.iter().filter(|f| f.sites[0] == f.sites[1]).count();
    println!(
        "Valid triangles {pairs}, marked names {}, repeated exposures {repeated}",
        faces.len() - pairs
    );
    assert_eq!((pairs, faces.len() - pairs, repeated), (277, 14, 0));
    assert_eq!(
        fees.named
            .values()
            .flat_map(|v| v.values())
            .filter(|&&x| x == 0)
            .count(),
        141
    );
    unregistered(&t, &fees, &faces);
    registered(&t, &fees, &faces, work);
    println!("Exterior potentials PASS");
}
