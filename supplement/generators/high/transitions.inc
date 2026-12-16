type Role = (u32, u8);
struct Arm {
    radial: Link,
    edge: u32,
    corner: u32,
    after: bool,
    single: I,
    isolate: I,
    middle: Vec<(Role, I, I, u32, u32)>,
}
type Extra = u32;
struct Stage {
    trade: HashMap<(usize, usize), u32>,
    over: Vec<(usize, usize, I, u32)>,
    issue: Vec<usize>,
    extra: HashMap<(usize, usize), Extra>,
    owned: Vec<u32>,
    mark: bool,
    s: Vec<(usize, usize, I)>,
    l: Vec<I>,
    r: Vec<I>,
}
impl Plan {
    fn residual(&self, z: i32) -> I {
        -2 * self.old(z) + self.old[z.unsigned_abs() as usize][2]
    }

    // When left, take the slot in the first radial position of the face.
    // The next slot around the same face is the previous contact in its
    // transported local order. The convention at right is reversed.
    fn arm(&self, rate: I, a: &Atlas, radial: Link, left: bool, mark: bool, price: I) -> Arm {
        let t = radial.to;
        let slot = a.slots[t as usize];
        let after = left == (radial.g < 48);
        let edge = if after { slot.prev } else { slot.next };
        let corner = if after { edge } else { t };
        assert_eq!(mark, a.slots[corner as usize].e[2] == BL);
        let x = self.x[corner as usize];
        let isolate = (x.max(0) + 1) / 2;
        let mut middle = vec![];
        let single = if mark {
            let mut bound = 547 + isolate;
            for &b in &self.adj[edge as usize] {
                if b.to >= NS {
                    continue;
                }
                let at_b = if after == (b.g >= 48) {
                    b.to
                } else {
                    a.slots[b.to as usize].prev
                };
                assert_eq!(a.slots[at_b as usize].e[2], BL);
                let y = self.shift(if after { b.z } else { -b.z });
                let g = a.ch.comp[radial.g as usize][b.g as usize];
                let r = self.residual(if left { radial.z } else { -radial.z })
                    + self.residual(if after { b.z } else { -b.z });
                let f = 2 * (self.raw_id[b.z.unsigned_abs() as usize] / 2)
                    + u32::from((b.to, a.ch.inv[b.g as usize]) > (edge, b.g));
                middle.push(((at_b, g), x + y, r, b.to, f));
                bound = bound
                    .max(547 + (x + y + self.x[at_b as usize] + 1).div_euclid(2).max(0) + rate);
            }
            bound.min(price + rate)
        } else {
            price.min(103 + isolate)
        };
        Arm {
            radial,
            edge,
            after,
            corner,
            single,
            isolate,
            middle,
        }
    }
    fn x_arm(&self, s: &Arm, z: i32) -> I {
        if s.after {
            self.corner(s.corner, z, 0)
        } else {
            self.corner(s.corner, 0, z)
        }
    }
    fn check_ring(&self, rate: I, a: &Atlas, job: &Test) -> Vec<Stage> {
        let n = job.prices.len();
        let mut transitions = vec![];

        for i in 0..n {
            let id = job.start + i;
            let mark = a.slots[id].e[2] == BL;
            let price = job.prices[i];
            let special = mark && job.id == 199323;
            let ports = |j: usize, left: bool| {
                self.adj[j]
                    .iter()
                    .filter(|l| l.to < NS)
                    .map(|&l| self.arm(rate, a, l, left, mark, price))
                    .collect::<Vec<_>>()
            };
            let left = ports(id, true);
            let right = ports(job.start + (i + 1) % n, false);

            // Index 0 means the non-low case. With both states non-low the
            // face has either no low vertex, or one opposite low corner.
            let mut over = vec![];
            let mut issue = vec![];
            let mut extra = HashMap::new();
            let mut step = vec![(0usize, 0usize, if mark { 547 + rate } else { 103 })];
            for (j, l) in left.iter().enumerate() {
                step.push((j + 1, 0, l.single));
            }
            for (k, r) in right.iter().enumerate() {
                step.push((0, k + 1, r.single));
            }
            if !mark {
                issue.push(NONE);
                for l in left.iter().chain(&right) {
                    let j = l.radial.to;
                    issue.push(if self.z[j as usize] {
                        NONE
                    } else {
                        Z0 + 2 * j as usize + usize::from(!l.after)
                    });
                }
                let zid = |l: &Arm| 210000000 + 2 * l.radial.to + u32::from(!l.after);
                for (j, l) in left.iter().enumerate() {
                    let id = 390000000 + zid(l);
                    if a.goal.di.contains(&id) {
                        over.push((j + 1, 0, l.single, id));
                    }
                }
                for (k, r) in right.iter().enumerate() {
                    let id = 390000000 + zid(r);
                    if a.goal.di.contains(&id) {
                        over.push((0, k + 1, r.single, id));
                    }
                }
                for (j, l) in left.iter().enumerate() {
                    if self.z[l.radial.to as usize] {
                        extra.insert((j + 1, 0), zid(l));
                    }
                }
                for (k, r) in right.iter().enumerate() {
                    if self.z[r.radial.to as usize] {
                        extra.insert((0, k + 1), zid(r));
                    }
                }
                let mut ends = HashMap::new();
                for (k, r) in right.iter().enumerate() {
                    assert!(ends.insert((r.edge, r.radial.g), k).is_none());
                }
                for (j, l) in left.iter().enumerate() {
                    for &e in &self.adj[l.edge as usize] {
                        let g = a.ch.comp[l.radial.g as usize][e.g as usize];
                        let Some(&k) = ends.get(&(e.to, g)) else {
                            continue;
                        };
                        let r = &right[k];
                        let z = if l.after { e.z } else { -e.z };
                        let slack = -self.old(l.radial.z) - self.old(-r.radial.z) - self.old(z);
                        assert!(slack >= 0);
                        let bill = self.x_arm(l, z) + self.x_arm(r, z) + self.shift(z);
                        let duty = price.min(103 + bill - slack / U).max(-30000000);
                        let t = self.raw_id[z.unsigned_abs() as usize] as usize;
                        let id = (t & !1) + usize::from(z < 0 && t % 2 == 0);
                        if let Some(&v) = a.goal.p.get(&id) {
                            let expense = (bill + 103).max(v) - slack / U;
                            assert!(
                                expense <= duty + 1,
                                "T target {id} bill {bill} price {price} duty {duty} exp {expense} key {v}"
                            );
                            over.push((j + 1, k + 1, expense, 400000000 + id as u32));
                        }
                        if self.z[l.radial.to as usize] && self.z[r.radial.to as usize] {
                            let ck = [l.edge, r.edge, e.g as u32, u32::from(l.after)];
                            extra.insert((j + 1, k + 1), self.u[&ck]);
                            issue.push(NONE);
                        } else {
                            let t = self.raw_id[z.unsigned_abs() as usize] as usize;
                            issue.push((t & !1) + usize::from(z < 0 && t % 2 == 0));
                        }
                        step.push((j + 1, k + 1, duty));
                    }
                }
            } else {
                let outward = |l: &Arm| x(a.ch.act(a.slots[l.edge as usize].e, l.radial.g));
                if special {
                    let mut pairs = 0;
                    for (j, l) in left.iter().enumerate() {
                        for (k, r) in right.iter().enumerate() {
                            let key = high_key(&a.ch, outward(r), outward(l));
                            let mut cost = 547;
                            if a.high.contains(&key) {
                                let same = [1, 4].iter().any(|&s| {
                                    key == high_key(
                                        &a.ch,
                                        a.slots[job.start + s].e,
                                        a.slots[job.start + (s + 1) % n].e,
                                    )
                                });
                                let off = if i == 4 && !same { 1300000 } else { 0 };
                                cost += (l.isolate + r.isolate - off).max(0);
                                pairs += 1;
                            }
                            step.push((j + 1, k + 1, cost));
                        }
                    }
                    if rate == 0 {
                        println!(
                            "projected mark {i} pairs {} high {pairs}",
                            left.len() * right.len()
                        );
                    }
                }
                // A high opposite the distinguished mark must give a compatible
                // pair of consecutive rays. Test each receiving chart directly.
                if !special {
                    let mut by = HashMap::<E, Vec<usize>>::new();
                    for (k, r) in right.iter().enumerate() {
                        by.entry(outward(r)).or_default().push(k);
                    }
                    let mut count = 0usize;
                    for (j, l) in left.iter().enumerate() {
                        if let Some(keys) = a.recipient.get(&outward(l)) {
                            for key in keys {
                                for &k in by.get(key).into_iter().flatten() {
                                    let duty = 547 + l.isolate + right[k].isolate + 1300000;
                                    assert!(duty <= price);
                                    count += 1;
                                    step.push((j + 1, k + 1, duty));
                                }
                            }
                        }
                    }
                    if count > 0 && rate == 0 {
                        println!("possible opposite donor {} mark {i} pairs {count}", job.id);
                    }
                }
                let mut other = HashMap::<Role, Vec<(usize, I, I, u32, u32)>>::new();
                for (k, r) in right.iter().enumerate() {
                    for &(key, val, cost, site, p) in &r.middle {
                        other.entry(key).or_default().push((k, val, cost, site, p));
                    }
                }
                let mut hit = vec![];
                let mut gain = vec![i64::MIN; right.len()];
                for (j, l) in left.iter().enumerate() {
                    for &(key, c1, r1, sl, pl) in &l.middle {
                        if let Some(tail) = other.get(&key) {
                            for &(k, c2, r2, sr, pr) in tail {
                                let y = c1 + c2 + self.x[key.0 as usize];
                                let s = r1 + r2;
                                assert!(s >= 0);
                                let paid = price.min(547 + y - s / (2 * U)) + rate;
                                assert!(sl != sr && (sl == key.0 || sr == key.0));
                                let codes = if sl == key.0 {
                                    [key.0, pl, pr]
                                } else {
                                    [key.0, pr, pl]
                                };
                                if let Some(&(ix, saved)) = a.goal.w.get(&codes) {
                                    let exp = 547 + y - s / (2 * U) + rate + saved;
                                    assert!(
                                        exp <= price + rate + 1,
                                        "W {ix} at H{} amt {exp} capacity {} saved{saved}",
                                        job.id,
                                        price + rate
                                    );
                                    over.push((j + 1, k + 1, exp, ix));
                                }
                                if (special || paid > 547 + l.isolate + right[k].isolate)
                                    && paid > gain[k]
                                {
                                    if gain[k] == I::MIN {
                                        hit.push(k);
                                    }
                                    gain[k] = paid;
                                }
                            }
                        }
                    }
                    for k in hit.drain(..) {
                        step.push((j + 1, k + 1, gain[k]));
                        gain[k] = I::MIN;
                    }
                }
            }
            let c = |s: &[Arm]| {
                std::iter::once(0)
                    .chain(s.iter().map(|v| v.isolate))
                    .collect::<Vec<_>>()
            };

            if !mark {
                assert_eq!(issue.len(), step.len());
            }
            if over.iter().any(|&(_, _, _, k)| k < 600000000) {
                let q = high_key(&a.ch, a.slots[id].e, a.slots[job.start + (i + 1) % n].e);
                assert!(
                    a.goal.target.contains(&q),
                    "key missing H{} i{i} {:?}",
                    job.id,
                    over
                );
            }
            let mut trade = HashMap::new();
            if !mark {
                for (side, arms) in [(&left), (&right)].into_iter().enumerate() {
                    for (j, l) in arms.iter().enumerate() {
                        let q = (job.id, i, side, l.radial.to as usize, l.radial.g as usize);
                        if let Some(&key) = a.goal.trade.get(&q) {
                            let at = if side == 0 { (j + 1, 0) } else { (0, j + 1) };
                            assert!(over.iter().any(|r| (r.0, r.1) == at && r.3 >= 600000000));
                            assert!(trade.insert(at, key).is_none());
                        }
                    }
                }
            }
            transitions.push(Stage {
                trade,
                over,
                issue,
                extra,
                owned: std::iter::once(0)
                    .chain(left.iter().map(|z| {
                        if a.slots_on[z.radial.to as usize] {
                            z.radial.to + 1
                        } else {
                            0
                        }
                    }))
                    .collect(),
                mark: mark && !special,
                s: step,
                l: c(&left),
                r: c(&right),
            });
        }
        transitions
    }
}
