#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Flank {
    l: R,
    r: R,
    t: i32,
    charge: V,
}
struct Faces {
    partners: Map<S, Vec<R>>,
    windows: Map<S, Vec<Flank>>,
    preceding: Map<R, Vec<R>>,
}
impl Faces {
    // A full flank choice includes its tag and both outer records.
    // Store both senses, retaining every image at a shared direct step.
    fn new(o: &Geo, q: &Tables, z: &Owners) -> Self {
        let mut partners = Map::new();
        let mut windows = Map::new();
        let mut preceding = Map::new();
        for &[e, l, r] in q.p.keys() {
            let s = [e, l];
            let row = partners.entry(o.dir(s)).or_insert_with(Vec::new);
            for g in readings(o, s) {
                row.push(o.tr(r, g))
            }
        }
        for &(k, t) in &z.corners {
            let [u, v, l, r] = k;
            let s = [u, v];
            let row = windows.entry(o.dir(s)).or_insert_with(Vec::new);
            let charge = val(&q.h, (k, t)) - val(&q.delta, k);
            for g in readings(o, s) {
                row.push(Flank {
                    l: o.tr(l, g),
                    r: o.tr(r, g),
                    t,
                    charge,
                })
            }
        }
        for &[u, v] in windows.keys() {
            let row = preceding.entry(o.rec(v)).or_insert_with(Vec::new);
            for g in readings(o, [v]) {
                row.push(o.tr(u, g))
            }
        }
        clean(&mut partners);
        clean(&mut windows);
        clean(&mut preceding);
        println!(
            "Triangle keys for partners, steps and predecessors {} {} {}",
            partners.len(),
            windows.len(),
            preceding.len()
        );
        Self {
            partners,
            windows,
            preceding,
        }
    }
    fn options(&self, o: &Geo, s: S) -> Vec<Flank> {
        let (k, g, _) = o.align(s);
        let h = o.inv[g];
        self.windows
            .get(&k)
            .into_iter()
            .flatten()
            .map(|&p| Flank {
                l: o.tr(p.l, h),
                r: o.tr(p.r, h),
                ..p
            })
            .collect()
    }
    // One active end. Start with the unlisted bound and lower it for
    // every matching listed end. The same w is used at both contacts.
    fn ghost(&self, o: &Geo, q: &Tables, [u, v, w, l]: C) -> V {
        let mut credit = val(&q.lambda, o.rec(u)) - q.end(o, [x(u), l, v])
            + val(&q.f, o.dir([u, v, w]))
            + val(&q.arm, o.dir([u, v, w, l]));
        assert!(credit >= 0);
        if credit > 0 {
            let (key, g, _) = o.align([u, x(w)]);
            if let Some(partners) = self.partners.get(&key) {
                for &b in partners {
                    let b = o.tr(b, o.inv[g]);
                    if let Some(h) = q.beta(o, [u, v, w, l, b]) {
                        credit = credit.min(h);
                    }
                }
            }
        }
        if u[2] == BL { credit } else { credit / 2 }
    }
    // Two active ends. Discard a pair only if a required triangle
    // window fails. Test the vanishing V terms on an opposite mark.
    fn credit(&self, o: &Geo, q: &Tables, k: K, p: Flank, r: Flank) -> Option<V> {
        let [u, v, w] = k;
        let j = [u, v, w, p.l, r.r];
        let beta = q.beta(o, j)?;
        if u[2] == BL {
            let [a, b, c, l, f] = other(j);
            let z = val(&q.dz, o.dir([a, b, c]));
            assert_eq!(val(&q.v, o.dir([a, b, l])), 0);
            assert_eq!(val(&q.v, o.dir([o.rev(a), o.rev(c), o.i(f)])), 0);
            Some(beta + z)
        } else {
            let pi = val(&q.pi, (o.dir(j), p.t, r.t));
            Some(beta / 2 + pi)
        }
    }
    fn credits(&self, o: &Geo, q: &Tables, k: K, list: &[Flank], prev: &[Flank]) -> Vec<Option<V>> {
        let mut z = Vec::with_capacity(list.len() * prev.len());
        for &i in list {
            for &j in prev {
                z.push(self.credit(o, q, k, i, j))
            }
        }
        z
    }
    // An active turn adds H - delta plus its two arm terms.
    fn arm(&self, o: &Geo, q: &Tables, [u, v, w]: K, p: Flank) -> V {
        p.charge
            + val(&q.arm, o.dir([u, v, w, p.l]))
            + val(&q.arm, o.dir([o.rev(v), o.rev(u), o.rev(w), o.i(p.r)]))
    }
    // Begin with the sum of A+F. A cold corner contributes at most
    // J0-Y' beyond this base. Nonpositivity with all three J0 terms
    // is the first-table triangle comparison.
    fn pricing(&self, o: &Geo, q: &Tables, t: [K; 3]) -> (V, [V; 3]) {
        let base = t
            .into_iter()
            .map(|[u, v, w]| q.a_price(o, [u, v]) + val(&q.f, o.dir([u, v, w])))
            .sum::<V>();
        let jt = t.map(|k| val(&q.j, o.dir(k)));
        assert!(base + jt.iter().sum::<V>() <= 0);
        let cold = arr(|i| jt[i] - val(&q.y, o.dir([t[i][0], t[i][1]])));
        (base, cold)
    }
    // A nonpositive H cannot create demand with only one active corner.
    fn single(&self, o: &Geo, q: &Tables, keys: &[((C, i32), V)]) -> (u64, V) {
        let mut n = 0;
        let mut max = V::MIN;
        for &((k, t), h) in keys {
            let [u, v, l, r] = k;
            let p = Flank {
                l,
                r,
                t,
                charge: h - val(&q.delta, k),
            };
            for &[a, b] in &o.extension[v[5] as usize] {
                let w = [v[4], v[5], a, b, u[0], u[1]];
                assert!(o.consistent([w, u]) && o.consistent([v, w]));
                if !o.face([u, v, w]) {
                    continue;
                }
                n += 1;
                let (base, cold) = self.pricing(o, q, [[u, v, w], [v, w, u], [w, u, v]]);
                let mut final_cost = base + cold[1] + cold[2] + self.arm(o, q, [u, v, w], p);
                if final_cost > 0 {
                    let credit1 = self.ghost(o, q, [u, v, w, l]);
                    let credit2 = self.ghost(o, q, [o.rev(v), o.rev(u), o.rev(w), o.i(r)]);
                    final_cost -= credit1 + credit2;
                }
                assert!(
                    final_cost <= T,
                    "one active {final_cost}, {k:?}, {t}, {w:?}"
                );
                max = max.max(final_cost);
            }
        }
        (n, max)
    }
    // Fix a step (u,v) and align its active predecessor (w,u).
    // For two active corners the step (v,w) is cold. For three active
    // corners choose its full flanks as well. Index all pair credits
    // with the identical corner choice at each of its two contacts.
    fn multiple(&self, o: &Geo, q: &Tables, keys: &[S]) -> ([u64; 3], [V; 2]) {
        let mut counts = [0_u64; 3];
        let mut peak = [V::MIN; 2];
        for &[u, v] in keys {
            let ([h], g, _) = o.align([u]);
            let inv = o.inv[g];
            let Some(list) = self.preceding.get(&h) else {
                continue;
            };
            let p = &self.windows[&[u, v]];
            for &w in list {
                let w = o.tr(w, inv);
                assert!(o.consistent([v, w]) && o.consistent([w, u]));
                let k = [u, v, w];
                if !o.face(k) {
                    continue;
                }
                counts[0] += 1;
                let t = [k, [v, w, u], [w, u, v]];
                let (base, cold) = self.pricing(o, q, t);
                let prev = self.options(o, [w, u]);
                assert!(!prev.is_empty());
                let local = p.iter().map(|&j| self.arm(o, q, k, j)).collect::<Vec<_>>();
                let prev_cost = prev
                    .iter()
                    .map(|&j| self.arm(o, q, t[2], j))
                    .collect::<Vec<_>>();
                let rg = p
                    .iter()
                    .map(|p| self.ghost(o, q, [o.rev(v), o.rev(u), o.rev(w), o.i(p.r)]))
                    .collect::<Vec<_>>();
                let lg = prev
                    .iter()
                    .map(|p| self.ghost(o, q, [w, u, v, p.l]))
                    .collect::<Vec<_>>();
                let middle = self.credits(o, q, k, p, &prev);
                for (i, &a) in local.iter().enumerate() {
                    for (j, &b) in prev_cost.iter().enumerate() {
                        if let Some(c) = middle[i * prev.len() + j] {
                            counts[1] += 1;
                            let sum = base + cold[1] + a + b - c - rg[i] - lg[j];
                            assert!(
                                sum <= T,
                                "two active {sum} {k:?}, {:?}, {:?}",
                                p[i],
                                prev[j]
                            );
                            peak[0] = peak[0].max(sum);
                        }
                    }
                }
                // For all-active tests choose a cyclic minimum but keep
                // both senses. For two active steps retain every directed pair.
                let start = o.dir(t[0]);
                if start > o.dir(t[1]) || start > o.dir(t[2]) {
                    continue;
                }
                let next = self.options(o, [v, w]);
                if next.is_empty() {
                    continue;
                }
                let next_cost = next
                    .iter()
                    .map(|&j| self.arm(o, q, t[1], j))
                    .collect::<Vec<_>>();
                let ab = self.credits(o, q, t[1], &next, p);
                let bc = self.credits(o, q, t[2], &prev, &next);
                for (i, &a) in local.iter().enumerate() {
                    for (j, &b) in prev_cost.iter().enumerate() {
                        let Some(c) = middle[i * prev.len() + j] else {
                            continue;
                        };
                        let fixed = base + a + b - c;
                        for (r, &d) in next_cost.iter().enumerate() {
                            let Some(e) = ab[r * p.len() + i] else {
                                continue;
                            };
                            let Some(f) = bc[j * next.len() + r] else {
                                continue;
                            };
                            let sum = fixed + d - e - f;
                            counts[2] += 1;
                            assert!(
                                sum <= T,
                                "three active {sum} {k:?}, {:?}, {:?}, {:?}",
                                p[i],
                                prev[j],
                                next[r]
                            );
                            peak[1] = peak[1].max(sum);
                        }
                    }
                }
            }
        }
        (counts, peak)
    }

    fn run(&self, o: &Geo, q: &Tables, workers: usize) {
        let keys =
            q.h.iter()
                .filter(|(_, z)| **z > 0)
                .map(|(&k, &z)| (k, z))
                .collect::<Vec<_>>();
        let first = self.windows.keys().copied().collect::<Vec<_>>();
        std::thread::scope(|scope| {
            let single = keys
                .chunks(keys.len().div_ceil(workers))
                .map(|z| scope.spawn(move || self.single(o, q, z)))
                .collect::<Vec<_>>();
            let mut n = 0;
            let mut max = V::MIN;
            for task in single {
                let (a, b) = task.join().unwrap();
                n += a;
                max = max.max(b)
            }
            println!("One active directed tests {n} maximum {max}");
            let multiple = first
                .chunks(first.len().div_ceil(workers))
                .map(|z| scope.spawn(move || self.multiple(o, q, z)))
                .collect::<Vec<_>>();
            let mut h = [0_u64; 3];
            let mut peak = [V::MIN; 2];
            for task in multiple {
                let (a, b) = task.join().unwrap();
                h = arr(|i| h[i] + a[i]);
                peak = arr(|i| peak[i].max(b[i]));
            }
            println!("Rooted forms, two and three active tests {h:?}, maxima {peak:?}");
            assert_eq!(
                [max, peak[0], peak[1]],
                [45737095613, 45737095614, 45737095615]
            );
        });
    }
}
