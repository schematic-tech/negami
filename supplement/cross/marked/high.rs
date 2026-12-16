// A marked high price depends on the four literal steps and the four
// activity bits only. Maximize the two neighboring bills independently,
// and minimize the high payment at its own step and status.
impl Bounds {
    fn test_high(&mut self, d: &Globe, f: &Fit) {
        let mut prices = Map::<[E; 2], [W; 2]>::new();
        let a = txt("caps.txt");
        let b = txt("donor.txt");
        let mut donor = a.lines();
        let mut payments = b.lines();
        let mut n = [0; 3];
        let mut mh = W::MAX;
        for l in txt(HFILE).lines() {
            let a = nums(l);
            let raw = &a[5..];
            let t = self.active.get(raw).copied().unwrap_or(-1);
            assert_eq!(t, a[1]);
            assert_eq!(t >= 0, a[2] >= 0);
            let ring = d.ring(raw);
            for (i, &e) in ring.iter().enumerate() {
                let value = donor.next().unwrap().parse::<W>().unwrap();
                let v2 = payments.next().unwrap().parse::<W>().unwrap();
                if e[2] != BL {
                    continue;
                }
                n[if t < 0 {
                    0
                } else if t == 0 {
                    1
                } else {
                    2
                }] += 1;
                assert_eq!(value, v2);
                mh = mh.min(v2);
                let pair = [x(e), ring[(i + 1) % ring.len()]];
                assert!(f.ok(pair[0], pair[1]));
                if t >= 0 {
                    assert!(self.hot.edges.contains_key(&pair.map(|q| self.keys.at(q))));
                }
                for g in 0..96 {
                    let [u, v] = if g < 48 {
                        pair
                    } else {
                        [x(pair[1]), x(pair[0])]
                    };
                    let k = [d.chart(u, g), d.chart(v, g)];
                    let h = &mut prices.entry(k).or_insert([W::MAX; 2])[usize::from(t >= 0)];
                    *h = (*h).min(value);
                }
            }
        }
        assert!(donor.next().is_none() && payments.next().is_none());
        println!(
            "high cold/tag0/tag+ {:?} high literal keys={} least={}",
            n,
            prices.len(),
            mh
        );
        assert!(mh >= 9100000);
        let mut low = vec![];
        let mut prev = vec![];
        let mut next = vec![];
        let mut active = vec![];
        let mut count = [0; 3];
        for l in txt(BFILE).lines() {
            let a = nums(l);
            let raw = &a[5..];
            let t = self.active.get(raw).copied().unwrap_or(-1);
            assert_eq!(t, a[1]);
            assert_eq!(t >= 0, a[2] >= 0);
            let ring = d.ring(raw);
            let n = ring.len();
            let q = low.len();
            for (i, &e) in ring.iter().enumerate() {
                if e[2] == BL {
                    count[if t < 0 {
                        0
                    } else if t == 0 {
                        1
                    } else {
                        2
                    }] += 1;
                }
                prev.push(q + (i + n - 1) % n);
                next.push(q + (i + 1) % n);
                active.push(t >= 0);
                low.push(e);
            }
        }
        let xs: Vec<_> = txt(SLOTS).lines().map(|l| nums(l)[0]).collect();
        println!("low cold/tag0/tag+ {count:?}");
        let mut neighbors = Map::<E, Vec<usize>>::new();
        for (j, &e) in low.iter().enumerate() {
            if e[2] == BL || e[0] == BL {
                neighbors.entry(e).or_default().push(j);
            }
        }
        let mut pair = Map::new();
        for l in txt(PAIRS).lines() {
            let a = nums(l);
            let (i, j, g, p) = (a[0] as usize, a[1] as usize, a[2] as usize, a[3]);
            if low[i][2] != BL && low[i][0] != BL {
                continue;
            }
            insert(&mut pair, (i, j, g), p);
            insert(&mut pair, (j, i, d.inv[g]), if g < 48 { -p } else { p });
        }
        let mut full = 0usize;
        let mut visits = 0usize;
        let mut projected = 0usize;
        let mut cases = 0usize;
        let mut peak = (Z::MIN, [0; 3]);
        let mut rates = [W::MIN; 3];
        for (i, &e) in low.iter().enumerate() {
            if e[2] != BL {
                continue;
            }
            let k = next[i];
            let u = x(e);
            let v = low[k];
            assert!(f.ok(u, v));
            rates[0] = rates[0].max(xs[i]);
            let mut left = Map::<(E, bool), W>::new();
            let mut right = Map::<(E, bool), W>::new();
            let mut lens = [0usize; 2];
            for (idx, map) in [&mut left, &mut right].into_iter().enumerate() {
                let s = if idx == 0 { i } else { k };
                let sign = if idx == 0 { 1 } else { -1 };
                for g in 0..96 {
                    let back = d.inv[g];
                    let want = d.chart(x(low[s]), back);
                    for &j in neighbors.get(&want).into_iter().flatten() {
                        // On the other side of this strip, if triangular,
                        // check only the window at its third owner. Before
                        // s its step starts at the next opposite record in
                        // the common reading. After s it ends at the
                        // exchange of the previous opposite record.
                        if idx == 0 && low[s][0] != BL {
                            let h = if g < 48 { next[j] } else { prev[j] };
                            if !f.third(d.chart(low[h], g), x(low[prev[s]])) {
                                continue;
                            }
                        }
                        if idx == 1 && low[s][2] != BL {
                            let h = if g < 48 { prev[j] } else { next[j] };
                            if !f.third(low[next[s]], x(d.chart(low[h], g))) {
                                continue;
                            }
                        }
                        let opposite = if (idx == 0) == (g < 48) { prev[j] } else { j };
                        assert_eq!(low[opposite][2], BL);
                        let [a, b] = [x(low[opposite]), low[next[opposite]]];
                        let [a, b] = if g < 48 {
                            [d.chart(a, g), d.chart(b, g)]
                        } else {
                            [x(d.chart(b, g)), x(d.chart(a, g))]
                        };
                        assert!(f.ok(a, b));
                        if idx == 0 {
                            assert_eq!(b, u);
                        } else {
                            assert_eq!(a, v);
                        }
                        let extra = if idx == 0 { a } else { b };
                        let fee = pair.get(&(s, j, g)).copied().unwrap_or(0);
                        let cost = xs[opposite] + sign * fee;
                        let key = (extra, active[opposite]);
                        rates[1] = rates[1].max(cost);
                        rates[2] = rates[2].max(cost + xs[i]);
                        let tmp = map.entry(key).or_insert(W::MIN);
                        *tmp = (*tmp).max(cost);
                        lens[idx] += 1;
                        visits += 1;
                    }
                }
            }
            full += lens[0] * lens[1];
            projected += left.len() * right.len();
            for (&(w, a), &l) in &left {
                for (&(s, b), &r) in &right {
                    let Some(items) = prices.get(&[s, w]) else {
                        continue;
                    };
                    assert!(f.ok(s, w));
                    for (state, &cap) in items.iter().enumerate() {
                        if cap == W::MAX {
                            continue;
                        }
                        cases += 1;
                        let keys = [w, u, v, s].map(|e| {
                            if let Some(&id) = self.keys.ids.get(&e) {
                                return id;
                            }
                            // Keep all unstored words distinct, with their reflected mates.
                            let rev = d.rev(e);
                            assert!(!self.keys.ids.contains_key(&rev));
                            let i = self.keys.id(e);
                            let j = self.keys.id(rev);
                            self.keys.rev.push(j);
                            self.p.push([0; 2]);
                            if i != j {
                                self.keys.rev.push(i);
                                self.p.push([0; 2]);
                            }
                            i
                        });
                        let phi = self.quad(keys, [a, active[i], b, state == 1]);
                        assert!(phi <= Q);
                        let bill = U * Z::from(xs[i] + l + r - cap);
                        let excess = bill - 12 * Z::from(Q - phi);
                        peak = peak.max((excess, [i, k, state]));
                        assert!(
                            excess <= -547 * U,
                            "marked high bound at {i}, status {state}"
                        );
                    }
                }
            }
        }
        println!(
            "third-window visits={visits} products={full} projected={projected} cases={cases} peak={peak:?} rates={rates:?} literal keys={}",
            self.keys.all.len()
        );
        assert!(rates[0] <= 7499259 && rates[1] <= 14499714 && rates[2] <= 18199429);
    }
}
