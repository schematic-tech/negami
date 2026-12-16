fn norm(z: &Setup, w: [u16; 4]) -> [u16; 4] {
    let t = [w[3], w[2], w[1], w[0]].map(|k| z.chart.d.rev[k as usize]);
    let mut best = [BL; 4];
    for p in &z.chart.d.maps {
        for q in [w, t] {
            best = best.min(q.map(|v| p[v as U]));
        }
    }
    best
}
#[derive(Default)]
struct Aperture {
    trip: HashMap<[u16; 2], BTreeSet<u16>>,
}
impl Aperture {
    fn new(z: &Setup) -> Self {
        let mut p = Self::default();
        let s = &z.chart;
        for &[a, b, c] in support::pricer::prepare().terms() {
            for row in [[a, b, c], [c, b, a].map(|v| s.d.rev[v as U])] {
                for g in &s.d.maps {
                    let [x, y, u] = row.map(|v| g[v as U]);
                    for j in [BL, x] {
                        p.trip.entry([j, y]).or_default().insert(u);
                    }
                }
            }
        }
        p
    }
    fn test(&self, z: &Setup, i: U, h: U, u: U, g: u8) -> bool {
        let c = &z.chart;
        let x0 = x(z.low[i]);
        let x1 = x(c.act(z.low[u], g));
        let left = if h == 0 { x0 } else { x1 };
        let right = c.act(if h == 0 { x1 } else { x0 }, 48);
        assert!(left[2] == BL && right[2] == BL);
        let Some(a) = self.trip.get(&[left[0], left[1]]) else {
            return false;
        };
        let Some(b) = self.trip.get(&[right[0], right[1]]) else {
            return false;
        };
        a.iter()
            .any(|&x| b.contains(&c.d.rev[c.d.inv[x as usize] as usize]))
    }
}
fn number(k: u32, side: usize) -> i32 {
    if side == 0 {
        -(1 + k as i32)
    } else {
        k as i32 + 1
    }
}
fn baselineq(z: &Setup, ed: &Edges) -> HashMap<[i32; 3], i64> {
    let data = bytes("obs.bin");
    let extra = bytes("extra.bin");
    let mut diff = vec![0i32; data.len() / 28];
    for a in extra.chunks_exact(8) {
        let [i, b] = row::<2>(a);
        assert!(b > 0);
        diff[i as usize] = b;
    }
    let mut g = HashMap::new();
    for (j, a) in data.chunks_exact(28).enumerate() {
        let [letter, k, i, _, m, p, n] = row::<7>(a);
        if letter != b'P' as i32 || m != 0 || !z.n.q[i as usize] {
            continue;
        }
        let [u, _, _] = ed.v[k as usize];
        let which = k * 2 + i32::from(u != i as u32);
        let key = if p + n == 0 {
            [which, 0, 0]
        } else {
            [which, p.min(n), p.max(n)]
        };
        let amount = diff[j] as i64;
        let e = g.entry(key).or_insert(amount);
        *e = (*e).min(amount);
    }
    g.retain(|_, x| *x > 0);
    g
}
impl Net {
    fn ordinary(&self, z: &Setup, i: usize, t: usize) -> i64 {
        if z.enabled(i) { self.limit(i, t) } else { 0 }
    }
    fn qbound(&self, z: &Setup, i: usize, t: usize) -> i64 {
        if !z.enabled(i) {
            0
        } else {
            self.site[i].at[t]
                .values()
                .map(|x| x.qsup)
                .max()
                .unwrap_or(LOW)
        }
    }
    fn q2(&self, z: &Setup, ed: &Edges, out: &mut Tape) {
        let mut extras = HashMap::new();
        for r in input("mqprice") {
            let v = std::array::from_fn(|j| r[j + 1] as u16);
            extras
                .entry(r[0] as usize)
                .or_insert_with(Vec::new)
                .push((v, r[7]));
        }
        let gain = baselineq(z, ed);
        let aperture = Aperture::new(z);
        let mut cnt = [0usize; 8];
        println!("Extra keys {}", gain.len());
        let table = bytes("q2expanded.bin");
        let shifts = bytes("q139.bin");
        assert_eq!(table.len() * 4, shifts.len() * 5);
        for (a, c) in table.chunks_exact(20).zip(shifts.chunks_exact(16)) {
            let entries = row::<5>(a);
            let increments = row::<4>(c);
            assert_eq!(entries[0], increments[0]);
            let index = entries[0] as usize;
            let k = index / 2;
            let bit = index % 2;
            let ([i, j], [s, f], g) = ed.at(z, k, bit);
            if !z.active[i] && !z.active[j] {
                continue;
            }
            assert!(ed.live[k]);
            let spoke = [i, j];
            let ig = z.chart.inv[g as usize];
            for mask in 0..4 {
                let base = entries[1 + mask];
                if base == 0 {
                    continue;
                }
                assert!(base > 0);
                cnt[mask] += 1;
                let bonus = base as i64
                    + if mask == 3 {
                        0
                    } else {
                        increments[1 + mask] as i64
                    };
                assert!(bonus >= 0);
                let mut best = VOID;
                if mask == 0 && z.active[i] && z.active[j] {
                    let left = &self.site[i].at[s];
                    let right = &self.site[j].at[f];
                    for (&e, v) in left {
                        if v.qsup == LOW {
                            continue;
                        }
                        let other = z.chart.act(x(e), ig);
                        let Some(w) = right.get(&other) else {
                            continue;
                        };
                        if w.qsup == LOW {
                            continue;
                        }
                        let id = |i: usize, t: usize, e: E| {
                            let u = z.at(i as u32, t, e);
                            assert_ne!(u, INV);
                            let q = z.q.get(&u).map_or(u, |&j| j + JBASE);
                            number(q, t)
                        };
                        let p = id(i, s, e);
                        let n = id(j, f, other);
                        let lookup = if p + n == 0 {
                            [index as i32, 0, 0]
                        } else {
                            [index as i32, p.min(n), p.max(n)]
                        };
                        let add = gain.get(&lookup).copied().unwrap_or(0);
                        if add > 0 {
                            cnt[5] += 1;
                        }
                        let cost =
                            self.extra.value(v.qsup + w.qsup) - SCALE * i128::from(bonus + add);
                        best = best.max(cost);
                    }
                } else if mask == 0 && extras.contains_key(&index) {
                    let (active, side) = if z.active[i] { (i, s) } else { (j, f) };
                    for &(e, fee) in &extras[&index] {
                        let Some(x) = self.site[active].at[side].get(&e) else {
                            continue;
                        };
                        if x.qsup == LOW {
                            continue;
                        }
                        assert!(fee >= base as i64);
                        let q = bonus + fee - base as i64;
                        best = best.max(self.extra.value(x.qsup) - SCALE * i128::from(q));
                    }
                } else if mask == 3 && !aperture.test(z, i, s, j, g) {
                    cnt[4] += 1;
                } else {
                    let [a, b] = std::array::from_fn(|h| {
                        let i = spoke[h];
                        let t = [s, f][h];
                        if mask & (1 << h) != 0 {
                            z.exterior(i, t)
                        } else if mask == 0 {
                            self.qbound(z, i, t)
                        } else {
                            self.ordinary(z, i, t)
                        }
                    });
                    if a != LOW && b != LOW {
                        best = self.extra.value(a + b) - SCALE * i128::from(bonus);
                    }
                }
                if best == VOID {
                    cnt[6] += 1;
                }
                out.add(b'P', k, bit, mask, best);
            }
        }
        println!("Q2 {cnt:?}");
    }
    fn nonpair(&self, z: &Setup, out: &mut Tape) {
        let mut q1 = vec![VOID; z.low.len()];
        let data = bytes("q1exact.bin");
        let adjustments = bytes("q145.bin");
        assert_eq!(data.len(), adjustments.len() * 8);
        for (v, e) in data.chunks_exact(32).zip(adjustments.chunks_exact(4)) {
            let i = row::<1>(v)[0] as usize;
            if !z.active[i] {
                continue;
            }
            let j = z.n.next[i];
            let p = word::<6>(&v[4..]);
            let q = word::<6>(&v[16..]);
            let bonus = row::<1>(&v[28..])[0] as i64 + row::<1>(e)[0] as i64;
            let Some(a) = self.site[i].at[1].get(&p) else {
                continue;
            };
            let Some(b) = self.site[j].at[0].get(&q) else {
                continue;
            };
            if a.sup == LOW || b.sup == LOW {
                continue;
            }
            let amt = self.extra.value(a.sup + b.sup) - SCALE * i128::from(bonus);
            q1[i] = q1[i].max(amt);
        }
        println!("Q1 HH active{}", q1.iter().filter(|&&v| v != VOID).count());
        let reach = bytes("reach.bin")
            .chunks_exact(12)
            .enumerate()
            .map(|(j, t)| (word::<6>(t), j))
            .collect::<HashMap<_, _>>();
        let mut visible = [0usize; 4];
        for i in 0..z.low.len() {
            let j = z.n.next[i];
            let marked = z.n.q[i];
            let on = z.active[i];
            if !on
                && (marked
                    || (!z.enabled(i)
                        && !z.enabled(j)
                        && z.exterior(i, 1) == 0
                        && z.exterior(j, 0) == 0))
            {
                continue;
            }
            if marked {
                out.add(b'I', i, 0, 0, q1[i]);
            }
            for mask in 1..3 {
                let (u, t, amount) = if mask == 1 {
                    (j, 0, z.exterior(i, 1))
                } else {
                    (i, 1, z.exterior(j, 0))
                };
                let debit = if i == 461 && mask == 2 {
                    self.extra.extra
                } else {
                    0
                };
                let raw = 2 * u + t;
                let group = &self.site[u];
                if marked || !z.enabled(u) {
                    let h = self.ordinary(z, u, t);
                    out.add(
                        b'I',
                        i,
                        mask,
                        0,
                        if h == LOW {
                            VOID
                        } else {
                            self.extra.value(h + amount + debit)
                        },
                    );
                    continue;
                }
                let visible_key = !z.data[u].exact.is_empty();
                let mut by = BTreeMap::new();
                for (e, g) in &group.at[t] {
                    if g.rows.is_empty() {
                        continue;
                    }
                    let obs = if visible_key { reach[&x(*e)] } else { 0 };
                    let m = g
                        .rows
                        .iter()
                        .map(|&ix| {
                            let p = &group.rows[ix as usize];
                            p.signed(t, false) - self.extra.grant(b'I', raw as u32, p)
                        })
                        .max()
                        .unwrap()
                        + amount
                        + debit;
                    let a = by.entry(obs).or_insert(m);
                    *a = (*a).max(m);
                }
                if by.is_empty() {
                    out.add(b'I', i, mask, 0, VOID);
                }
                for (e, g) in by {
                    visible[mask] += 1;
                    out.add(b'I', i, mask, e, self.extra.value(g));
                }
            }
            out.add(
                b'I',
                i,
                3,
                0,
                self.extra.value(z.exterior(i, 1) + z.exterior(j, 0)),
            );
        }
        println!("Iother {visible:?}");
    }
}
