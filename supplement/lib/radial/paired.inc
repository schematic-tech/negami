struct Edges {
    v: Vec<[u32; 3]>,
    live: Vec<bool>,
}
impl Edges {
    fn read() -> Self {
        let v: Vec<_> = bytes("wide.edges")
            .chunks_exact(12)
            .skip(1)
            .map(|r| row::<3>(r).map(|q| q as u32))
            .collect();
        let live: Vec<_> = bytes("wide.sides")
            .chunks_exact(16)
            .map(|s| i64::from_le_bytes(s[..8].try_into().unwrap()) != i64::MAX)
            .collect();
        assert_eq!(v.len(), live.len());
        Self { v, live }
    }
    fn at(&self, z: &Setup, k: usize, bit: usize) -> ([usize; 2], [usize; 2], u8) {
        let [u, v, h] = self.v[k].map(|i| i as usize);
        let g = h / 8;
        let side = [bit, bit ^ usize::from(g < 48)];
        let q = [u, v];
        let slots = std::array::from_fn(|j| {
            if side[j] == 0 {
                z.n.next[q[j]]
            } else {
                z.n.prev[q[j]]
            }
        });
        (slots, side, g as u8)
    }
}
impl Net {
    fn common(
        &self,
        z: &Setup,
        mut slots: [usize; 2],
        mut sides: [usize; 2],
        mut g: u8,
        grant: Option<u32>,
    ) -> i128 {
        if !z.enabled(slots[0]) && !z.enabled(slots[1]) {
            return 0;
        }
        let c = &z.chart;
        let mut obs = [
            c.act(x(z.low[slots[1]]), g),
            c.act(x(z.low[slots[0]]), c.inv[g as usize]),
        ];
        let mut lower = [0i64; 2];
        let mut sizes = [usize::MAX; 2];
        for j in 0..2 {
            if !z.enabled(slots[j]) {
                continue;
            }
            let Some(group) = self.site[slots[j]].at[sides[j]].get(&obs[j]) else {
                return VOID;
            };
            if group.rows.is_empty() {
                return VOID;
            }
            sizes[j] = group.rows.len();
            lower[j] = group.sup;
        }
        let limit = lower[0] + lower[1];
        if sizes[1] < sizes[0] {
            slots.reverse();
            sides.reverse();
            obs.reverse();
            g = c.inv[g as usize];
        }
        let [i, j] = slots;
        let [s, t] = sides;
        let node = &self.site[i];
        let mut best = LOW;
        for &ri in &node.at[s][&obs[0]].rows {
            let p = &node.rows[ri as usize];
            let h = p.h;
            let d = z.high[h as usize].len();
            let k = p.k as usize;
            let n = if (s == 0) == (p.g < 48) {
                (k + 1) % d
            } else {
                (k + d - 1) % d
            };
            let g1 = c.comp[c.inv[g as usize] as usize][p.g as usize];
            let Some(q) = self.probe(z, j, h, n as u8, g1) else {
                continue;
            };
            let mut val = p.signed(s, false) + q.signed(t, false);
            if let Some(raw) = grant {
                val -= self
                    .extra
                    .grant(b'P', raw, p)
                    .max(self.extra.grant(b'P', raw, &q));
            }
            best = best.max(val);
            if best == limit {
                break;
            }
        }
        self.extra.value(best)
    }
    fn p3(&self, z: &Setup, ed: &Edges, out: &mut Tape) {
        let threads = 5;
        let width = 210000;
        for base in (1..ed.v.len()).step_by(threads * width) {
            std::thread::scope(|sc| {
                let mut jobs = Vec::new();
                for part in 0..threads {
                    let start = base + part * width;
                    jobs.push(sc.spawn(move || {
                        let mut rows = Vec::new();
                        for k in start..ed.v.len().min(start + width) {
                            let h = ed.v[k][2] as usize;
                            if !ed.live[k] || h & 3 == 3 {
                                continue;
                            }
                            for bit in 0usize..2 {
                                if h & (2 >> bit) != 0 {
                                    continue;
                                }
                                let (slots, sides, g) = ed.at(z, k, bit);
                                if slots.iter().all(|&j| !z.enabled(j)) {
                                    continue;
                                }
                                let raw = 2 * k + if h & 4 != 0 { 0 } else { bit };
                                let v = self.common(z, slots, sides, g, Some(raw as u32));
                                rows.push((2 * k + bit, v));
                            }
                        }
                        rows
                    }));
                }
                for job in jobs {
                    for (raw, val) in job.join().unwrap() {
                        out.add(b'P', raw / 2, raw % 2, 0, val);
                    }
                }
            });
        }
    }
    fn w(&self, z: &Setup, out: &mut Tape) {
        for x in input("mkeys.all") {
            let [i, p, q, l, g, r, h] = std::array::from_fn(|k| x[k] as usize);
            if !z.active[i] || !z.active[l] || !z.active[r] {
                continue;
            }
            let rel = z.chart.comp[z.chart.inv[g] as usize][h];
            let sides = [usize::from(g < 48), usize::from(h >= 48)];
            let v = self.common(z, [l, r], sides, rel, None);
            out.add(b'W', i, p, q, v);
        }
    }
}
