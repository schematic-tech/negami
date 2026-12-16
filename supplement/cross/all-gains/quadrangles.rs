const LIMIT: V = 1_000_000_000;

impl Quad<'_> {
    // Keep the low anchor literally. No grouping of q1 observations,
    // including on a turn with a reflection fixing its two exposures.
    fn one_low(&self, dues: &MarkedDonors) {
        let Search { o, d, low: l, jobs } = *self.s;
        let q1 = binary(d, "q1exact.bin", 32 * NOBS);
        let summary = binary(d, "q1hh.bin", 4 * LOW);
        let bonus = binary(d, "q145.bin", 4 * NOBS);
        let mut offsets = vec![[NOBS; 2]; LOW];
        for (j, w) in q1.chunks_exact(32).enumerate() {
            let i = u32_at(w, 0);
            assert!(l.marked(i));
            let ref mut range = offsets[i];
            if range[0] == NOBS {
                range[0] = j;
            } else {
                assert_eq!(range[1], j);
            }
            range[1] = j + 1;
        }
        let mut turns = Vec::new();
        for i in 0..LOW {
            if l.marked(i) {
                turns.push(i);
            } else {
                assert_eq!(i32_at(&summary, i), 0);
            }
        }
        let counts = sweep::<7>(jobs, turns.len(), 8, |lo, hi, tally| {
            for &i in &turns[lo..hi] {
                let [u, v, _, _] = l.view(i);
                let mut first = self.m.extensions(o, u, true, true);
                let mut second = self.m.extensions(o, v, false, true);
                first.sort_unstable_by_key(|a| x(a.0));
                second.sort_unstable_by_key(|a| a.0);
                let mut pos = offsets[i][0];
                let end = offsets[i][1];
                let hot = usize::from(l.tag(i) >= 0);
                tally[0] += (first.len() * second.len()) as u64;
                let mut least = EMPTY;
                for &(t, prev) in &first {
                    for &(w, next) in &second {
                        if !self.m.fits(o, [w, t]) {
                            continue;
                        }
                        assert!(pos < end, "q1 missing slot {i}");
                        let row = &q1[32 * pos..32 * (pos + 1)];
                        assert_eq!(rec_at(&row[4..]), x(t));
                        assert_eq!(rec_at(&row[16..]), w);
                        let other = self.m.options(o, [w, t]);
                        let step = marked_cycle(o, self.q, [u, v, w, t]);
                        let mut best = EMPTY;
                        for a in 0..2 {
                            if next.high[a] == EMPTY {
                                continue;
                            }
                            for b in 0..2 {
                                if prev.high[b] == EMPTY {
                                    continue;
                                }
                                for c in 0..=usize::from(other.active) {
                                    let raw = slack(&step, [hot, a, c, b]);
                                    assert!(raw >= 0);
                                    best = best.min(raw);
                                    tally[2] += 1;
                                }
                            }
                        }
                        assert!(best < EMPTY);
                        let val = (best / (2 * U)).min(LIMIT);
                        least = least.min(val);
                        assert_eq!(val, i32_at(row, 7), "q1 amount at {pos}, low {i}");
                        let add = if other.low {
                            tally[3] += 1;
                            0
                        } else {
                            val + dues.single[2 * i + 1] + dues.single[2 * l.next(i)]
                                - l.turn[i].max(0)
                        };
                        assert!(add >= 0);
                        assert_eq!(other.low, add == 0);
                        assert_eq!(add, i32_at(&bonus, pos), "q145 amount at {pos}, low {i}");
                        pos += 1;
                        tally[1] += 1;
                    }
                }
                assert_eq!(pos, end);
                assert_eq!(least.min(LIMIT), i32_at(&summary, i), "q1 least at {i}");
                tally[4] += 1;
                tally[5] += u64::from(least == EMPTY);
                tally[6] += u64::from(least == 0);
            }
        });
        assert_eq!(counts[1], NOBS as u64);
        println!(
            "q1 and q145 combinations, compared, activity choices, possible low opposite, turns, absent, zero {counts:?}"
        );
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Request {
    frame: K,
    bits: [usize; 2],
}
impl Request {
    fn anchored(self, o: &Geo) -> Self {
        let f = o.anchor[self.frame[0][1] as usize][0];
        Self {
            frame: self.frame.map(|z| o.tr(z, f)),
            ..self
        }
    }
}

// Project the two remaining corners to their permitted activities and
// the least rate at each one. For fixed w their bits determine the
// whole face slack. The two alternative E costs include the default.
impl Quad<'_> {
    fn completions(&self, target: Request, mut visit: impl FnMut(R, [V; 4])) {
        let Request {
            frame: [u, v, t],
            bits: [c, d],
        } = target;
        let o = self.s.o;
        let mut options = Vec::new();
        for (z, back) in [(v, false), (t, true)] {
            options.extend(
                self.m
                    .extensions(o, z, back, false)
                    .into_iter()
                    .map(|r| r.0),
            );
        }
        options.sort_unstable();
        options.dedup();
        for w in options {
            if !self.m.fits(o, [v, w]) || !self.m.fits(o, [w, t]) {
                continue;
            }
            let a = self.m.options(o, [v, w]);
            let b = self.m.options(o, [w, t]);
            let cost = marked_cycle(o, self.q, [u, v, w, t]);
            let mut ans = [EMPTY; 4];
            for i in 0..2 {
                for j in 0..2 {
                    let he = a.high[i] != EMPTY;
                    let eh = b.high[j] != EMPTY;
                    let p = a.ext[i];
                    let r = b.ext[j];
                    // Two generic exteriors can rely on the nonnegativity
                    // of the face. Only a smaller sum can improve 2B.
                    let ee = p != EMPTY && r != EMPTY && p + r < 2 * BETA;
                    if !(he && eh || he && r != EMPTY || p != EMPTY && eh || ee) {
                        continue;
                    }
                    let raw = slack(&cost, [c, i, j, d]);
                    assert!(raw >= 0, "marked pair {target:?} {w:?}");
                    let value = (raw / U).min(LIMIT);
                    if he && eh {
                        ans[0] = ans[0].min(value);
                    }
                    if p != EMPTY && eh {
                        ans[1] = ans[1].min(value + p);
                    }
                    if r != EMPTY && he {
                        ans[2] = ans[2].min(value + r);
                    }
                    if ee {
                        ans[3] = ans[3].min(value + p + r);
                    }
                }
            }
            visit(w, ans);
        }
    }
    fn two_lows(&self, dues: &MarkedDonors) {
        let Search {
            o, low: l, jobs, ..
        } = *self.s;
        let mut queries = Vec::<(Request, u32)>::with_capacity(NMARK);
        for j in 0..NMARK {
            let raw = u32_at(&dues.q2, 5 * j);
            let a = PairSide::new(l, raw);
            queries.push((a.query(o, l).anchored(o), j as u32));
        }
        queries.sort_unstable();
        let begin = starts(&queries, |a, b| a.0 == b.0);
        println!("q2 directed queries {} on {NMARK} sides", begin.len() - 1);
        let result = sweep::<11>(jobs, begin.len() - 1, 16, |lo, hi, stats| {
            for z in lo..hi {
                let block = &queries[begin[z]..begin[z + 1]];
                let mut best = [EMPTY, EMPTY, EMPTY, 2 * BETA];
                self.completions(block[0].0, |_, r| {
                    stats[0] += 1;
                    for j in 0..4 {
                        best[j] = best[j].min(r[j]);
                    }
                });
                for &(_, n) in block {
                    let n = n as usize;
                    let code = u32_at(&dues.q2, 5 * n);
                    let mut gold = best;
                    if code % 2 == 1 {
                        gold.swap(1, 2);
                    }
                    for j in 0..4 {
                        let x = if gold[j] == EMPTY {
                            0
                        } else {
                            assert!(gold[j] > 0);
                            gold[j]
                        };
                        assert_eq!(
                            x,
                            i32_at(&dues.q2, 5 * n + 1 + j),
                            "q2 side {code} mask {j}"
                        );
                        stats[1 + j] += u64::from(x != 0);
                        stats[5 + j] += x as u64;
                    }
                    stats[9] += 1;
                    stats[10] += u64::from(best[3] == 2 * BETA);
                }
            }
        });
        assert_eq!(result[9], NMARK as u64);
        println!(
            "q2 records tried {}, positive by mask {:?}",
            result[0],
            &result[1..5]
        );
        println!(
            "q2 sums {:?}, sides {}, two-outside minima {}",
            &result[5..9],
            result[9],
            result[10]
        );
    }
}
