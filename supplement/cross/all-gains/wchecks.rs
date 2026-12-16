// For one ordered pair of bundles, a physical fourth position has
// one of two activity bits. Its marked side charges are fixed. Only
// contact availability and the two radial grants require extra data.
struct Fourth<'a> {
    a: R,
    b: R,
    turns: &'a [HighCorner],
    inverse: usize,
    raw: [V; 2],
    ext: V,
    left: [V; 2],
    right: [V; 2],
}
impl Fourth<'_> {
    fn minimum(
        &self,
        o: &Geo,
        q: &Tables,
        x: V,
        l: &Arm,
        r: &Arm,
        lh: usize,
        rh: usize,
        stats: &mut [u64],
    ) -> V {
        let mut min = EMPTY;
        for h in self.turns {
            stats[15] += 1;
            let h = h.moved(o, self.inverse);
            let t = h.active;
            let Some(left) = half_grant(o, q, self.a, self.left[t], t + lh == 2, l.tail, h.second)
            else {
                continue;
            };
            let Some(right) = half_grant(o, q, self.b, self.right[t], t + rh == 2, h.first, r.tail)
            else {
                continue;
            };
            let all = self.raw[t] + left + right + l.grant + r.grant;
            assert!(all >= 0);
            let c = if h.special { 0 } else { l.half + r.half };
            // The grouped cap inequality implies h' >= Q0 + X_R - floor(b).
            // Thus the ordinary saving reduces to this expression.
            let saving = (all / U - x - l.x - r.x - OPP + c).max(0);
            min = min.min(saving);
            stats[16] += 1;
            stats[17] += u64::from(h.special);
            if min == 0 {
                break;
            }
        }
        if min == EMPTY { -1 } else { min }
    }
}
impl Wall<'_> {
    fn fourth(
        &self,
        i: usize,
        l: &Bundle,
        r: &Bundle,
        physical: bool,
        price_e: bool,
        stats: &mut [u64],
    ) -> Fourth<'_> {
        let o = self.quad.s.o;
        let q = self.quad.q;
        let low = self.quad.s.low;
        let a = l.key.record;
        let b = r.key.record;
        let alt = self.quad.m.options(o, [b, a]);
        let (turns, inverse) = self.high.list(o, [b, a]);
        let mut result = Fourth {
            a,
            b,
            turns,
            inverse,
            raw: [0; 2],
            ext: EMPTY,
            left: [0; 2],
            right: [0; 2],
        };
        assert_eq!(alt.h(), !turns.is_empty());
        if !alt.h() && !price_e {
            return result;
        }
        assert!(physical || !alt.h());
        let cycle = marked_cycle(o, q, [a, x(low.e(i)), low.e(low.next(i)), b]);
        let hot = [l.key.hot, usize::from(low.tag(i) >= 0), r.key.hot];
        for t in 0..2 {
            let raw = slack(&cycle, [hot[0], hot[1], hot[2], t]);
            result.raw[t] = raw;
            if alt.ext[t] != EMPTY {
                let z = raw.max(0) + U * alt.ext[t];
                result.ext = result.ext.min(z);
            }
            if alt.high[t] != EMPTY {
                let amount = low.turn[i] + l.maximum + r.maximum + QG;
                assert!(
                    raw >= 0 && raw + U * (alt.high[t] - amount) >= 0,
                    "W high cap {i} {a:?} {b:?} {t}"
                );
                stats[4] += 1;
                result.left[t] = cycle[0].side(hot[0], t);
                result.right[t] = cycle[3].side(t, hot[2]);
            }
        }
        result
    }
    fn center(&self, i: usize, stats: &mut [u64], margins: &mut [Z; 4]) {
        let s = self.quad.s;
        let o = s.o;
        let q = self.quad.q;
        let low = s.low;
        let data = self.data;
        let (left, n0) = self.arms(i, 0);
        let (right, n1) = self.arms(i, 1);
        let offset = self.lists.start[i];
        assert_eq!(self.lists.start[i + 1] - offset, n0 * n1);
        let hc = 2 * data.y[i] - SCALE * Z::from(OPP + QG);
        let ec = 2 * data.y[i] + SCALE * Z::from(low.turn[i] - OPP - 32_700_000 - 174166);
        let mut levels: [Vec<V>; 2] = [vec![], vec![]];
        for a in &left {
            let a_record = a.key.record;
            let a_selected = a.items.iter().any(|r| r.rank != usize::MAX);
            for b in &right {
                let b_record = b.key.record;
                let mut positive = false;
                let all = a.items.len() * b.items.len();
                stats[0] += 1;
                stats[1] += all as u64;
                let physical = self.quad.m.fits(o, [b_record, a_record]);
                let full = b_record[3] != BL && a_record[2] != BL;
                if !physical {
                    stats[2] += all as u64;
                }
                let selected = a_selected && b.items.iter().any(|r| r.rank != usize::MAX);
                let fourth = self.fourth(i, a, b, physical, physical || (!full && selected), stats);
                let high = !fourth.turns.is_empty();
                let turns = [a, b];
                for t in 0..2 {
                    levels[t].clear();
                    let at = [x(b_record), a_record][t];
                    for arm in &turns[t].items {
                        levels[t].push(data.band_value(o, arm.radial, arm.inverse, at));
                    }
                }
                for (j, l) in a.items.iter().enumerate() {
                    for (k, r) in b.items.iter().enumerate() {
                        let triple = [i, l.code, r.code];
                        let ss = l.rank != usize::MAX && r.rank != usize::MAX;
                        let known = if ss {
                            let position = offset + l.rank * n1 + r.rank;
                            assert_eq!(self.selected.name(position), triple);
                            assert_eq!(
                                self.selected.exterior[position], physical,
                                "W exterior support {triple:?}"
                            );
                            stats[3] += 1;
                            Some(position)
                        } else {
                            None
                        };
                        let asked = if data.special[i] {
                            data.payment.get(&triple).copied()
                        } else {
                            None
                        };
                        if asked.is_some() {
                            stats[5] += 1;
                        }
                        let specified = asked.unwrap_or(0);
                        let base_h = hc + l.high + r.high - specified;
                        let level = if let Some(p) = known {
                            self.selected.level[p]
                        } else {
                            let l = levels[0][j];
                            let r = levels[1][k];
                            if l == V::MIN || r == V::MIN {
                                VOID
                            } else {
                                UNIT * (Z::from(l) + Z::from(r))
                            }
                        };
                        let demand = if level == VOID { VOID } else { base_h + level };
                        if !ss && demand > 0 {
                            stats[6] += 1;
                        }
                        if let Some(p) = known {
                            assert_eq!(
                                high,
                                self.selected.wall[p] != EMPTY,
                                "W high key {triple:?}"
                            );
                        }
                        // Recompute every selected minimum. With any O low
                        // and a nonpositive demand, the ordinary extra >= 0
                        // is enough. A signed replacement is already included.
                        if high && (ss || demand > 0 || level == VOID) {
                            let save = fourth.minimum(
                                o,
                                q,
                                low.turn[i],
                                l,
                                r,
                                a.key.hot,
                                b.key.hot,
                                stats,
                            );
                            if let Some(p) = known {
                                assert_eq!(save, self.selected.wall[p], "wall.rules {triple:?}");
                                stats[7] += 1;
                            }
                            if save >= 0 {
                                assert!(level != VOID, "missing W level {triple:?}");
                                let allowed = if asked.is_some() {
                                    0
                                } else {
                                    SCALE * Z::from(save)
                                };
                                let margin = allowed - demand;
                                assert!(margin >= 0, "W high {triple:?} short by {}", -margin);
                                if ss {
                                    margins[0] = margins[0].min(margin);
                                    stats[8] += 1;
                                    stats[9] += u64::from(asked.is_some());
                                } else {
                                    margins[2] = margins[2].min(margin);
                                    stats[10] += 1;
                                }
                            }
                        }
                        if !physical && !ss {
                            continue;
                        }
                        // The selected file returns zero only on a failed full
                        // window, retaining extra cases at unknown flanks.
                        let omega = if full && !physical {
                            0
                        } else {
                            assert_ne!(fourth.ext, EMPTY);
                            ((fourth.ext + l.grant + r.grant) / U).min(MAX32)
                        };
                        if let Some(p) = known {
                            assert_eq!(
                                i32_at(&self.selected.e4, 4 * p + 3),
                                omega,
                                "e4 {triple:?}"
                            );
                        }
                        if !physical {
                            continue;
                        }
                        let mut ext_need = ec + l.ext + r.ext + data.charge(l.radial,triple) + data.charge(r.radial,triple);
                        if ss {
                            let wing = data.transfer.get(&triple).copied().unwrap_or(0);
                            ext_need -= wing;
                            stats[11] += 1;
                            stats[12] += u64::from(wing != 0);
                        } else {
                            stats[13] += 1;
                            stats[14] += u64::from(ext_need > 0);
                            positive |= ext_need > 0;
                        }
                        let margin = SCALE * Z::from(omega) - ext_need;
                        assert!(margin >= 0, "W exterior {triple:?} short by {}", -margin);
                        let ix = if ss { 1 } else { 3 };
                        margins[ix] = margins[ix].min(margin);
                    }
                }
                stats[18] += u64::from(positive);
            }
        }
    }
    fn run(&self) {
        let margins = std::sync::Mutex::new([Z::MAX; 4]);
        let count = sweep::<19>(
            self.quad.s.jobs,
            self.lists.order.len(),
            1,
            |lo, hi, stats| {
                let mut best = [Z::MAX; 4];
                for &i in &self.lists.order[lo..hi] {
                    self.center(i, stats, &mut best);
                }
                let mut margin = margins.lock().unwrap();
                for j in 0..4 {
                    margin[j] = margin[j].min(best[j]);
                }
            },
        );
        assert_eq!(count[1], 1444721040);
        assert_eq!((count[13], count[14], count[18]), (265690960, 11077, 3774));
        println!("W exterior groups with a positive demand {}", count[18]);
        assert_eq!(count[3], SELECTED as u64);
        assert_eq!(count[5], self.data.payment.len() as u64);
        assert_eq!(count[1], count[2] + count[11] + count[13]);
        println!(
            "W groups, products, failed physical windows, selected, high cap checks, requests {:?}",
            &count[..6]
        );
        println!(
            "W high unselected positive, selected rules, selected admitted, selected specified, unselected positive admitted {:?}",
            &count[6..11]
        );
        println!(
            "W exterior selected, wing credits, unselected physical, unselected positive {:?}",
            &count[11..15]
        );
        println!(
            "W high literal classes tried, passed, special passed {:?}",
            &count[15..18]
        );
        println!(
            "W least margins selected H and E, unselected admitted positive-demand H and physical E {:?}",
            margins.into_inner().unwrap()
        );
    }
}
fn walls(quad: &Quad) {
    let s = quad.s;
    let data = &Auxiliary::new(s.d, s.low);
    let lists = &ArmLists::new(s);
    let selected = &Selected::new(s.d);
    let high = &HighRows::new(s.o, s.d, quad.q);
    Wall {
        quad,
        data,
        lists,
        selected,
        high,
    }
    .run();
}
