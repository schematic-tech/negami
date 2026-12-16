use super::*;

// Ordinary exposure accounting is shared across I, P, and W. The exception
// mask is read at the HIGH side. Only I3 and P4 have this non-low spoke.
impl Data {
    pub fn openings(&self, ends: [End; 2], m: usize, addr: Triple) -> Bill {
        let mut b = Bill::default();
        for (n, end) in ends.into_iter().enumerate() {
            let ext = m & (1 << n) != 0;
            b.direct += self.direct(end, ext);
            if ext {
                b.angle += self.book.angle(end, addr);
            }
        }
        b
    }
    fn spoke_extra(&self, ends: [End; 2], m: usize) -> i128 {
        let no_transfer = match m {
            1 | 2 => {
                let high = ends[m & 1]; // bit 0 set means second end is H
                let bit =
                    2 * usize::from(self.low[high.turn(&self.low)].marked()) + usize::from(high.after);
                self.low[high.slot].exception & (1 << bit) == 0
            }
            3 => true,
            _ => unreachable!(),
        };
        EACH + 758_750 * PPB + i128::from(no_transfer) * 1_100_000 * PPB
    }
    fn singleton_addition(&self, end: End, ext: bool) -> i128 {
        let side = end.side();
        let slot = &self.low[end.slot];
        let b = &self.book;
        if ext {
            return PPB * b.e37[side] as i128
                + if slot.stat {
                    b.duty(b'e', 210_000_000 + side)
                } else {
                    PPB * b.ee85[58_000_000 + side] as i128
                };
        }
        if !slot.selected {
            return 0;
        }
        let baseline = if slot.stat { 0 } else { PPB * b.omega[58_000_000 + side] as i128 };
        baseline
            + if b.ispec.contains(&side) {
                b.duty(b'b', 600_000_000 + side)
            } else if slot.stat {
                b.duty(b'b', 210_000_000 + side)
            } else {
                0
            }
    }
}

// X always stays in the cost. For an HH triangle, unroll the -X already
// included in P_R by removing X from the stored net radial value. With no
// observations use the passive bound and recover zero signed levels.
pub fn singletons<'a>(d: &Data, hh: &mut Radial<'a>, iq: &mut Radial<'a>, r: &mut Report) {
    let reach = binary("reach.bin");
    assert_eq!(reach.len() % 12, 0);
    let record = |i: usize| {
        std::array::from_fn(|j| {
            let off = 12 * i + 2 * j;
            u16::from_le_bytes(reach[off..off + 2].try_into().unwrap())
        })
    };
    assert_eq!(record(0), ANY);
    let passive = array("valHHfull.bin", N, i64::from_le_bytes);
    let bonus = array("ei3exact.bin", 4 * N, i32::from_le_bytes);
    let b = &d.book;
    assert_eq!(b.duty(b'b', 720_000_461), 0);
    let mut coverage = [0usize; 5];
    let mut fallback = Stats::default();
    let mut absent = Stats::default();
    for (i, slot) in d.low.iter().enumerate() {
        let j = slot.next;
        let ends = [End { slot: i, after: true }, End { slot: j, after: false }];
        let enabled = ends.iter().any(|s| d.low[s.slot].enabled);
        let paid = ends.iter().any(|s| d.low[s.slot].exterior != 0);
        let marked = slot.marked();
        let x = slot.x * PPB;
        let absent_hh = passive[i] as i128 + slot.x * U == 1 << 59;
        for m in 0usize..4 {
            let n = m.count_ones() as i128;
            let active = if marked { slot.selected } else { enabled || m != 0 && paid };
            let rows: &mut Radial = if !marked && m == 0 { hh } else { iq };
            assert_eq!(rows.at(&[I, i, m]), active, "I mask missing {i} {m}");
            let mut base = d.openings(ends, m, [0; 3]);
            base.low = x + slot.y;
            if marked {
                // Isolated or alternating. Opposite low may also use one half.
                base.allow = if m == 0 { x.max(0) } else { n * ((E + K + EACH) / 2) };
            } else {
                if m > 0 {
                    let high = (T + x.max(0) / 2).min(4_100_000 * PPB);
                    base.allow = n * (T + x.max(0) + d.spoke_extra(ends, m))
                        + (2 - n) * high
                        + PPB * bonus[4 * i + m] as i128;
                } else if !active {
                    base.allow = x + (T + (-x).max(0)).max((PPB / U) * passive[i] as i128);
                }
                for a in 0..2 {
                    base.allow += d.singleton_addition(ends[a], m & (1 << a) != 0);
                }
                base.allow -= match (i, m) {
                    (34371, 2) => b.duty(b'b', 700_000_000),
                    (20865, 1) => b.duty(b'b', 700_000_001),
                    _ => 0,
                };
            }
            let label = if !active {
                format!("O{}-passive", if marked { 4 } else { 3 })
            } else {
                format!("{}{}-{m}", if slot.selected { "I" } else { "O" }, if marked { 4 } else { 3 })
            };
            let mut prev = None;
            loop {
                let (l, c) = if active {
                    let [_, _, _, l] = rows.row().unwrap().0;
                    assert!(prev.is_none_or(|p| l > p));
                    prev = Some(l);
                    if !marked && (m == 1 || m == 2) {
                        let high = ends[m & 1];
                        if !d.low[high.slot].observed {
                            assert_eq!(l, 0);
                        }
                    } else {
                        assert_eq!(l, 0);
                    }
                    (l, rows.pop([I, i, m, l]))
                } else {
                    (0, 0)
                };
                if active && !marked && m == 0 {
                    assert_eq!(absent_hh, c == VOID);
                }
                if c == VOID {
                    coverage[0] += 1;
                } else {
                    let mut bill = base;
                    bill.radial = if active && !marked && m == 0 { c - x } else { c };
                    if !marked && slot.selected {
                        for a in 0..2 {
                            let observed = (m & (1 << a) != 0).then(|| record(l));
                            bill.wing += b.debit(ends[a], [I, slot.row, i, m, 0], observed);
                        }
                    }
                    if !active {
                        assert!(!enabled && (m == 0 || !paid));
                        assert_eq!(bill.wing, 0);
                    }
                    d.check_radial(ends, m, bill.radial, m == 3 || marked && m != 0);
                    let key = [I, i, m, l, 0];
                    if !marked && m == 0 && !active {
                        // The primary counts include even HH turns with no
                        // completion. Verify EVERY passive HH turn separately
                        // with the elementary allowance, using no table minimum.
                        let mut elementary = bill;
                        elementary.allow = T + x.max(0);
                        fallback.test(key, elementary);
                        if absent_hh {
                            coverage[1] += 1;
                            absent.test(key, elementary);
                        }
                    }
                    if active {
                        coverage[2] += 1;
                    } else {
                        coverage[3] += 1;
                    }
                    if l != 0 {
                        coverage[4] += 1;
                    }
                    r.entry(label.clone()).or_default().test(key, bill);
                }
                if !rows.at(&[I, i, m]) {
                    break;
                }
                assert!(active && !marked && (m == 1 || m == 2));
            }
        }
    }
    assert!(hh.0.is_empty() && !iq.at(&[I]));
    println!(
        "I3 passive HH with elementary bound only {} min {:?}",
        fallback.count,
        fallback.least.unwrap()
    );
    println!("I3 passive HH absent with elementary bound {} min {:?}", absent.count, absent.least.unwrap());
    println!("I void, passive HH absent, explicit, passive, reach {coverage:?}");
}

pub fn long(d: &Data, r: &mut Report) {
    let mut turns = Stats::default();
    let mut high = Stats::default();
    let mut ext = Stats::default();
    let mut missing = Vec::new();
    let mut max_x = i128::MIN;
    for (i, s) in d.low.iter().enumerate() {
        if !s.marked() {
            continue;
        }
        let ends = [End { slot: i, after: true }, End { slot: s.next, after: false }];
        max_x = max_x.max(s.x);
        turns.test(
            [b'L' as usize, i, 0, 0, 0],
            Bill { low: s.y + d.q(ends[0]) + d.q(ends[1]), allow: 67_000_000 * PPB, ..Default::default() },
        );
        for end in ends {
            let site = |c: u8| [c as usize, end.slot, usize::from(end.after), 0, 0];
            let allow = d.q(end);
            ext.test(
                site(b'e'),
                Bill {
                    radial: d.signed_e(end),
                    angle: d.book.angle(end, [0; 3]),
                    direct: d.direct(end, true),
                    allow,
                    ..Default::default()
                },
            );
            if let Some(radial) = d.low[end.slot].high[end.after as usize] {
                high.test(
                    site(b'h'),
                    Bill { radial, direct: d.direct(end, false), allow, ..Default::default() },
                );
            } else {
                missing.push(end.side());
            }
        }
    }
    assert_eq!(max_x, 7_499_259);
    missing.sort_unstable();
    assert_eq!(missing.len(), 6);
    println!("Long missing high sides {missing:?}");
    for (label, stats) in [("Long-I", turns), ("Long-H", high), ("Long-E", ext)] {
        assert!(r.insert(label.into(), stats).is_none());
    }
    // Final strict Euler comparison, including the affine tail in k.
    let c0 = 1_000_000_000 - 209_000;
    let w = |k: i128| {
        let c = if k == 5 { 389_897_680_506_708 } else { 9 * 199_584_000_000_000 * k / 16 };
        let q = 87_041_200_000;
        (3 * c0 * (k - 4) - k * 123_000_000) * PPB + (3 * k * q - 12 * c) * (PPB / U)
    };
    let a = (67_000_000 + max_x + 11_558_373) * PPB;
    let excess = [24 * c0 * PPB, w(5) - 5 * a, w(6) - 6 * a, w(7) - w(6) - a];
    assert!(excess.into_iter().all(|x| x > 0 && x % 2 == 0));
    println!("Euler excesses in Lambda units {:?}", excess.map(|x| x / 2));
}

// The two ends of P remain distinct even at equal indices. The bit at
// each exposed slot gives the position of the internal tag at its turn.
impl Data {
    fn tagged(&self, end: End, tag: usize) -> i128 {
        let i = end.turn(&self.low);
        if tag == 0 {
            return self.low[i].x * PPB;
        }
        self.book.gamma[&if end.after { [i, 0, tag] } else { [i, tag, 0] }]
    }
    fn pair_wing(&self, ends: [End; 2], k: usize, exterior: bool) -> i128 {
        let e = self.edges[k];
        let m = if exterior { 3 } else { 0 };
        let [i, j] = ends.map(|s| s.turn(&self.low));
        let both = self.low[i].selected && self.low[j].selected;
        let face = [P, k, i, j, m];
        let mut net = if both { -self.book.credit(face, exterior) } else { 0 };
        for a in 0..2 {
            let s = ends[a];
            let l = &self.low[s.slot];
            if !l.selected {
                continue;
            }
            let paying = if both { face } else { [I, l.row, s.turn(&self.low), m, 0] };
            let other = if !exterior {
                None
            } else if !both {
                Some(ANY)
            } else {
                let h = e.chart as usize;
                let g = if a == 0 { h } else { self.charts.inverse[h] };
                Some(self.charts.chart(g, exchange(self.low[ends[a ^ 1].slot].record)))
            };
            net += self.book.debit(s, paying, other);
        }
        net
    }
}

pub fn pairs(d: &Data, pw: &mut Radial, iq: &mut Radial, r: &mut Report) {
    let minimum = array("minhighfull.bin", 2 * KLEN, i64::from_le_bytes);
    let e3 = array("e3exact.bin", 2 * KLEN, i32::from_le_bytes);
    let q2 =
        array("q2expanded.bin", 6_908_629, |b: [u8; 20]| std::array::from_fn::<_, 5, _>(|j| word(&b, j)));
    let q139 = array("q139.bin", q2.len(), |b: [u8; 16]| std::array::from_fn::<_, 4, _>(|j| word(&b, j)));
    let b = &d.book;
    let mut mark = 0;
    let mut long = Stats::default();
    let mut max_old = 0;
    let mut stronger = 0;
    let mut p3: [[Stats; 2]; 3] = Default::default();
    let mut passive_h = Stats::default();
    let mut p4: [[Stats; 4]; 3] = Default::default();
    let mut counters = [0usize; 9];
    for (k, &edge) in d.edges.iter().enumerate().skip(1) {
        if !edge.eligible {
            continue;
        }
        for bit in 0..=1 {
            let ends = edge.ends(&d.low, bit == 0);
            let turns = ends.map(|s| &d.low[s.turn(&d.low)]);
            let [l, t] = turns;
            assert_eq!(l.marked(), t.marked());
            let n = usize::from(l.selected) + usize::from(t.selected);
            let side = 2 * k + bit;
            let key = |m| [P, k, bit, m, 0];
            let sign = if bit == 0 { 1 } else { -1 };
            let old = sign * edge.old as i128;
            let x = (l.x + t.x + old) * PPB;
            let z = l.y + t.y + sign * d.p[k];
            if l.marked() {
                max_old = max_old.max(old.abs());
                stronger = stronger.max(l.x.max(t.x) + old);
                // Internal sides need the q values at the CONTACT slots,
                // not at the exposed neighbours used by the pair test.
                let inner = [
                    End { slot: edge.u as usize, after: bit == 0 },
                    End { slot: edge.v as usize, after: (bit == 0) ^ edge.direct() },
                ];
                for h in 0..2 {
                    assert_eq!(inner[h].turn(&d.low), ends[h].turn(&d.low));
                }
                long.test(
                    key(3),
                    Bill { low: sign * d.p[k], allow: d.q(inner[0]) + d.q(inner[1]), ..Default::default() },
                );
                let mask = q2[mark];
                let gain = q139[mark];
                mark += 1;
                assert_eq!((mask[0], gain[0]), (side, side));
                assert!(mask[1..].iter().chain(&gain[1..]).all(|&v| v <= i32::MAX as usize));
                for m in 0usize..4 {
                    if mask[m + 1] == 0 {
                        counters[0] += 1;
                        continue;
                    }
                    let slack = PPB * mask[m + 1] as i128;
                    let adjustment = if m == 3 { 0 } else { PPB * gain[m + 1] as i128 };
                    // Restore every unconditional deduction in C. What remains
                    // is the signed level bound less any conditional increase.
                    let radial = if n > 0 {
                        let c = iq.pop([P, k, bit, m]);
                        if c == VOID {
                            counters[1] += 1;
                            continue;
                        }
                        c + slack + adjustment
                    } else {
                        assert!(!l.enabled && !t.enabled);
                        0
                    };
                    d.check_radial(ends, m, radial, m != 0);
                    let mut bill = d.openings(ends, m, [0; 3]);
                    bill.low = x + z;
                    bill.radial = radial;
                    bill.allow = 2 * K
                        + slack
                        + adjustment
                        + if m == 0 {
                            Q + x.max(0)
                        } else {
                            m.count_ones() as i128 * (E + d.spoke_extra(ends, m))
                        };
                    p4[n][if n == 0 { 0 } else { m }].test(key(m), bill);
                }
                continue;
            }

            let fixed = edge.fixed && edge.direct();
            let addr = if fixed { 2 * k } else { side };
            if fixed {
                assert_eq!(minimum[side], minimum[addr]);
                assert_eq!(e3[side], e3[addr]);
                assert_eq!((d.p[k], old), (0, 0));
                counters[2] += 1;
            }
            let y = d.tagged(ends[0], edge.tag as usize) + d.tagged(ends[1], edge.tag as usize) + old * PPB;
            if y != x {
                counters[3] += 1;
            }
            let stat = usize::from(l.stat) + usize::from(t.stat);
            // A single E corner funds both exposed occurrences. Its paired
            // adjustment is charged ONCE, even on coincident exposure indices.
            let mut bill = d.openings(ends, 3, [0, side, 0]);
            bill.low = x + z;
            bill.radial = d.signed_e(ends[0]) + d.signed_e(ends[1]);
            bill.wing = d.pair_wing(ends, k, true);
            let per_slot = ends.map(|e| b.e37[e.side()] as i128).into_iter().sum::<i128>() * PPB;
            let extra = if stat == 2 {
                b.duty(b'e', 300_000_000 + addr)
            } else {
                (b.ee85[addr] as i128 - i128::from(stat == 1)) * PPB
            };
            bill.allow = T + y.max(0) + per_slot + extra + EACH + PPB * e3[addr] as i128;
            p3[n][1].test(key(3), bill);

            let enabled = ends.iter().any(|s| d.low[s.slot].enabled);
            let c = if enabled { pw.pop([P, k, bit, 0]) } else { 0 };
            if minimum[side] == 1 << 59 {
                if enabled {
                    assert_eq!(c, VOID);
                    counters[4] += 1;
                } else {
                    counters[5] += 1;
                }
                continue;
            }
            assert_ne!(c, VOID);
            let mut bill = d.openings(ends, 0, [0; 3]);
            bill.low = x + z;
            bill.radial = c;
            bill.wing = d.pair_wing(ends, k, false);
            d.check_radial(ends, 0, c, false);
            let mut bound = minimum[side] as i128 * (PPB / U) - 30_000_000 * PPB;
            let mut extra = if stat == 2 { 0 } else { b.omega[addr] as i128 * PPB };
            if let Some(&replacement) = b.pspec.get(&addr) {
                counters[6] += 1;
                if replacement < bound {
                    counters[7] += 1;
                }
                bound = bound.min(replacement);
                extra += b.duty(b'b', 400_000_000 + addr);
            } else if stat == 2 {
                extra += b.duty(b'b', 300_000_000 + addr);
            }
            if bound > T + y {
                counters[8] += 1;
            }
            bill.allow = extra + bound.max(T + y);
            if enabled {
                p3[n][0].test(key(0), bill);
            } else {
                assert_eq!(n, 0);
                passive_h.test(key(0), bill);
            }
        }
    }
    assert_eq!(mark, q2.len());
    assert_eq!(max_old, 11_558_373);
    assert!(stronger <= 14_499_714);
    println!(
        "P4 empty masks and void rows, fixed P3 sides, tag changes, P3 absent enabled and passive, specified, clipped, lower branch {counters:?}"
    );
    println!("Long absolute default fee {max_old} maximum turn with one signed fee {stronger}");
    r.insert("Long-contact".into(), long);
    r.insert("OO-H-passive".into(), passive_h);
    for (n, set) in p3.into_iter().enumerate() {
        for (suffix, s) in ["H", "E"].into_iter().zip(set) {
            r.insert(format!("{}-{suffix}", ["OO", "Mt", "P3"][n]), s);
        }
    }
    for (n, set) in p4.into_iter().enumerate() {
        for (m, s) in set.into_iter().enumerate() {
            if n == 0 {
                if m == 0 {
                    r.insert("OO-Q".into(), s);
                } else {
                    assert_eq!(s.count, 0);
                }
            } else {
                r.insert(format!("{}-{m}", if n == 1 { "Mq" } else { "P4" }), s);
            }
        }
    }
}

// A gross audit of every finite radial lookup. The ordinary wildcard at a
// high end dominates its paired value side by side because the latter is
// clipped. Conditional high payments and extra slack can only lower the
// signed bounds. With no remaining deductions or joint constraints the
// ordinary sum must be recovered exactly.
impl Data {
    pub fn check_radial(&self, ends: [End; 2], m: usize, actual: i128, exact: bool) {
        let mut upper = 0;
        for (h, s) in ends.into_iter().enumerate() {
            upper += if m & (1 << h) != 0 {
                self.signed_e(s)
            } else {
                self.low[s.slot].high[s.after as usize].unwrap()
            };
        }
        assert!(
            actual <= upper && (!exact || actual == upper),
            "radial {actual} versus individual side sum {upper} for {ends:?} mask {m}"
        );
    }
}
