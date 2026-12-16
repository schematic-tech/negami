// The high and exterior tables are checked against the separate
// radial domain. For W the analogous test runs in Selected::new.
fn check_sentinels(s: &Search) {
    let l = s.low;
    let d = s.d;
    let mut obs = vec![0u8; 2 * (RAW + 1)];
    let mut ph = [[0u64; 3]; 2];
    let mut fixed = 0;
    let mh = binary(d, "minhighfull.bin", 16 * (RAW + 1));
    let e3 = binary(d, "e3exact.bin", 8 * (RAW + 1));
    let eg = binary(d, "e3ghost.bin", 8 * (RAW + 1));
    for t in binary(d, "radial.pwb", 32 * (SELECTED + 13_202_458)).chunks_exact(32) {
        if u32_at(t, 0) == 87 {
            continue;
        }
        let [kind, k, b, mask] = arr(|j| u32_at(t, j));
        assert_eq!((kind, mask), (80, 0));
        assert!((1..=RAW).contains(&k) && b < 2);
        let slot = &mut obs[2 * k + b];
        assert_eq!(*slot, 0);
        *slot = 1 + u8::from(int128(t, 1) != VOID);
    }
    for k in 1..=RAW {
        let [i, j, f] = l.raw(k);
        for b in 0..2 {
            let id = 2 * k + b;
            let h = i64_at(&mh, id);
            let a = i32_at(&eg, id);
            let e = i32_at(&e3, id);
            let mode = obs[id] as usize;
            if !l.valid(k) || f & (2 >> b) != 0 {
                assert_eq!((mode, h, a, e), (0, SENT, 0, 0));
                continue;
            }
            assert!((0..=SENT).contains(&h));
            assert!(a >= 0 && e >= a && e <= a + BETA);
            let supported = h < SENT;
            if mode == 0 {
                assert!(!l.selected[i] && !l.selected[j]);
            } else {
                assert_eq!(supported, mode == 2, "P side {id}");
            }
            ph[usize::from(supported)][mode] += 1;
            if f & 4 != 0 && b == 0 {
                assert_eq!(
                    (h, a, e),
                    (
                        i64_at(&mh, id + 1),
                        i32_at(&eg, id + 1),
                        i32_at(&e3, id + 1)
                    )
                );
                fixed += 1;
            }
        }
    }
    assert_eq!(fixed, 10424);
    println!(
        "P high support (absent, available) x radial (omitted, void, finite) {ph:?}, fixed {fixed}"
    );
    let vh = binary(d, "valHHfull.bin", 8 * LOW);
    let ei = binary(d, "ei3exact.bin", 16 * LOW);
    let eg = binary(d, "ei3.bin", 16 * LOW);
    let mut present = vec![0u8; LOW];
    for t in binary(d, "radial.hh", 32 * 97724).chunks_exact(32) {
        let [kind, i, m, r] = arr(|j| u32_at(t, j));
        assert_eq!((kind, m, r), (73, 0, 0));
        assert!(!l.marked(i) && present[i] == 0);
        present[i] = 1 + u8::from(int128(t, 1) != VOID);
    }
    let mut ih = [[0u64; 3]; 2];
    for i in 0..LOW {
        let v = i64_at(&vh, i);
        for j in 0..if l.marked(i) { 4 } else { 1 } {
            let pos = 4 * i + j;
            assert_eq!((i32_at(&eg, pos), i32_at(&ei, pos)), (0, 0));
        }
        if l.marked(i) {
            assert_eq!(v, 0);
            continue;
        }
        // The empty envelope is SENT minus the literal low default.
        let cap = v + U * l.turn[i];
        assert!(cap <= SENT);
        let ok = cap < SENT;
        if present[i] == 0 {
            assert!(!l.selected[i]);
        } else {
            assert_eq!(ok, present[i] == 2, "I turn {i}");
        }
        ih[usize::from(ok)][present[i] as usize] += 1;
        for j in 1..4 {
            let p = 4 * i + j;
            let a = i32_at(&eg, p);
            let e = i32_at(&ei, p);
            assert!(a >= 0 && e >= a && e <= a + BETA);
        }
    }
    println!("I high support (absent, available) x radial (omitted, void, finite) {ih:?}");
}

// Reconstruct the triangular windows of both sides of every raw
// low exchange. Each triangular field is also evaluated in pair_checks.
// Test the marked fields and half-contact grants here directly.
fn check_contacts(s: &Search, q: &Tables) {
    let l = s.low;
    let o = s.o;
    let mut alpha = vec![0; LOW];
    let mut end = vec![0; LOW];
    for i in 0..LOW {
        let [u, v, k, _] = l.view(i);
        if l.marked(i) {
            let p = o.dir([u, v]);
            alpha[i] = q.b_price(o, [u, v])
                + if l.tag(i) >= 0 {
                    val(&q.n, p)
                } else {
                    -TOLL - val(&q.h0, p)
                };
            assert!(l.turn[i] <= 7499259);
        }
        end[i] = Tail::new(o, q, l.e(i), k, v, l.tag(i) >= 0, true).adjust;
    }
    let totals = sweep::<5>(s.jobs, RAW, 32768, |lo, hi, counts| {
        for k in lo + 1..=hi {
            let [i, j, f] = l.raw(k);
            let g = f / 8;
            let [left, right] = if g < 48 {
                [l.prev(j), l.next(j)]
            } else {
                [l.next(j), l.prev(j)]
            };
            let a = [x(l.e(i)), l.e(l.next(i)), x(o.act(g, l.e(left)))];
            let b = [l.e(i), o.act(g, l.e(right)), x(l.e(l.prev(i)))];
            let keys = [a, b];
            let hot = l.tag(i) >= 0 && l.tag(j) >= 0;
            let ok = keys.iter().all(|t| t[0][0] == BL || o.face(*t));
            assert_eq!(ok, l.valid(k), "low eligibility {k}");
            counts[0] += 1;
            if !ok {
                continue;
            }
            counts[1] += 1;
            let mut add = 0;
            for (t, key) in keys.into_iter().enumerate() {
                if key[0][0] != BL {
                    continue;
                }
                let n = o.dir(key);
                let side = val(&q.z, n) + if hot { val(&q.dz, n) } else { 0 };
                let aa = l.at_turn(i, t);
                let bb = l.at_turn(j, t ^ usize::from(g < 48));
                assert!(l.marked(aa) && l.marked(bb));
                assert_eq!(
                    12 * side + 6 * (alpha[aa] + alpha[bb]) - 3 * Q,
                    l.field(2 * k + t)
                );
                add += side;
                counts[2] += 1;
            }
            let allowed = if f & 3 == 3 {
                counts[3] += 1;
                12 * (add + end[i] + end[j])
            } else {
                0
            };
            assert!(allowed >= 0 && allowed % 2 == 0);
            assert_eq!(allowed, l.grant(k), "grant {k}");
            counts[4] += u64::from(allowed > 0);
        }
    });
    assert_eq!(totals[1], 19354374);
    println!("Low contacts, eligible, marked sides, double marks, positive grants {totals:?}");
}
