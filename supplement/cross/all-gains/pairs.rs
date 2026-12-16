// For each oriented triangle with one unfilled corner, every pair of
// low turns in this group asks for the same list of completions.
// A radial join sees only its two facing flanks and their tags.
impl Triangle<'_> {
    fn pair_checks(&self, jobs: usize) {
        let o = self.o;
        let q = self.q;
        let l = self.low;
        let all = pjobs(&Search {
            o,
            low: l,
            d: self.d,
            jobs,
        });
        let start = starts(&all, |i, j| i.key == j.key);
        let first = binary(self.d, "e3ghost.bin", 8 * (RAW + 1));
        let exact = binary(self.d, "e3exact.bin", 8 * (RAW + 1));
        let htable = binary(self.d, "minhighfull.bin", 16 * (RAW + 1));
        let partners = Ghost::new(o, q);
        println!(
            "P oriented triangles {} on {} sides",
            start.len() - 1,
            all.len()
        );
        let least = std::sync::atomic::AtomicI64::new(EMPTY);
        let counts = sweep::<12>(jobs, start.len() - 1, 24, |lo, hi, stats| {
            let mut margin = EMPTY;
            for job in lo..hi {
                let block = &all[start[job]..start[job + 1]];
                let k = block[0].key;
                let [u, v, _] = k;
                assert!(o.face(k));
                let ([a, b, c], base) = self.roots(k);
                let cold = a.cold(o, q);
                let list = self.index.list([u, v]);
                let n = list
                    .iter()
                    .map(|r| a.term(o, q, r.shape))
                    .collect::<Vec<_>>();
                let mut left = Map::new();
                let mut right = Map::new();
                stats[0] += list.len() as u64;
                stats[1] += (list.len() * block.len()) as u64;
                for entry in block {
                    let raw = entry.code as usize;
                    let index = raw / 2;
                    let side = raw % 2;
                    let [i, j, flags] = l.raw(index);
                    let f = flags / 8;
                    let other = side ^ usize::from(f < 48);
                    let p = entry.permutation as usize;
                    let t = l.at_turn(i, side);
                    let z = l.at_turn(j, other);
                    let x1 = self.index.low[t].mapped(o, p);
                    let x2 = self.index.low[z].mapped(o, f).mapped(o, p);
                    let (m, r) = if side == 0 { (x2, x1) } else { (x1, x2) };
                    let d = b.term(o, q, m);
                    let e = c.term(o, q, r);
                    let back = c
                        .credit(o, q, e.incoming, d.outgoing)
                        .expect("eligible low contact");
                    // Confirm the internal side in the original signed array.
                    let field = 12 * (c.root + e.incoming.arm + d.outgoing.arm) - back
                        + 6 * (m.alpha + r.alpha)
                        - 4 * T;
                    assert_eq!(field, l.field(raw), "P internal {raw}");
                    let work = base + d.weight + e.weight + back;
                    let (gl, lc) = left.entry(d.incoming).or_insert_with(|| {
                        stats[2] += n.len() as u64;
                        let g = partners.credit(o, q, b.key, d.incoming);
                        let v = n
                            .iter()
                            .map(|t| b.credit(o, q, d.incoming, t.outgoing).unwrap_or(EMPTY))
                            .collect::<Vec<_>>();
                        (g, v)
                    });
                    let (gr, rc) = right.entry(e.outgoing).or_insert_with(|| {
                        stats[3] += n.len() as u64;
                        let mut h = e.outgoing;
                        h.flank = o.i(h.flank);
                        let g = partners.credit(o, q, o.mirror_f(a.key), h);
                        let v = n
                            .iter()
                            .map(|t| a.credit(o, q, t.incoming, e.outgoing).unwrap_or(EMPTY))
                            .collect::<Vec<_>>();
                        (g, v)
                    });
                    let mut generic = (work + cold + *gl + *gr).max(0);
                    let mut high = SENT;
                    let mut ext = EMPTY;
                    let supplied = i32_at(&first, raw);
                    let tag = l.fee[index].1;
                    let y = l.tagged(i, side, tag) + l.tagged(j, other, tag) + l.xd(index, side);
                    for (ix, t) in list.iter().enumerate() {
                        if lc[ix] == EMPTY || rc[ix] == EMPTY {
                            continue;
                        }
                        let value = work + n[ix].weight + lc[ix] + rc[ix];
                        assert!((0..SENT).contains(&value));
                        if t.e != EMPTY || t.shape.t < 0 {
                            // Test the same generic bound also on cold high
                            // presentations as extra cases.
                            assert!(supplied * U <= value, "P generic bound {raw}");
                        }
                        if t.h != EMPTY {
                            high = high.min(value);
                            let excess = value + (t.h - y - 103) * U;
                            assert!(excess >= 0, "P high cap {raw}");
                            margin = margin.min(excess);
                            stats[4] += 1;
                        }
                        if t.e != EMPTY {
                            ext = ext.min(value + t.e);
                            stats[5] += 1;
                            if t.shape.t >= 0 {
                                generic = generic.min(value);
                                stats[6] += 1;
                            }
                        }
                    }
                    let generic = (generic / U).min(MAX32);
                    let exact_value = (ext / U).min(generic + BETA).min(MAX32);
                    assert_eq!(generic, supplied, "P ghost {raw}");
                    assert_eq!(exact_value, i32_at(&exact, raw), "P exterior {raw}");
                    assert_eq!(high, i64_at(&htable, raw), "P high {raw}");
                    stats[7] += 1;
                    stats[8] += u64::from(high == SENT);
                    stats[9] += u64::from(ext == EMPTY);
                    stats[10] += u64::from(generic + BETA == exact_value);
                    stats[11] += u64::from(i == j);
                }
            }
            least.fetch_min(margin, Relaxed);
        });
        assert_eq!(counts[7], 31_800_119);
        assert_eq!(least.load(Relaxed), 12);
        println!("P least high cap excess {}", least.load(Relaxed));
        println!(
            "P candidates, products, two radial lists {:?}",
            &counts[..4]
        );
        println!(
            "P accepted high, exterior, active exterior {:?}",
            &counts[4..7]
        );
        println!(
            "P compared, no high, no listed/active exterior, fallback, coincident {:?}",
            &counts[7..]
        );
    }
}
