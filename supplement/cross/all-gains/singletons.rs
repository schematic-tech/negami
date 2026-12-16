// Keep each low slot and each of the two caps throughout. For a fixed
// oriented triple, the lateral join between non-lows is independent of
// which low turn was chosen.
struct TestLow {
    id: usize,
    shape: Shape,
    price: V,
    cap: V,
    high: V,
    generic: [V; 3],
    priced: [V; 3],
    explicit: [V; 3],
}
struct Filled {
    item: Term,
    h: V,
    e: V,
    active: bool,
}
impl Triangle<'_> {
    fn choices(&self, r: &Root) -> Vec<Filled> {
        let [u, v, _] = r.key;
        let o = self.o;
        let (row, f) = self.index.lookup(o, [u, v]);
        row.iter()
            .map(|t| Filled {
                item: r.term(o, self.q, t.shape.mapped(o, f)),
                h: t.h,
                e: t.e,
                active: t.shape.t >= 0,
            })
            .collect()
    }
    fn singleton_checks(&self, jobs: usize) {
        let o = self.o;
        let q = self.q;
        let low = self.low;
        let all = itasks(&Search {
            o,
            low,
            d: self.d,
            jobs,
        });
        let start = starts(&all, |a, b| a.0 == b.0);
        println!(
            "I low step groups {} on {} turns",
            start.len() - 1,
            all.len()
        );
        let hh = binary(self.d, "valHHfull.bin", 8 * LOW);
        let ei = binary(self.d, "ei3.bin", 16 * LOW);
        let ex = binary(self.d, "ei3exact.bin", 16 * LOW);
        let minimum = std::sync::atomic::AtomicI64::new(EMPTY);
        let counts = sweep::<16>(jobs, start.len() - 1, 8, |lo, hi, stats| {
            let mut margin = EMPTY;
            for job in lo..hi {
                let block = &all[start[job]..start[job + 1]];
                let [u, v] = block[0].0;
                let mut cases = block
                    .iter()
                    .map(|&(_, id, f)| {
                        let price = low.turn[id];
                        TestLow {
                            id,
                            shape: self.index.low[id].mapped(o, f),
                            price,
                            cap: 103 + (price.max(0) + 1) / 2,
                            high: SENT - U * price,
                            generic: [EMPTY; 3],
                            priced: [EMPTY; 3],
                            explicit: [EMPTY; 3],
                        }
                    })
                    .collect::<Vec<_>>();
                for &[l, r] in &o.extension[v[5] as usize] {
                    let w = [v[4], v[5], l, r, u[0], u[1]];
                    let key = [u, v, w];
                    if !o.face(key) {
                        continue;
                    }
                    assert!(o.consistent([v, w]) && o.consistent([w, u]));
                    stats[0] += 1;
                    stats[1] += cases.len() as u64;
                    let ([a, b, c], base) = self.roots(key);
                    let cb = b.cold(o, q);
                    let cc = c.cold(o, q);
                    let next = self.choices(&b);
                    let prev = self.choices(&c);
                    stats[2] += (next.len() * prev.len()) as u64;
                    stats[3] += (cases.len() * next.len() * prev.len()) as u64;
                    let mut joins = Vec::with_capacity(next.len() * prev.len());
                    for p in &prev {
                        for n in &next {
                            joins.push(
                                c.credit(o, q, p.item.incoming, n.item.outgoing)
                                    .unwrap_or(EMPTY),
                            );
                        }
                    }
                    let mut nknown = Vec::with_capacity(next.len());
                    for t in &mut cases {
                        let x = a.term(o, q, t.shape);
                        let work = base + x.weight;
                        t.generic[2] = t.generic[2].min((work + cb + cc).max(0));
                        nknown.clear();
                        for n in &next {
                            let cost = b
                                .credit(o, q, n.item.incoming, x.outgoing)
                                .map(|p| p + n.item.weight);
                            nknown.push(cost.unwrap_or(EMPTY));
                            let Some(known) = cost else { continue };
                            // The previous position is a generic cold exterior.
                            let value = (work + known + cc).max(0);
                            if n.h != EMPTY {
                                t.generic[0] = t.generic[0].min(value);
                            }
                            if n.e != EMPTY && n.active {
                                t.generic[2] = t.generic[2].min(value);
                            }
                        }
                        for (i, p) in prev.iter().enumerate() {
                            let Some(grant) = a.credit(o, q, x.incoming, p.item.outgoing) else {
                                continue;
                            };
                            let partial = work + p.item.weight + grant;
                            let value = (partial + cb).max(0);
                            if p.h != EMPTY {
                                t.generic[1] = t.generic[1].min(value);
                            }
                            if p.e != EMPTY && p.active {
                                t.generic[2] = t.generic[2].min(value);
                            }
                            let row = &joins[i * next.len()..(i + 1) * next.len()];
                            for (j, n) in next.iter().enumerate() {
                                if nknown[j] == EMPTY || row[j] == EMPTY {
                                    continue;
                                }
                                let raw = partial + nknown[j] + row[j];
                                assert!((0..SENT).contains(&raw));
                                if n.h != EMPTY && p.h != EMPTY {
                                    let least = n.h.min(p.h);
                                    let excess = raw + (2 * least - t.price - 103) * U;
                                    assert!(excess >= 0);
                                    margin = margin.min(excess);
                                    let paid = raw + U * (n.h.min(t.cap) + p.h.min(t.cap));
                                    // Even after both capped payments, an
                                    // admitted value precedes the empty case.
                                    assert!(paid < SENT);
                                    t.high = t.high.min(paid - U * t.price);
                                    stats[4] += 1;
                                }
                                if n.h != EMPTY && p.e != EMPTY {
                                    t.priced[0] = t.priced[0].min(raw);
                                    t.explicit[0] = t.explicit[0].min(raw + p.e);
                                    if p.active {
                                        t.generic[0] = t.generic[0].min(raw);
                                    }
                                    stats[5] += 1;
                                }
                                if n.e != EMPTY && p.h != EMPTY {
                                    t.priced[1] = t.priced[1].min(raw);
                                    t.explicit[1] = t.explicit[1].min(raw + n.e);
                                    if n.active {
                                        t.generic[1] = t.generic[1].min(raw);
                                    }
                                    stats[6] += 1;
                                }
                                if n.e != EMPTY && p.e != EMPTY {
                                    t.priced[2] = t.priced[2].min(raw);
                                    t.explicit[2] = t.explicit[2].min(raw + n.e + p.e);
                                    if n.active && p.active {
                                        t.generic[2] = t.generic[2].min(raw);
                                    }
                                    stats[7] += 1;
                                }
                            }
                        }
                    }
                }
                for t in cases {
                    let i = t.id;
                    assert_eq!(t.high, i64_at(&hh, i), "HH {i}");
                    assert!(t.high >= U * (103 + (-t.price).max(0)));
                    stats[8] += 1;
                    stats[9] += u64::from(t.high == SENT - t.price * U);
                    for j in 0..3 {
                        let generic = (t.generic[j] / U).min(MAX32);
                        let exact = (t.explicit[j] / U).min(generic + BETA).min(MAX32);
                        let pos = 4 * i + 1 + j;
                        assert!(
                            generic * U <= t.priced[j],
                            "I generic bound {i} mask {}",
                            j + 1
                        );
                        assert_eq!(generic, i32_at(&ei, pos), "I ghost {i} mask {}", j + 1);
                        assert_eq!(exact, i32_at(&ex, pos), "I exterior {i} mask {}", j + 1);
                        stats[10 + j] += u64::from(t.generic[j] == EMPTY);
                        stats[13 + j] += u64::from(exact == generic + BETA);
                    }
                }
            }
            minimum.fetch_min(margin, Relaxed);
        });
        assert_eq!(counts[8], 617418);
        assert_eq!(minimum.load(Relaxed), 1368);
        println!("I least high cap excess {}", minimum.load(Relaxed));
        println!(
            "I triples, expanded, lateral joins, products {:?}",
            &counts[..4]
        );
        println!("I accepted by mask {:?}", &counts[4..8]);
        println!(
            "I compared, no HH, no generic by exterior mask, fallback by mask {:?}",
            &counts[8..]
        );
    }
}
