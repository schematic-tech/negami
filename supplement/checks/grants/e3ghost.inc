fn e3ghost(d: &str, table: &str) {
    let dir = d;
    let m = &Map::new();
    let f = &Offers::read(m, d);
    let q = &Terms::read(
        m,
        "supplement/certificate/initial/prices.txt",
        &format!("{d}/initial.txt"),
    );
    let path = &Path::build(m, q);
    let old = &InitialLedger {
        m,
        q,
        path,
        f,
        slots: SlotMap {
            fit: four::prepare().terms().iter().copied().collect(),
        },
    };
    let b = &sch::Book::read(d);
    let low = &roster(m, d, "low");
    let rem = &roster(m, d, "outside-active");
    let c = &Catalog::make(old, rem, &vec![0; rem.len()], true);
    let cost = &low
        .iter()
        .map(|&a| if a.u[0] == BL { 0 } else { old.corner(a) })
        .collect::<Vec<_>>();
    let inv = &invmap(m);
    let mut partners = HashMap::<Angle, Vec<Key>>::new();
    for &[e, l, r] in q.p.keys() {
        for [e, l, r] in [[e, l, r], [e, r, l].map(|x| flip(&m.d, x))] {
            let a = directangle(m, [e, l]);
            for &g in &m.best[first(e)] {
                if [e, l].map(|x| act(m, x, g)) == a {
                    partners.entry(a).or_default().push(act(m, r, g));
                }
            }
        }
    }
    for p in partners.values_mut() {
        p.sort_unstable();
        p.dedup();
    }

    let ghost = &|u: Key, v: Key, w: Key, l: Key| {
        let paid =
            q.p.get(&name(m, [ex(u), l, v]))
                .copied()
                .unwrap_or(-get(&q.limit, nx(m, ex(u))));
        let mut low = get(&q.limit, nx(m, u)) - paid
            + get(&q.ff, roleq(m, [u, v, w]))
            + get(&q.alpha, armkey(m, [u, v, w, l]));
        low = low.max(0);
        if low == 0 {
            return 0;
        }
        let h = directangle(m, [u, ex(w)]);
        if let Some(possible) = partners.get(&h) {
            let g = *m.best[first(u)]
                .iter()
                .find(|&&g| [act(m, u, g), act(m, ex(w), g)] == h)
                .unwrap();
            for &c in possible {
                if let Some(s) = old.slots.reserve(m, q, [u, v, w, l, act(m, c, inv[g])]) {
                    low = low.min(s);
                    if low == 0 {
                        break;
                    }
                }
            }
        }
        if u[2] == BL { 2 * low } else { low }
    };

    let edge = &edges(dir);
    let mut out = vec![[0i32; 2]; edge.len() - 1];
    assert_eq!(out.len(), 28997079);
    let mut hist = [0usize; 111];
    let mut cap = [0usize; 4];
    let nr = 24;
    let width = out.len().div_ceil(nr);
    std::thread::scope(|t| {
        let mut queue = vec![];
        for (bi, part) in out.chunks_mut(width).enumerate() {
            queue.push(t.spawn(move || {
                let mut hist = [0usize; 111];
                let mut cap = [0usize; 4];
                for (j, dst) in part.iter_mut().enumerate() {
                    let id = bi * width + j;
                    if id == 0 {
                        continue;
                    }

                    let [i, j, bits] = edge[id + 1].map(|k| k as usize);
                    let g = bits / 8;
                    for side in 0..2 {
                        if bits & (2 >> side) != 0 {
                            continue;
                        }
                        let after = side == 0;
                        let second = after == (g >= 48);
                        let a = if after {
                            low[i]
                        } else {
                            low[b.prev[i]].reflect(m)
                        };
                        let v = if second {
                            low[j].reflect(m)
                        } else {
                            low[b.prev[j]]
                        };
                        let bb = v.map(m, g % 48);
                        assert_eq!(a.u, bb.v);
                        assert_ne!(a.u[0], BL);
                        let Some(credit) = old.edge(a, bb) else {
                            continue;
                        };
                        let base = credit + 2 * (TLOSS - cost[a.id] - cost[bb.id]);
                        let (u, v, w) = (a.v, bb.u, a.u);
                        let mut min = base
                            - 2 * (base_step(m, q, path, u, v) - get(&f.y, angle(m, [u, v]))
                                + get(&q.jj, rooted(m, [u, v, w]))
                                + get(&q.ff, roleq(m, [u, v, w]))
                                + get(&q.ff, roleq(m, [v, w, u]))
                                + get(&q.alpha, armkey(m, [v, w, u, bb.l]))
                                + get(
                                    &q.alpha,
                                    armkey(m, [rev(m, u), rev(m, w), rev(m, v), flip(&m.d, a.r)]),
                                ));
                        min += ghost(v, w, u, bb.l)
                            + ghost(rev(m, u), rev(m, w), rev(m, v), flip(&m.d, a.r));
                        if min < 0 {
                            cap[0] += 1;
                            min = 0;
                        }
                        if min > 0 {
                            for t in c.options(m, inv, u, v) {
                                cap[1] += 1;
                                let Some(bc) = old.edge(bb, t) else {
                                    continue;
                                };
                                let Some(ca) = old.edge(t, a) else {
                                    continue;
                                };
                                let real = base + bc + ca - 2 * c.cost[t.id];
                                assert!(real >= 0);
                                cap[2] += 1;
                                if real < min {
                                    min = real;
                                    cap[3] += 1;
                                }
                            }
                        }
                        let val = (6 * min / UNIT).min(i32::MAX as i64) as i32;
                        if bits & 4 != 0 && side == 1 {
                            assert_eq!(val, dst[0], "fixed {id}");
                        }
                        dst[side] = val;
                        hist[(val as usize / 1000000).min(110)] += 1;
                    }
                }
                (hist, cap)
            }));
        }
        for v in queue {
            let (h, c) = v.join().unwrap();
            for i in 0..c.len() {
                cap[i] += c[i];
            }
            for i in 0..h.len() {
                hist[i] += h[i];
            }
        }
    });
    println!(
        "caps {cap:?} hist {hist:?} total {}",
        hist.iter().sum::<usize>()
    );
    emit(&out, table, i32::to_le_bytes);
}
