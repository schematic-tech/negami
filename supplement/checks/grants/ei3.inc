fn ei3(d: &str, table: &str) {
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

    let hi = &roster(m, d, "high");
    let hc = &Catalog::make(old, hi, &vec![0; hi.len()], true);
    let mut out_w = vec![vec![(BL, BL)]; N];
    for (e, row) in out_w.iter_mut().enumerate() {
        for r in 0..N {
            for &z in m.options(e as u16, r as u16) {
                row.push((r as u16, z));
            }
        }
    }
    let out_w = &out_w;
    let mut out = vec![[0i32; 4]; low.len()];
    let mut hist = [[0usize; 111]; 3];
    let mut cap = [0usize; 8];
    let nr = 24;
    let width = out.len().div_ceil(nr);
    std::thread::scope(|t| {
        let mut queue = vec![];
        for (bi, part) in out.chunks_mut(width).enumerate() {
            queue.push(t.spawn(move || {
                let mut hist = [[0usize; 111]; 3];
                let mut cap = [0usize; 8];
                for (j, dst) in part.iter_mut().enumerate() {
                    let id = bi * width + j;
                    if b.x[id] == i64::MIN || low[id].u[0] == BL {
                        continue;
                    }

                    let mut best = [INF; 4];
                    let mut known = [vec![], vec![]];
                    let x = low[id];
                    for &(l, r) in &out_w[x.v[5] as usize] {
                        let w = [x.v[4], x.v[5], l, r, x.u[0], x.u[1]];
                        if !possible(m, &old.slots.fit, x.v, w)
                            || !possible(m, &old.slots.fit, w, x.u)
                        {
                            continue;
                        }
                        let [u, v] = [x.u, x.v];
                        let cold = |u, v, w| {
                            base_step(m, q, path, u, v) - get(&f.y, angle(m, [u, v]))
                                + get(&q.jj, rooted(m, [u, v, w]))
                        };
                        let term = 2
                            * (TLOSS
                                - cost[x.id]
                                - cold(v, w, u)
                                - cold(w, u, v)
                                - get(&q.ff, roleq(m, [u, v, w]))
                                - get(&q.ff, roleq(m, [v, w, u]))
                                - get(&q.ff, roleq(m, [w, u, v]))
                                - get(&q.alpha, armkey(m, [u, v, w, x.l]))
                                - get(
                                    &q.alpha,
                                    armkey(m, [rev(m, v), rev(m, u), rev(m, w), flip(&m.d, x.r)]),
                                ));
                        cap[0] += 1;
                        best[3] = best[3].min(term.max(0));
                        known[0].push(w);
                        known[1].push(rev(m, w));
                    }
                    for side in 0..2 {
                        let a = if side == 0 { x } else { x.reflect(m) };
                        let mask = 2 - side;
                        for &t in &known[side] {
                            for high in [true, false] {
                                let cat = if high { hc } else { c };
                                let field = if high { mask } else { 3 };
                                if best[field] == 0 {
                                    continue;
                                }
                                for bb in cat.options(m, inv, t, a.u) {
                                    cap[1 + usize::from(high)] += 1;
                                    let Some(credit) = old.edge(a, bb) else {
                                        continue;
                                    };
                                    let base = credit + 2 * (TLOSS - cost[a.id] - cat.cost[bb.id]);
                                    let (u, v, w) = (a.v, bb.u, a.u);
                                    let mut min = (base
                                        - 2 * (base_step(m, q, path, u, v)
                                            - get(&f.y, angle(m, [u, v]))
                                            + get(&q.jj, rooted(m, [u, v, w]))
                                            + get(&q.ff, roleq(m, [u, v, w]))
                                            + get(&q.ff, roleq(m, [v, w, u]))
                                            + get(&q.alpha, armkey(m, [v, w, u, bb.l]))
                                            + get(
                                                &q.alpha,
                                                armkey(
                                                    m,
                                                    [
                                                        rev(m, u),
                                                        rev(m, w),
                                                        rev(m, v),
                                                        flip(&m.d, a.r),
                                                    ],
                                                ),
                                            )))
                                    .max(0);
                                    if min > 0 {
                                        for t in c.options(m, inv, u, v) {
                                            cap[3] += 1;
                                            let Some(bc) = old.edge(bb, t) else {
                                                continue;
                                            };
                                            let Some(ca) = old.edge(t, a) else {
                                                continue;
                                            };
                                            let real = base + bc + ca - 2 * c.cost[t.id];
                                            assert!(real >= 0);
                                            cap[4] += 1;
                                            if real < min {
                                                min = real;
                                                cap[5] += 1;
                                            }
                                        }
                                    }
                                    best[field] = best[field].min(min);
                                }
                            }
                        }
                    }
                    for j in 1..=3 {
                        let val = if best[j] >= INF {
                            i32::MAX
                        } else {
                            (6 * best[j] / UNIT).min(i32::MAX as i64) as i32
                        };
                        dst[j] = val;
                        hist[j - 1][(val as usize / 1000000).min(110)] += 1;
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
            for j in 0..3 {
                for i in 0..111 {
                    hist[j][i] += h[j][i];
                }
            }
        }
    });
    println!("caps {cap:?}");
    for (i, h) in hist.iter().enumerate() {
        println!(
            "mask{} total {} zero {} ten {} high {}",
            i + 1,
            h.iter().sum::<usize>(),
            h[0],
            h[10..].iter().sum::<usize>(),
            h[110]
        );
    }
    emit(&out, table, i32::to_le_bytes);
}
