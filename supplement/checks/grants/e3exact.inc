fn e3exact(d: &str, table: &str) {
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
    let rem = &roster(m, d, "ex140");
    let cap = sch::input(d, "ex140")
        .flat_map(|l| {
            let (h, ty) = sch::record(&l);
            let n = ty.len() / 2;
            let z = h[0] / n as i64 - 39000000 * UNIT;
            assert!(z >= 0);
            std::iter::repeat_n(z, n)
        })
        .collect::<Vec<_>>();
    let c = &Catalog::make(old, rem, &cap, true);
    let previous = &decode::<2, 4, _>(&format!("{d}/e3ghost.bin"), i32::from_le_bytes);
    let cost = &low
        .iter()
        .map(|&a| if a.u[0] == BL { 0 } else { old.corner(a) })
        .collect::<Vec<_>>();
    let inv = &invmap(m);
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
                        let (u, v, _w) = (a.v, bb.u, a.u);
                        let mut min = (previous[id][side] as i64 + 15849001) * UNIT;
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
                                let due = 6 * real + c.amount[t.id];
                                cap[2] += 1;
                                if due < min {
                                    min = due;
                                    cap[3] += 1;
                                }
                            }
                        }
                        let val = (min / UNIT).min(i32::MAX as i64) as i32;
                        assert!(
                            val >= previous[id][side],
                            "decrease {id} {side}: {} vs {val}",
                            previous[id][side]
                        );
                        if val == previous[id][side] {
                            cap[0] += 1;
                        }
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
