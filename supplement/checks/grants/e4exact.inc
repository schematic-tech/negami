fn e4exact(d: &str, table: &str) {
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

    let hot = rem
        .iter()
        .filter(|a| a.u[0] == BL)
        .map(|a| angle(m, [a.u, a.v]))
        .collect::<HashSet<_>>();
    let mut price = HashMap::<(Angle, bool), i64>::new();
    for row in sch::input(d, "ex140") {
        let (he, v) = sch::record(&row);
        let z = he[0] / ((v.len() / 2) as i64 * UNIT) - 39000000;
        let s = v.iter().step_by(2).copied().collect::<Vec<_>>();
        let y = v[1..].iter().step_by(2).copied().collect::<Vec<_>>();
        for [u, _, w] in wings(&m.d, &s, &y) {
            if u[2] == BL {
                let k = angle(m, [ex(u), w]);
                let on = he[1] >= 0;
                assert!(!on || hot.contains(&k));
                let g = price.entry((k, on)).or_insert(15849001);
                *g = (*g).min(z);
            }
        }
    }
    let price = &price;
    println!("prices {}", price.len());
    let sides = &decode::<2, 8, _>(&format!("{dir}/wide.sides"), i64::from_le_bytes);
    let grants = &decode::<1, 8, _>(&format!("{dir}/wide.grants"), i64::from_le_bytes);
    let edge = &edges(dir);
    let paths = "mkeys.all";
    let mut req = vec![];
    for path in paths.split_whitespace() {
        for line in BufReader::new(File::open(format!("{dir}/{path}")).unwrap()).lines() {
            let p: [usize; 7] = line
                .unwrap()
                .split_ascii_whitespace()
                .map(|s| s.parse().unwrap())
                .collect::<Vec<_>>()
                .try_into()
                .unwrap();
            req.push(p);
        }
    }
    assert_eq!(req.len(), 10055267);
    let get_step = |s: Key, t: Key, on: bool| {
        let key = angle(m, [s, t]);
        assert_eq!(s[0], BL);
        assert_eq!(t[0], BL);
        base_step(m, q, path, s, t)
            + if on {
                get(&f.q, key)
            } else {
                -TOLL - get(&f.b1, key)
            }
    };
    let fee = |u: Key, v: Key, w: Key, on: bool| {
        let id = roleq(m, [u, v, w]);
        get(&q.zz, id) + if on { get(&f.r, id) } else { 0 }
    };
    let oldfee = low
        .iter()
        .map(|a| {
            if a.u[0] == BL {
                get_step(a.u, a.v, a.tag >= 0)
            } else {
                0
            }
        })
        .collect::<Vec<_>>();
    let mut out = vec![[0i32; 4]; req.len()];
    let mut hist = [0usize; 111];
    let mut cap = [0usize; 5];
    let nr = 20;
    let width = out.len().div_ceil(nr);
    let req = &req;
    let hot = &hot;
    let oldfee = &oldfee;
    std::thread::scope(|t| {
        let mut all = vec![];
        for (bi, chunk) in out.chunks_mut(width).enumerate() {
            all.push(t.spawn(move || {
                let mut hist = [0usize; 111];
                let mut cap = [0usize; 5];
                for (j, dst) in chunk.iter_mut().enumerate() {
                    let id = bi * width + j;
                    let [i, p, s, l, g, r, h] = req[id];
                    *dst = [i as i32, p as i32, s as i32, 0];
                    let a = low[i];
                    let left = if g < 48 {
                        low[l]
                    } else {
                        low[b.prev[l]].reflect(m)
                    }
                    .map(m, g % 48);
                    let right = if h < 48 {
                        low[b.prev[r]]
                    } else {
                        low[r].reflect(m)
                    }
                    .map(m, h % 48);
                    assert_eq!(a.u, left.v, "{i} {p} {s} {l} {g} {r} {h}");
                    assert_eq!(right.u, a.v);
                    let u = right.v;
                    let v = left.u;
                    if u[3] != BL
                        && v[2] != BL
                        && !old
                            .slots
                            .fit
                            .contains(&m.frames([u[3], u[4], v[1], v[2]]).0)
                    {
                        cap[2] += 1;
                        continue;
                    }
                    let x = fee(a.u, a.v, left.u, a.tag >= 0 && left.tag >= 0);
                    let y = fee(right.u, right.v, a.u, a.tag >= 0 && right.tag >= 0);
                    let sign = |pt: usize| {
                        if pt % 2 == 0 || edge[pt / 2 + 1][2] >= 384 {
                            0
                        } else {
                            1
                        }
                    };
                    let (i0, i1) = (p / 2, s / 2);
                    assert_eq!(
                        sides[i0][sign(p)],
                        12 * x + 6 * (oldfee[a.id] + oldfee[left.id]) - 3 * QLOSS,
                        "p: {i} {p} {s} {l} {g} {r} {h}"
                    );
                    assert_eq!(
                        sides[i1][1 - sign(s)],
                        12 * y + 6 * (oldfee[a.id] + oldfee[right.id]) - 3 * QLOSS,
                        "s: {i} {p} {s} {l} {g} {r} {h}"
                    );
                    let base = QLOSS - x - y - oldfee[a.id] - oldfee[left.id] - oldfee[right.id];
                    let mut min = i64::MAX;
                    for ishot in [false, true] {
                        if ishot && !hot.contains(&angle(m, [u, v])) {
                            continue;
                        }
                        let raw = base
                            - get_step(u, v, ishot)
                            - fee(u, v, right.u, ishot && right.tag >= 0)
                            - fee(v, a.u, u, ishot && left.tag >= 0);
                        if ishot {
                            cap[0] += 1;
                            if raw < min {
                                cap[1] += 1;
                            }
                        }
                        if raw < 0 {
                            cap[3] += 1;
                        }
                        let gain = price
                            .get(&(angle(m, [u, v]), ishot))
                            .copied()
                            .unwrap_or(15849001);
                        min = min.min(raw.max(0) * 12 + gain * UNIT);
                    }
                    let lower = (min.max(0) + (grants[i0][0] + grants[i1][0]) / 2) / UNIT;
                    assert!(lower >= 0);
                    if grants[i0][0] + grants[i1][0] > 0 {
                        cap[4] += 1;
                    }
                    dst[3] = lower.min(i32::MAX as i64) as i32;
                    hist[(lower as usize / 1000000).min(110)] += 1;
                }
                (hist, cap)
            }));
        }
        for v in all {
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
