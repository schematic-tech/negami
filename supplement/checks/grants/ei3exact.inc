fn ei3exact(d: &str, table: &str) {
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

    let hi = &roster(m, d, "high");
    let hc = &Catalog::make(old, hi, &vec![0; hi.len()], true);
    let inv = &invmap(m);
    let prev = &decode::<4, 4, _>(&format!("{d}/ei3.bin"), i32::from_le_bytes);
    let mut runs = HashMap::<Angle, Vec<View>>::new();
    let mut costs = vec![0i64; low.len()];
    for &a in low {
        if a.u[0] == BL {
            continue;
        }
        let pos = directangle(m, [a.u, a.v]);
        let g = *m.best[first(a.u)]
            .iter()
            .find(|&&g| [act(m, a.u, g), act(m, a.v, g)] == pos)
            .unwrap();
        runs.entry(pos).or_default().push(a.map(m, g));
        costs[a.id] = old.corner(a);
    }
    let mut plans = vec![];
    let mut size = [0u64; 4];
    for (&[u, v], a) in &runs {
        let k = sg(m, v);
        let g = *m.best[first(v)]
            .iter()
            .find(|&&g| act(m, v, g) == k)
            .unwrap();
        for (side, cat) in [(2usize, c), (0, hc)] {
            for t in cat.forward.get(&k).into_iter().flatten() {
                let w = act(m, *t, inv[g]);
                let n = cat.at[&directangle(m, [v, w])].len();
                for (left, ear) in [(1usize, c), (0, hc)] {
                    let mask = left + side;
                    if mask == 0 {
                        continue;
                    }
                    if let Some(col) = ear.at.get(&directangle(m, [w, u])) {
                        let span = (a.len() * n * col.len()) as u64;
                        size[mask] += span;
                        plans.push((span, [u, v, w], mask));
                    }
                }
            }
        }
    }
    plans.sort_unstable_by(|a, b| b.0.cmp(&a.0));
    println!("plans {} total {size:?}", plans.len());
    let answers = prev
        .iter()
        .enumerate()
        .map(|(i, row)| {
            std::array::from_fn::<_, 4, _>(|j| {
                std::sync::atomic::AtomicI64::new(if j == 0 || low[i].u[0] == BL {
                    0
                } else {
                    (row[j] as i64 + 15849001) * UNIT
                })
            })
        })
        .collect::<Vec<_>>();
    let counts = run_tasks(24, plans.len(), |j, ans| {
        let (n, [u, v, w], mask) = plans[j];
        let a = &runs[&[u, v]];
        let (bc, cc) = (
            if mask & 1 == 1 { c } else { hc },
            if mask & 2 == 2 { c } else { hc },
        );
        let b = bc.options(m, inv, w, u);
        let cs = cc.options(m, inv, v, w);
        ans.trial += n;
        let joins = b
            .iter()
            .flat_map(|&l| cs.iter().map(move |&r| old.edge(l, r).unwrap_or(INF)))
            .collect::<Vec<_>>();
        for &row in a {
            let right = cs
                .iter()
                .map(|&r| old.edge(r, row).unwrap_or(INF))
                .collect::<Vec<_>>();
            let mut best = answers[row.id][mask].load(Ordering::Relaxed);
            for (l, &lh) in b.iter().enumerate() {
                let Some(pair) = old.edge(row, lh) else {
                    continue;
                };
                let v = pair + 2 * (TLOSS - costs[row.id] - bc.cost[lh.id]);
                for (r, rh) in cs.iter().enumerate() {
                    let done = joins[l * cs.len() + r];
                    if done == INF || right[r] == INF {
                        continue;
                    }
                    let raw = 6 * (v + done + right[r] - 2 * cc.cost[rh.id]);
                    assert!(raw >= 0);
                    assert!(
                        raw >= prev[row.id][mask] as i64 * UNIT,
                        "{} {} raw{} low{}",
                        row.id,
                        mask,
                        raw,
                        prev[row.id][mask]
                    );
                    let g = raw + bc.amount[lh.id] + cc.amount[rh.id];
                    best = best.min(g);
                    ans.valid += 1;
                }
            }
            answers[row.id][mask].fetch_min(best, Ordering::Relaxed);
        }
    });
    println!("valid {} attempted {}", counts.valid, counts.trial);
    let mut out = vec![];
    let mut stats = [[0usize; 3]; 4];
    for (i, row) in answers.into_iter().enumerate() {
        let a = row.map(|x| (x.into_inner() / UNIT).min(i32::MAX as i64) as i32);
        for j in 1..=3 {
            let d = a[j] - prev[i][j];
            assert!(d >= 0);
            stats[j][0] += usize::from(d > 0);
            stats[j][1] += usize::from(d > 10000000);
            stats[j][2] += usize::from(d >= 15849001);
        }
        out.push(a);
    }
    println!("stats {stats:?}");
    emit(&out, table, i32::to_le_bytes);
}
