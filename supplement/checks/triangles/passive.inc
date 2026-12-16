// I(H,H) raw bounds for every low turn. Use all high extensions of each
// low angle, and retain separate minima before applying the low cap.
use std::sync::atomic::AtomicI64;
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    assert_eq!(args.len(), 4, "directory output jobs");
    let dir = &args[1];
    let jobs = args[3].parse().unwrap();
    assert!((1..=24).contains(&jobs));
    let m = &Map::new();
    let f = &Offers::read(m, dir);
    let q = &Terms::read(
        m,
        "supplement/certificate/initial/prices.txt",
        &format!("{dir}/initial.txt"),
    );
    let path = &Path::build(m, q);
    let old = &InitialLedger {
        m,
        f,
        q,
        path,
        slots: SlotMap {
            fit: four::prepare().terms().iter().copied().collect(),
        },
    };
    let low_rows = roster(m, dir, "low");
    let high_rows = roster(m, dir, "high");
    let donors = sch::input(dir, "donor")
        .map(|s| s.parse::<i64>().unwrap())
        .collect::<Vec<_>>();
    let x = sch::input(dir, "slots")
        .map(|s| sch::row::<2>(&s)[0])
        .collect::<Vec<_>>();
    assert_eq!(low_rows.len(), 654907);
    assert_eq!(high_rows.len(), 3463089);
    assert_eq!(x.len(), low_rows.len());
    assert_eq!(donors.len(), high_rows.len());
    assert!(
        high_rows
            .iter()
            .zip(&donors)
            .all(|(p, &y)| y >= if p.u[0] == BL { 9100000 } else { 4100000 })
    );
    let low = Catalog::make(old, &low_rows, &x, false);
    let high = Catalog::make(old, &high_rows, &donors, true);
    drop(high_rows);
    let mut classes = HashMap::new();
    let key = |t: View| (rbill(m, [t.l, t.u, t.v, t.r]), t.tag);
    for row in low.at.values() {
        for &t in row {
            if let Some(id) = classes.insert(key(t), t.id) {
                assert_eq!(id, t.id);
            }
        }
    }
    assert_eq!(classes.len(), low.cost.len());
    let mut plans = vec![];
    for &[u, v] in low.at.keys() {
        let h = sg(m, v);
        let Some(list) = high.forward.get(&h) else {
            continue;
        };
        let g = *m.best[first(v)]
            .iter()
            .find(|&&j| act(m, v, j) == h)
            .unwrap();
        let inv = invmap(m)[g];
        for &r in list {
            let w = act(m, r, inv);
            if high.at.contains_key(&directangle(m, [w, u])) {
                plans.push([u, v, w]);
            }
        }
    }
    plans.sort_unstable();
    assert_eq!(plans.len(), 197121);
    let inv = &invmap(m);
    let minima = (0..low.cost.len())
        .map(|_| std::array::from_fn::<_, 3, _>(|_| AtomicI64::new(INF)))
        .collect::<Vec<_>>();
    let b = run_tasks(jobs, plans.len(), |j, ans| {
        let [u, v, w] = plans[j];
        let left = high.options(m, inv, w, u);
        let right = high.options(m, inv, v, w);
        let hh = left
            .iter()
            .map(|&a| right.iter().map(|&b| old.edge(a, b)).collect::<Vec<_>>())
            .collect::<Vec<_>>();
        for &p in &low.at[&[u, v]] {
            ans.trial += (left.len() * right.len()) as u64;
            let right_edges = right.iter().map(|&b| old.edge(b, p)).collect::<Vec<_>>();
            for (i, &a) in left.iter().enumerate() {
                let Some(pa) = old.edge(p, a) else { continue };
                let start = 2 * (TLOSS - low.cost[p.id] - high.cost[a.id]) + pa;
                for (k, &b) in right.iter().enumerate() {
                    let (Some(ab), Some(bp)) = (hh[i][k], right_edges[k]) else {
                        continue;
                    };
                    let twice = start + ab + bp - 2 * high.cost[b.id];
                    assert!(twice >= 0);
                    let l = high.amount[a.id];
                    let r = high.amount[b.id];
                    let base = 6 * twice;
                    for (slot, value) in minima[p.id].iter().zip([
                        base,
                        base + UNIT * l.min(r),
                        base + UNIT * (l + r),
                    ]) {
                        if value < slot.load(Ordering::Relaxed) {
                            slot.fetch_min(value, Ordering::Relaxed);
                        }
                    }
                    ans.record(twice, low.amount[p.id] - 2 * l.min(r));
                }
            }
        }
    });
    b.print("LHH");
    assert_eq!(
        (b.trial, b.valid, b.margin),
        (587453464, 304116406, 318537432)
    );
    let mut out = Vec::new();
    let mut none = 0;
    let mut marked = 0;
    let mut least = i64::MAX;
    for (&p, &value) in low_rows.iter().zip(&x) {
        if p.u[0] == BL {
            marked += 1;
            out.extend(0i64.to_le_bytes());
            continue;
        }
        let idx = classes[&key(p)];
        let [a, b, c] = minima[idx].each_ref().map(|s| s.load(Ordering::Relaxed));
        if a == INF {
            none += 1
        }
        let cap = (103 + half(value.max(0))) * UNIT;
        let z = c.min(b + cap).min(a + 2 * cap) - value * UNIT;
        assert!(z >= (103 + (-value).max(0)) * UNIT);
        least = least.min(z);
        out.extend(z.to_le_bytes());
    }
    println!(
        "slots {} marked {marked} missing {none} least {least}",
        out.len() / 8
    );
    std::fs::write(&args[2], out).unwrap();
    println!("PASS");
}
