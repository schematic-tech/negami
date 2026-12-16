use std::sync::atomic::AtomicI64;
fn main() {
    use std::io::{BufWriter, Write};
    let dir = &std::env::args().nth(1).unwrap();
    let m = &Map::new();
    let q = &Terms::read(
        m,
        "supplement/certificate/initial/prices.txt",
        &format!("{dir}/initial.txt"),
    );
    let path = &Path::build(m, q);
    let f = &Offers::read(m, dir);
    let old = &InitialLedger {
        m,
        q,
        path,
        f,
        slots: SlotMap {
            by: HashMap::new(),
            inv: invmap(m),
            fit: four::prepare().terms().iter().copied().collect(),
        },
    };
    let low = roster(m, dir, "below");
    let high = roster(m, dir, "high.txt");
    let hp = sch::input(dir, "donor")
        .map(|s| s.parse::<i64>().unwrap() * UNIT)
        .collect::<Vec<_>>();
    assert_eq!(high.len(), hp.len());
    let many = Catalog::make(old, &high, &hp, true);
    drop(high);
    let inv = invmap(m);
    let parts = levels(dir);
    let slots = sch::input(dir, "slots")
        .map(|s| {
            s.split_ascii_whitespace()
                .next()
                .unwrap()
                .parse::<i64>()
                .unwrap()
        })
        .collect::<Vec<_>>();
    let mut requests = vec![];
    visit(dir, |_, [letter, _, i, mask, _, s, t]| {
        if letter != i32::from(b'I') || mask != 0 {
            return;
        }
        let i = i as usize;
        if low[i].u[0] == BL {
            return;
        }
        let p = s.max(t);
        let n = s.min(t);
        assert!(p > 0 && n < 0);
        let pa = (p - 1) as usize;
        let pb = (-n - 1) as usize;
        let (u, yes, l) = parts[&pa];
        let (_, no, r) = parts[&pb];
        assert!(i == u && yes && !no);
        assert_ne!(l, VOID);
        assert_eq!(ex(l), r);
        requests.push((i, pa, pb, r));
    });
    requests.sort_unstable_by_key(|v| (v.1, v.2));
    let mut index = std::collections::BTreeMap::new();
    for (j, &(i, _, _, w)) in requests.iter().enumerate() {
        let a = low[i];
        index.entry([a.u, a.v, w]).or_insert_with(Vec::new).push(j);
    }
    let tasks = index.into_iter().collect::<Vec<_>>();
    let result = (0..requests.len())
        .map(|_| AtomicI64::new(INF))
        .collect::<Vec<_>>();
    println!(
        "Requests {} distinct observed triangles {}",
        requests.len(),
        tasks.len()
    );
    let stats = run_tasks(5, tasks.len(), |j, stat| {
        let ([u, v, w], ids) = &tasks[j];
        let b = many.options(m, &inv, *w, *u);
        let c = many.options(m, &inv, *v, *w);
        assert!(!b.is_empty() && !c.is_empty());
        let bc = b
            .iter()
            .flat_map(|&l| {
                c.iter().map(move |&r| {
                    old.edge(l, r)
                        .map(|e| {
                            assert!(e < INF);
                            e
                        })
                        .unwrap_or(INF)
                })
            })
            .collect::<Vec<_>>();
        for &index in ids {
            let i = requests[index].0;
            let a = low[i];
            let ac = old.corner(a);
            let ca = c
                .iter()
                .map(|&r| {
                    old.edge(r, a)
                        .map(|e| {
                            assert!(e < INF);
                            e
                        })
                        .unwrap_or(INF)
                })
                .collect::<Vec<_>>();
            let cap = (103 + (slots[i].max(0) + 1) / 2) * UNIT;
            let mut min = INF;
            stat.trial += (b.len() * c.len()) as u64;
            for (bi, &p) in b.iter().enumerate() {
                let Some(ab) = old.edge(a, p) else {
                    continue;
                };
                let fixed = ab + 2 * (TLOSS - ac - many.cost[p.id]);
                for (ci, &q) in c.iter().enumerate() {
                    let crossing = bc[bi * c.len() + ci];
                    if crossing == INF || ca[ci] == INF {
                        continue;
                    }
                    let twice = fixed + crossing + ca[ci] - 2 * many.cost[q.id];
                    assert!(twice >= 0);
                    stat.valid += 1;
                    let net = 6 * twice + cap.min(many.amount[p.id]) + cap.min(many.amount[q.id])
                        - slots[i] * UNIT;
                    assert!(net < INF);
                    min = min.min(net);
                }
            }
            result[index].store(min, Ordering::Relaxed);
        }
    });
    let mut file = BufWriter::new(File::create(format!("{dir}/chord.bin")).unwrap());
    let mut absent = 0;
    let mut least = INF;
    for (i, (_, p, q, _)) in requests.into_iter().enumerate() {
        let r = result[i].load(Ordering::Relaxed);
        absent += usize::from(r == INF);
        least = least.min(r);
        for t in [p as i64, q as i64, r] {
            file.write_all(&t.to_le_bytes()).unwrap();
        }
    }
    file.flush().unwrap();
    println!(
        "Pairs {} accepted {} absent {absent} minimum {least}",
        stats.trial, stats.valid
    );
}
