pub fn compute(z: &super::Setup, net: &super::Net, out: &mut super::Tape) {
    use super::{SCALE, VOID};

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

    let slots = sch::input(dir, "slots")
        .map(|s| {
            s.split_ascii_whitespace()
                .next()
                .unwrap()
                .parse::<i64>()
                .unwrap()
        })
        .collect::<Vec<_>>();
    let mut head = vec![0usize];
    for p in &z.high {
        head.push(head.last().copied().unwrap() + p.len());
    }
    let mut need = vec![false; low.len()];
    let mut jobs = vec![];
    for i in 0..z.low.len() {
        if z.n.q[i] {
            continue;
        }
        let j = z.n.next[i];
        if z.enabled(i) || z.enabled(j) {
            jobs.push(i);
            for u in [i, j] {
                if !z.enabled(u) {
                    need[u] = true;
                }
            }
        }
    }
    let mut by = HashMap::new();
    for (i, &test) in need.iter().enumerate() {
        if !test {
            continue;
        }
        for g in 0..96usize {
            let r = z.chart.act(super::x(z.low[i]), z.chart.inv[g]);
            by.entry(r).or_insert_with(Vec::new).push((i, g as u8));
        }
    }
    let mut aux = vec![Vec::new(); low.len()];
    for (h, w) in z.high.iter().enumerate() {
        for (k, r) in w.iter().enumerate() {
            if let Some(v) = by.get(r) {
                for &(i, g) in v {
                    if let Some(p) = net.probe(z, i, h as u32, k as u8, g) {
                        aux[i].push(p);
                    }
                }
            }
        }
    }
    let rows = |i: usize| {
        if z.enabled(i) {
            &net.site[i].rows
        } else {
            &aux[i]
        }
    };
    println!(
        "aux {} work{}",
        aux.iter().map(Vec::len).sum::<usize>(),
        jobs.len()
    );
    let cu = super::SCALE / UNIT as i128;
    assert_eq!(cu * UNIT as i128, SCALE);
    let clock = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|sc| {
        let run = || {
            let mut result = Vec::new();
            let mut tally = [0u64; 7];
            loop {
                let n = clock.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if n >= jobs.len() {
                    break;
                }

                let i = jobs[n];
                let j = z.n.next[i];
                let a = low[i];
                let cap = (103 + (slots[i].max(0) + 1) / 2) * UNIT;
                let base = 6 * (TLOSS - old.corner(a)) * 2 - slots[i] * UNIT;
                let mut pair = [
                    HashMap::<(Key, Key, Key, Key, i32), (View, i128)>::new(),
                    HashMap::new(),
                ];
                for side in 0..2 {
                    let u = [i, j][side];
                    let raw = (2 * u + 1 - side) as u32;
                    tally[0] += rows(u).len() as u64;
                    for p in rows(u) {
                        let (h, k, g) = (p.h as usize, p.k as usize, p.g as usize);
                        let flip = usize::from(g >= 48);
                        let pos = head[h]
                            + (k + z.high[h].len() - usize::from(flip == side)) % z.high[h].len();
                        let mut face = high[pos];
                        if flip == 1 {
                            face = face.reflect(m);
                        }
                        let z1 = face.map(m, g % 48);
                        if side == 0 {
                            assert_eq!(a.u, z1.v);
                        } else {
                            assert_eq!(z1.u, a.v);
                        }
                        let amount = p.signed(1 - side, false) - net.extra.grant(b'I', raw, p)
                            + if i == 461 && side == 0 && (h, k, g) == (287521, 0, 6) {
                                net.extra.extra
                            } else {
                                0
                            };
                        let val = net.extra.value(amount) - i128::from(cap.min(hp[pos])) * cu;
                        let e = pair[side]
                            .entry((z1.u, z1.v, z1.l, z1.r, z1.tag))
                            .or_insert((z1, val));
                        e.1 = e.1.max(val);
                    }
                }
                let [left, right] = pair;
                let mut by = HashMap::<Key, Vec<(View, i128, i64)>>::new();
                tally[1] += (left.len() + right.len()) as u64;
                for (_, (p, r)) in right {
                    if let Some(c) = old.edge(p, a) {
                        let fee = c - 2 * old.corner(p);
                        by.entry(p.v).or_default().push((p, r, fee));
                    }
                }
                let mut best = VOID;
                for (_, (p, l)) in left {
                    let Some(v) = by.get(&p.u) else {
                        continue;
                    };
                    let Some(b) = old.edge(a, p) else {
                        continue;
                    };
                    let fee = b - 2 * old.corner(p);
                    for &(q, r, c) in v {
                        tally[2] += 1;
                        let Some(d) = old.edge(p, q) else {
                            continue;
                        };
                        tally[3] += 1;
                        let raw = base + 6 * (fee + c + d);
                        let cost = l + r - i128::from(raw) * cu;
                        best = best.max(cost);
                    }
                }
                if best != VOID {
                    tally[4] += 1;
                } else {
                    tally[5] += 1;
                }
                result.push((i, best));
            }
            (result, tally)
        };
        let tasks = (0..5).map(|_| sc.spawn(run)).collect::<Vec<_>>();
        let mut full = Vec::new();
        let mut sum = [0u64; 7];
        for h in tasks {
            let (list, tally) = h.join().unwrap();
            full.extend(list);
            for (x, y) in sum.iter_mut().zip(tally) {
                *x += y;
            }
        }
        full.sort_unstable();
        for (i, amount) in full {
            out.add(b'I', i, 0, 0, amount);
        }
        println!("HH totals {sum:?}");
    });
}
