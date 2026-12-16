fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    let d = &args[1];
    let dir = d;
    let profile = d;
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
    let sides = decode::<2, 8, _>(&format!("{dir}/wide.sides"), i64::from_le_bytes);
    let grants = decode::<1, 8, _>(&format!("{dir}/wide.grants"), i64::from_le_bytes);
    let edge = edges(dir);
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

    let canon = |p: [u16; 4]| {
        let mut answer = [BL; 4];
        let [a, b, c, d] = p;
        for t in [
            p,
            [d, c, b, a].map(|j| if j == BL { BL } else { m.d.rev[j as usize] }),
        ] {
            let anchor = if t[0] == BL { t[1] } else { t[0] };
            for &g in &m.best[anchor as usize] {
                let val = t.map(|j| if j == BL { BL } else { m.d.maps[g][j as usize] });
                answer = answer.min(val);
            }
        }
        answer
    };
    let mut windows = HashSet::new();
    for &[a, b, c, d] in &old.slots.fit {
        for v in [[a, b, c, d], [BL, b, c, d], [a, b, c, BL], [BL, b, c, BL]] {
            windows.insert(canon(v));
        }
    }
    println!("windows {}", windows.len());
    let points = wprice::WPrices::load(profile);
    let keep = lineset(&format!("{profile}/selected.txt"));
    let live = sch::input(d, "low")
        .enumerate()
        .flat_map(|(i, line)| {
            std::iter::repeat_n(keep.contains(&i), sch::record(&line).1.len() / 2)
        })
        .collect::<Vec<_>>();
    assert_eq!(live.len(), 654907);
    #[derive(Clone, Copy)]
    struct Edge {
        p: usize,
        t: bool,
        grant: i64,
        cost: i64,
    }
    let mut row = (0..654907)
        .map(|_| std::array::from_fn::<_, 2, _>(|_| HashMap::<(Key, bool), Vec<Edge>>::new()))
        .collect::<Vec<_>>();

    let mut arms = 0usize;
    for (k, &[x, y, f]) in edge[1..].iter().enumerate().skip(1) {
        if f & 3 == 0 || sides[k][0] == i64::MAX {
            continue;
        }
        let g = (f / 8) as usize;
        let inv = b.group.inv[g] as usize;
        for (a, (i, j, h)) in [(x as usize, y as usize, g), (y as usize, x as usize, inv)]
            .into_iter()
            .enumerate()
        {
            if a == 1 && i == j && g == inv {
                continue;
            }
            for (side, z) in [i, b.prev[i]].into_iter().enumerate() {
                if low[z].u[0] != BL {
                    continue;
                }
                let t = if (h < 48) == (side == 0) {
                    b.prev[j]
                } else {
                    j
                };
                let peer = if h < 48 { low[t] } else { low[t].reflect(m) }.map(m, h % 48);
                let warm = peer.tag >= 0 && low[z].tag >= 0;
                let (key, amount) = if side == 0 {
                    assert_eq!(low[z].u, peer.v);
                    (peer.u, fee(low[z].u, low[z].v, peer.u, warm))
                } else {
                    assert_eq!(low[z].v, peer.u);
                    (peer.v, fee(peer.u, peer.v, low[z].u, warm))
                };
                let bit = side ^ usize::from(a != 0 && g < 48);
                assert_eq!(
                    sides[k][bit],
                    12 * amount + 6 * (oldfee[z] + oldfee[t]) - 3 * QLOSS
                );
                row[z][side]
                    .entry((key, peer.tag >= 0))
                    .or_default()
                    .push(Edge {
                        p: 2 * k + a,
                        t: live[j],
                        grant: grants[k][0],
                        cost: 12 * (amount + oldfee[t]),
                    });
                arms += 1;
            }
        }
    }
    println!("E W arms {arms}");
    assert_eq!(arms, 13811017);
    drop(edge);
    drop(sides);
    drop(grants);
    let mut sizes = row
        .iter()
        .enumerate()
        .filter_map(|(i, x)| {
            let n = x[0].len() * x[1].len();
            (n > 0).then_some((n, i))
        })
        .collect::<Vec<_>>();
    sizes.sort_unstable_by(|a, b| b.0.cmp(&a.0));
    println!(
        "signature count {}",
        sizes.iter().map(|k| k.0).sum::<usize>()
    );
    let next = std::sync::atomic::AtomicUsize::new(0);
    let all = std::thread::scope(|sc| {
        let work = || {
            let mut seen = [0u64; 6];

            loop {
                let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if k >= sizes.len() {
                    break;
                }
                let i = sizes[k].1;
                let a = low[i];
                let [left, right] = &row[i];
                for (&(v, lh), ls) in left {
                    for (&(u, rh), rs) in right {
                        seen[0] += 1;
                        if !windows.contains(&canon([u[3], u[4], v[1], v[2]])) {
                            seen[1] += (ls.len() * rs.len()) as u64;
                            continue;
                        }
                        let mut options = [None; 2];
                        for l in ls {
                            for r in rs {
                                if live[i] && l.t && r.t {
                                    seen[2] += 1;
                                    continue;
                                }
                                seen[3] += 1;
                                let need = points.required(i, l.p, r.p, true);
                                if need <= 0 {
                                    continue;
                                }
                                seen[4] += 1;
                                if options[0].is_none() {
                                    let role = angle(m, [u, v]);
                                    for ishot in [false, true] {
                                        if ishot && !hot.contains(&role) {
                                            break;
                                        }
                                        let gain =
                                            price.get(&(role, ishot)).copied().unwrap_or(15849001);
                                        let oldcost = get_step(u, v, ishot)
                                            + fee(u, v, a.v, ishot && rh)
                                            + fee(v, a.u, u, ishot && lh);
                                        options[usize::from(ishot)] =
                                            Some((gain, 12 * (QLOSS - oldfee[i] - oldcost)));
                                    }
                                    seen[5] += 1;
                                }
                                let mut offer = I::MAX;
                                for &(gain, cushion) in options.iter().flatten() {
                                    let face = (cushion - l.cost - r.cost).max(0);
                                    offer = offer.min(gain * UNIT + face + (l.grant + r.grant) / 2);
                                }
                                let allowed = (offer / UNIT).min(i32::MAX as i64);
                                let excess = need - i128::from(allowed) * 359251200000;
                                assert!(excess <= 0, "missing {excess} at {i} {} {}", l.p, r.p);
                            }
                        }
                    }
                }
            }
            seen
        };
        let jobs = (0..16).map(|_| sc.spawn(work)).collect::<Vec<_>>();
        jobs.into_iter()
            .map(|j| j.join().unwrap())
            .collect::<Vec<_>>()
    });
    let mut counts = [0u64; 6];
    for hist in all {
        for i in 0..counts.len() {
            counts[i] += hist[i];
        }
    }
    assert_eq!(counts[1] + counts[2] + counts[3], 1444721040);
    println!(
        "groups {} excluded {} selected {} others {} positive {} distinct {}",
        counts[0], counts[1], counts[2], counts[3], counts[4], counts[5]
    );
    println!("PASS");
}
fn lineset(path: &str) -> HashSet<usize> {
    let z = std::fs::read_to_string(path)
        .unwrap()
        .lines()
        .map(|x| {
            x.split_whitespace()
                .next()
                .unwrap()
                .parse::<usize>()
                .unwrap()
        })
        .collect::<HashSet<_>>();
    assert_eq!(z.len(), 14004);
    z
}
