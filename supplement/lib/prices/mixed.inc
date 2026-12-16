fn invmap(m: &Map) -> Vec<usize> {
    m.d.maps
        .iter()
        .map(|x| {
            m.d.maps
                .iter()
                .position(|y| x.iter().enumerate().all(|(i, &j)| y[j as K] as usize == i))
                .unwrap()
        })
        .collect()
}

struct SlotMap {
    fit: HashSet<[W; 4]>,
}
impl SlotMap {
    fn reserve(&self, m: &Map, q: &Terms, [u, v, w, l, c]: Joint) -> Option<I> {
        let getp = |[e, l, r]: WK| {
            q.p.get(&name(m, [e, l, r]))
                .copied()
                .unwrap_or(-get(&q.limit, nx(m, e)))
        };
        let mut slack = -getp([ex(u), l, v]) - getp([u, ex(w), c]);
        for [u, v, w, l, c] in [[u, v, w, l, c], [ex(u), c, ex(l), ex(w), v]] {
            let h = [u, v, w];
            let k = roleq(m, h);
            if u[0] == BL {
                slack += get(&q.zz, k);
                continue;
            }
            for (a, b) in [(u, v), (v, w), (w, u)] {
                if !possible(m, &self.fit, a, b) {
                    return None;
                }
            }
            slack += get(&q.ff, k);
            if !q.alpha.is_empty() {
                slack += get(&q.alpha, armkey(m, [u, v, w, l]))
                    + get(
                        &q.alpha,
                        armkey(m, [rev(m, u), rev(m, w), rev(m, v), flip(&m.d, c)]),
                    );
            }
        }
        assert!(slack >= 0, "spare {slack} {:?}", [u, v, w, l, c]);
        Some(slack)
    }
}
fn one_high(old: &InitialLedger, low: &[View], book: &sch::Book, high: &Catalog, jobs: usize) -> Bounds {
    let m = old.m;
    let mut by = HashMap::<Key, Vec<(usize, bool)>>::new();
    let cost = low
        .iter()
        .map(|&x| if x.u[0] == BL { 0 } else { old.corner(x) })
        .collect::<Vec<_>>();
    for (j, t) in low.iter().enumerate() {
        for (k, reflected) in [(ex(t.u), false), (flip(&m.d, ex(t.u)), true)] {
            by.entry(sg(m, k)).or_default().push((j, reflected));
        }
    }
    let mut xx = 0;
    let mut gap = i64::MAX;
    for (i, t) in low.iter().enumerate() {
        if t.u[0] != BL {
            let needed = book.x[i] + (-book.z[i]).max(book.z[book.next[i]]);
            gap = gap.min(HIDDEN + CAP - needed);
            xx += 2;
        }
    }
    assert!(gap >= CAP + T_BONUS);
    println!("one exterior leg tests {xx} least margin {gap}");
    let width = 128;
    run_tasks(jobs, low.len().div_ceil(width), |block, ans| {
        let mut av = HashMap::new();
        let mut bv = HashMap::new();
        for i in block * width..low.len().min((block + 1) * width) {
            let Some(mates) = by.get(&sg(m, low[i].u)) else {
                continue;
            };
            for &(j, refl) in mates {
                if i > j {
                    continue;
                }
                for after in [true, false] {
                    let a = if after {
                        low[i]
                    } else {
                        low[book.prev[i]].reflect(m)
                    };
                    if a.u[0] == BL {
                        continue;
                    }
                    let second = after == refl;
                    let b0 = if second {
                        low[j].reflect(m)
                    } else {
                        low[book.prev[j]]
                    };
                    // In this orientation the low-low contact is incoming at A.
                    for g in 0..48 {
                        if m.d.maps[g][b0.v[1] as usize] != a.u[1] || act(m, b0.v, g) != a.u {
                            continue;
                        }
                        let b = b0.map(m, g);
                        let h = g + 48 * usize::from(refl);
                        if i == j && h > book.group.inv[h] {
                            continue;
                        }
                        let Some(ab) = old.edge(a, b) else {
                            continue;
                        };
                        let (fee, tag) = book.side([i, j, h], after);
                        let due = book.end(i, tag, after) + book.end(j, tag, second) + fee;
                        let credit = |i: usize, side: bool| {
                            if side {
                                -book.z[book.next[i]]
                            } else {
                                book.z[book.prev[i]]
                            }
                        };
                        let room = CAP + HIDDEN + credit(i, after) + credit(j, second) - due;
                        assert!(
                            room >= 0,
                            "hidden {i} {j} reflected {refl} after {after}, room {room}"
                        );
                        ans.arms += 1;
                        ans.outer = ans.outer.min(room);

                        let [u, v] = [a.v, b.u];
                        let key = directangle(m, [u, v]);
                        let Some(row) = high.at.get(&key) else {
                            continue;
                        };
                        ans.trial += row.len() as u64;

                        let w = ab + 2 * (TLOSS - cost[a.id] - cost[b.id]);
                        let y = *m.best[first(u)]
                            .iter()
                            .find(|&&g| [act(m, u, g), act(m, v, g)] == key)
                            .unwrap();
                        let aa = a.map(m, y);
                        let bb = b.map(m, y);
                        av.clear();
                        bv.clear();
                        for &t in row {
                            let Some(bc) =
                                *bv.entry((t.r, t.tag)).or_insert_with(|| old.edge(bb, t))
                            else {
                                continue;
                            };
                            let Some(ca) =
                                *av.entry((t.l, t.tag)).or_insert_with(|| old.edge(t, aa))
                            else {
                                continue;
                            };
                            ans.record(w + bc + ca - 2 * high.cost[t.id], due - high.amount[t.id]);
                        }
                    }
                }
            }
        }
    })
}

fn mixed() {
    let args = std::env::args().collect::<Vec<_>>();
    let dir = &args[1];
    let jobs: usize = args[3].parse().unwrap();
    assert!(jobs >= 1);
    let m = &Map::new();
    let book = &sch::Book::read(dir);
    let f = &Offers::read(m, dir);
    let q = &Terms::read(
        m,
        "supplement/certificate/initial/prices.txt",
        &format!("{dir}/initial.txt"),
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
    let low = roster(m, dir, "low");
    let high = roster(m, dir, "high");
    let amounts = sch::input(dir, "donor")
        .map(|s| s.parse::<i64>().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(low.len(), book.x.len());
    assert_eq!(high.len(), amounts.len());
    let single = Catalog::make(old, &low, &book.x, false);
    let many = Catalog::make(old, &high, &amounts, true);
    drop(high);
    let one = one_high(old, &low, book, &many, jobs);
    one.print("LLH");
    let two = two_high(old, &single, &many, jobs);
    two.print("LHH");
    assert!(one.margin.min(two.margin) >= UNIT * (CAP + T_BONUS));
    assert!(one.outer >= CAP + T_BONUS);
    println!("PASS");
}
