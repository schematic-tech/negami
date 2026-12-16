//! Optional reverse and anchored checks of the weighted owner register.
include!("direct.rs");
mod projected;
include!("rates.rs");
include!("distinguished.rs");
include!("reverse.rs");

// Compare every signed image of listed and exceptional steps against the actual record cache.
fn images(m: &Map, q: &Terms, z: &System, cache: &HashMap<Key, u32>) {
    let debit = z.path.debit.iter().max().copied().unwrap();
    let mc = z.tags.iter().map(|t| t.cost.abs()).max().unwrap() + EXTRA;
    let ma = q
        .amount
        .values()
        .chain(q.extra.values())
        .map(|x| x.abs())
        .max()
        .unwrap();
    let maxjoin = ma.max(z.path.qcap).max(z.path.tcap) + 2 * debit;
    println!(
        "Real table bounds mc={mc} ma={ma} debit={debit} maxjoin={maxjoin} 25steps={} INF={INF}",
        25 * (mc + maxjoin)
    );
    assert!(25 * (mc + maxjoin) < INF);
    let list = q.amount.iter().chain(q.extra.iter()).collect::<Vec<_>>();
    std::thread::scope(|s| {
        let mut jobs = vec![];
        for block in list.chunks(list.len().div_ceil(6)) {
            jobs.push(s.spawn(move || {
                let mut n = [0u64; 5];
                for (&k, &a) in block {
                    for [u, v] in [k, refl(m, k)] {
                        let i = z.path.locate(m, rev(m, u)) as usize;
                        let j = z.path.locate(m, v) as usize;
                        let dl = z.path.debit[i];
                        let dr = z.path.debit[j];
                        assert!(dl >= half(-a) && dr >= half(-a));
                        let price = dl + dr + a;
                        let join_ok = u[0] == BL
                            || [u[4], u[5], u[0]] == [v[0], v[1], m.d.inv[v[5] as usize]];
                        assert!(join_ok);
                        let mut seen = HashSet::new();
                        for g in 0..48 {
                            n[0] += 1;
                            let x = act(m, ex(u), g);
                            let y = act(m, v, g);
                            if !seen.insert((x, y)) {
                                n[2] += 1;
                            }
                            if let (Some(&p), Some(&r)) = (cache.get(&x), cache.get(&y)) {
                                assert_eq!(z.gain(p, r), price, "{k:?} g={g}");
                                n[1] += 1;
                                if price == 0 {
                                    n[3] += 1;
                                }
                                if u[0] == BL {
                                    n[4] += 1;
                                }
                            }
                        }
                    }
                }
                n
            }));
        }
        let mut out = [0; 5];
        for h in jobs {
            for (o, b) in out.iter_mut().zip(h.join().unwrap()) {
                *o += b;
            }
        }
        println!("Step images [aligned, both records cached, repeated placements, cached zero, cached mark] {out:?}");
    });
    let mut nb = 0;
    for (&e, &id) in cache {
        let t = z.tags[id as usize];
        let k = nx(m, e);
        let mut cost = 2 * D - TAU + get(&q.price, k) - get(&q.limit, k);
        if e[2] == BL {
            cost += D;
        }
        let l = z.path.locate(m, e) as usize;
        let r = z.path.locate(m, flip(&m.d, e)) as usize;
        assert_eq!(t.cost, cost - z.path.debit[l] - z.path.debit[r]);
        assert_eq!(z.dst[t.left as usize] as usize, l);
        let (x, tri) = z.src[t.right as usize];
        assert_eq!(z.path.inverse[x as usize] as usize, r);
        assert_eq!(tri, e[2] != BL);
        nb += 1;
    }
    println!("Verified {nb} cached records and shifts.");
}

fn main() {
    raw_bounds();
    let mut m = Map::new();
    for row in &mut m.slots {
        row.push(BL);
    }
    let m = &m;
    let angular = Angular::new(m);
    let tasks = Distinguished::new(m);
    angular.guard(m);
    let q = &Terms::read(m, "q", "prices");
    let (graphs, mut menu) = Graph::graphs(m, q);
    let cache = std::mem::take(&mut menu.cache);
    let mut system = System::new(m, q, menu);
    let z = &mut system;
    images(m, q, z, &cache);
    tasks.weight(z, &cache);
    drop(cache);
    let mut anchored = projected::prices(m, q, z);
    reverse_search(graphs, m, q, z, &tasks);
    classify(m, &angular, &tasks, &mut anchored);
    println!("PASS");
}
