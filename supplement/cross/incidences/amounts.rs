// All indices refer to slots, in register order. Field 0 of alpha is
// the turn following the slot and field 1 is the turn preceding it.
const LOW: usize = 654907;
const HIGH: usize = 3463089;
struct Slot {
    end: K,
    tag: i32,
    alpha: [V; 2],
    p: V,
    nu: V,
}
fn register(o: &Geo, q: &Tables, data: &Path) -> Vec<Slot> {
    let active = q.owners(o, data).active;
    let mut seen = Set::new();
    let mut out = Vec::with_capacity(LOW + HIGH);
    for name in ["low.txt", "high.txt"] {
        let mut counts = [0usize; 2];
        let start = out.len();
        for row in input(data, name).lines() {
            let mut parts = row.split_ascii_whitespace();
            let shift = parts.next().unwrap().parse::<V>().unwrap();
            let tag = parts.next().unwrap().parse::<i32>().unwrap();
            let index = parts.next().unwrap().parse::<i32>().unwrap();
            let _raw = parts.next().unwrap().parse::<usize>().unwrap();
            let prior = parts.next().unwrap().parse::<V>().unwrap();
            let w = parts.map(|s| s.parse::<W>().unwrap()).collect::<Vec<_>>();
            o.canonical(&w);
            let hot = tag >= 0;
            counts[usize::from(hot)] += 1;
            let actual = active.get(&w).copied().unwrap_or((-1, prior, -1));
            assert_eq!((tag, prior, index), actual);
            if hot {
                assert!(seen.insert(index));
            }
            let e = o.slots(&w);
            let n = e.len();
            let at = out.len();
            let m = e.iter().filter(|s| s[2] == BL).count() as V;
            let mut s0 = -D * (12 - 2 * n as V - m);
            let mut score = 12 * s0;
            for (i, &center) in e.iter().enumerate() {
                let l = e[(i + n - 1) % n];
                let u = x(center);
                let v = e[(i + 1) % n];
                let r = e[(i + 2) % n];
                let end = [center, l, v];
                let step = [u, v];
                let marked = center[2] == BL;
                let (base, alpha, charge) = if marked {
                    assert!(o.okmark(step));
                    let b = q.b_price(o, step);
                    let add = if hot {
                        val(&q.n, o.dir(step))
                    } else {
                        -TOLL - val(&q.h0, o.dir(step))
                    };
                    (b, b + add, 3 * Q)
                } else {
                    assert!(o.consistent(step) && o.window(step));
                    let corner = o.dir([u, v, l, r]);
                    let a = q.a_price(o, step) - val(&q.delta, corner);
                    let add = if hot {
                        val(&q.h, (corner, tag))
                    } else {
                        -val(&q.y, o.dir(step))
                    };
                    (a, a + add, 4 * T)
                };
                let nu = if !marked || center[0] != BL {
                    0
                } else if hot {
                    let following = val(&q.v, o.dir([u, v, l]));
                    let preceding = val(&q.v, o.dir([o.i(u), o.i(l), o.i(v)]));
                    following + preceding + L0 / 2
                } else {
                    2 * val(&q.d, o.rec(center))
                };
                let p = q.end(o, end);
                let old = val(&q.old, o.rec(center));
                s0 += p + old + base;
                score += 12 * (alpha + p + old + val(&q.e, o.rec(center)) - nu) - charge;
                out.push(Slot {
                    end,
                    tag,
                    alpha: [alpha, 0],
                    p,
                    nu,
                });
            }
            assert_eq!((s0, score), (prior, shift));
            for i in 0..n {
                out[at + i].alpha[1] = out[at + (i + n - 1) % n].alpha[0];
            }
        }
        println!(
            "{name} cold and active rows {counts:?}, slots {}",
            out.len() - start
        );
        if name == "low.txt" {
            assert_eq!((counts, out.len()), ([12343, 91947], LOW));
        } else {
            assert_eq!((counts, out.len()), ([457266, 84764], LOW + HIGH));
        }
    }
    assert_eq!(seen.len() + 231, active.len());
    out
}

// The second end is read in the first end's frame. A reflection
// interchanges its two flanks. Compare only after testing both sides.
fn amount(o: &Geo, q: &Tables, low: &Slot, remote: &Slot, g: usize) -> Option<[V; 3]> {
    let [e, l, v] = low.end;
    let u = x(e);
    let [c, h, b] = if g < 48 {
        remote.end
    } else {
        o.mirror_k(remote.end)
    };
    assert_eq!(o.tr(c, g % 48), u);
    let w = x(o.tr(h, g % 48));
    let b = o.tr(b, g % 48);
    let first = [u, v, w, l, b];
    let keys = [first, other(first)];
    let marked = keys.map(|k| k[0][0] == BL);
    let roots = [q.w(o, keys[0])?, q.w(o, keys[1])?];
    let beta = roots[0] + roots[1] - low.p - remote.p;
    assert!(beta >= 0);
    let active = low.tag >= 0 && remote.tag >= 0;
    let z: [V; 2] = arr(|side| {
        if active && marked[side] {
            let [a, b, c, _, _] = keys[side];
            val(&q.dz, o.dir([a, b, c]))
        } else {
            0
        }
    });
    // Directly use the side rules, retaining exact halves. A price on
    // the opposite side uses the tags in the opposite order.
    let tags = [low.tag, remote.tag];
    let costs: [V; 2] = arr(|s| {
        if marked[s] {
            12 * (roots[s] + z[s])
        } else if marked[1 - s] {
            12 * (roots[s] - beta - z[1 - s])
        } else {
            let pi = if active {
                val(&q.pi, (o.dir(keys[s]), tags[s], tags[1 - s]))
            } else {
                0
            };
            12 * (roots[s] - pi) - 6 * beta
        }
    });
    let grant = if marked == [true, true] {
        12 * (beta + z[0] + z[1] + low.nu + remote.nu)
    } else {
        0
    };
    assert!(grant >= 0);
    assert_eq!(
        costs[0] + costs[1],
        12 * (low.p + remote.p - low.nu - remote.nu) + grant
    );
    let raw = |s: usize| {
        // When g is direct, after meets before. With a reflected
        // reading after meets after.
        let t = if g < 48 { 1 - s } else { s };
        let allowance = if marked[s] { 3 * Q } else { 4 * T };
        costs[s] + 6 * (low.alpha[s] + remote.alpha[t]) - allowance
    };
    Some([raw(0), raw(1), grant])
}
