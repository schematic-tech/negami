use super::*;

// Normalize two directed records by one common signed permutation.
fn direct(m: &Map, k: Angle) -> Angle {
    m.best[first(k[0])]
        .iter()
        .map(|&g| k.map(|v| act(m, v, g)))
        .min()
        .unwrap()
}
fn reading(m: &Map, k: Angle, w: Angle) -> usize {
    *m.best[first(k[0])]
        .iter()
        .find(|&&i| k.map(|v| act(m, v, i)) == w)
        .unwrap()
}

// Vertices are directed steps up to signed maps only. An edge
// has weight twice the cost at the join of consecutive steps.
fn projected(m: &Map, q: &HashMap<Angle, I>, z: &HashMap<WK, I>) {
    let mut arcs = HashMap::new();
    for (&p, &v) in q {
        if p[0][0] == BL {
            for k in [p, refl(m, p)] {
                arcs.insert(direct(m, k), v);
            }
        }
    }
    let mut keys = arcs.keys().copied().collect::<Vec<_>>();
    keys.sort_unstable();
    let mut out = HashMap::<Key, Vec<(Key, I, u32)>>::new();
    for (i, &k) in keys.iter().enumerate() {
        let [x, y] = k;
        for &j in &m.best[first(x)] {
            if act(m, x, j) == x {
                out.entry(x)
                    .or_default()
                    .push((act(m, y, j), arcs[&k], i as u32));
            }
        }
    }
    for t in out.values_mut() {
        t.sort_unstable();
        t.dedup();
    }
    let mut edges = Vec::new();
    for (i, &[x, y]) in keys.iter().enumerate() {
        let v = sg(m, y);
        let &g = m.best[first(y)]
            .iter()
            .find(|&&j| act(m, y, j) == v)
            .unwrap();
        let u = act(m, x, g);
        let a = arcs[&[x, y]];
        for &(w, b, j) in out.get(&v).into_iter().flatten() {
            let c = get(z, roleq(m, [v, w, u]));
            edges.push((i as u32, j, a + b + 2 * c));
        }
    }
    let n = keys.len();
    let mut v = vec![0; n];
    let mut peaks = Vec::new();
    for _ in 0..3 {
        let mut a = vec![0; n];
        for &(i, j, h) in &edges {
            let k = i as usize;
            a[k] = a[k].max(v[j as usize] + h);
        }
        peaks.push(*a.iter().max().unwrap());
        v = a;
    }
    assert!(peaks[2] <= 2 * PENT);
    println!(
        "projected mark steps {n} edges {} short maxima {peaks:?}",
        edges.len()
    );
    // Construct a potential, then test its bounds and every edge
    // independently of the relaxation order.
    let cap = 9 * D / 8;
    v.fill(0);
    for _ in 0..16 {
        let mut changed = false;
        for &(i, j, h) in &edges {
            let b = v[j as usize] + h - cap;
            if b > v[i as usize] {
                v[i as usize] = b;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    assert!(v.iter().all(|&h| h >= 0 && h <= 2 * cap));
    for &(i, j, h) in &edges {
        assert!(h + v[j as usize] <= v[i as usize] + cap);
    }
    println!(
        "twice long rate {cap} potential peak {}",
        v.iter().max().unwrap()
    );
}
const PENT: I = 389897680506708;

pub fn check(m: &Map, amount: &HashMap<Angle, I>, zz: &HashMap<WK, I>) {
    projected(m, amount, zz);
    let mut max_h = i64::MIN;
    for (&[u, v, w], &a) in zz {
        assert!(a > 0 && u[0] == BL && v[0] == BL && w[0] == BL);
        let z = 2 * a + amount[&angle(m, [w, u])] + amount[&angle(m, [u, v])];
        assert!(z <= 3 * D / 2);
        max_h = max_h.max(z);
    }
    println!("maximum double marked join with positive Z {max_h}");
    let mut heads = HashMap::<Key, Vec<(Key, I)>>::new();
    for (&p, &z) in amount {
        if p[0][0] != BL {
            continue;
        }
        assert!(z <= 3 * D / 4);
        for [x, y] in [p, refl(m, p)] {
            let h = sg(m, x);
            for &g in &m.best[first(x)] {
                if act(m, x, g) == h {
                    heads.entry(h).or_default().push((act(m, y, g), z));
                }
            }
        }
    }
    for v in heads.values_mut() {
        v.sort_unstable();
        v.dedup();
    }
    // Store paths of length two by their ordered endpoint pair. The
    // corresponding middle record is kept in every matching frame.
    let extra = |u, v, w| get(zz, roleq(m, [u, v, w]));
    let mut halves = HashMap::<Angle, Vec<(Key, I)>>::new();
    let mut high = HashSet::new();
    let mut turns = 0u64;
    for (&p, &a) in amount {
        if p[0][0] != BL {
            continue;
        }
        for [x, y] in [p, refl(m, p)] {
            let v = sg(m, y);
            let Some(list) = heads.get(&v) else {
                continue;
            };
            let &j = m.best[first(y)]
                .iter()
                .find(|&&j| act(m, y, j) == v)
                .unwrap();
            let u = act(m, x, j);
            for &(w, b) in list {
                let z = extra(v, w, u);
                let val = a + b + z;
                turns += 1;
                if val + z >= 3 * D / 4 {
                    high.insert(([u, v, w], val));
                }
                let key = direct(m, [u, w]);
                let dst = halves.entry(key).or_default();
                for &g in &m.best[first(u)] {
                    if [u, w].map(|q| act(m, q, g)) == key {
                        dst.push((act(m, v, g), val));
                    }
                }
            }
        }
    }
    for v in halves.values_mut() {
        v.sort_unstable();
        v.dedup();
    }
    println!(
        "marked joins {turns} endpoint pairs {} heavy halves {}",
        halves.len(),
        high.len()
    );
    let mut n4 = 0u64;
    let mut tie4 = 0u64;
    let mut p4 = i64::MIN;
    for (&[u, w], list) in &halves {
        let k = direct(m, [w, u]);
        let Some(other) = halves.get(&k) else {
            continue;
        };
        let g = reading(m, [w, u], k);
        let [w, u] = k;
        for &(v, a) in list {
            let v = act(m, v, g);
            for &(x, b) in other {
                let sum = a + b + extra(w, x, v) + extra(u, v, x);
                assert!(sum <= 0);
                p4 = p4.max(sum);
                n4 += 1;
                tie4 += u64::from(sum == 0);
            }
        }
    }
    let mut n5 = 0u64;
    let mut tie5 = 0u64;
    let mut p5 = i64::MIN;
    let mut n3 = 0u64;
    // If the sum is at least 15D/8, one adjacent pair with doubled
    // middle addition has cost at least 3D/4 by averaging.
    for ([u, v, w], val) in high {
        let s = sg(m, w);
        let Some(lst) = heads.get(&s) else {
            continue;
        };
        let &j = m.best[first(w)]
            .iter()
            .find(|&&j| act(m, w, j) == s)
            .unwrap();
        let [u, v] = [u, v].map(|a| act(m, a, j));
        for &(x, c) in lst {
            n3 += 1;
            let k = direct(m, [x, u]);
            let Some(rest) = halves.get(&k) else {
                continue;
            };
            let g = reading(m, [x, u], k);
            let [u, v, w, x] = [u, v, s, x].map(|a| act(m, a, g));
            let a = val + extra(w, x, v) + c;
            for &(y, b) in rest {
                let sum = a + b + extra(x, y, w) + extra(u, v, y);
                assert!(sum <= PENT, "pentagon {sum} {:?}", [u, v, w, x, y]);
                n5 += 1;
                tie5 += u64::from(sum == PENT);
                p5 = p5.max(sum);
            }
        }
    }
    println!("four joins {n4} ties {tie4} max {p4}");
    println!("five prefixes {n3} returns {n5} ties {tie5} tested max {p5}");
}
