// This module has access to the projected price implementation.
pub(super) fn prices(m: &super::Map, q: &super::Terms, z: &super::System) -> super::Anchored {
    let p = pricer::prepare();
    let f = Frames::new(&p);
    let mut t = Table::new(&f, "q", "prices", 27720);
    let slotted = (0..N)
        .flat_map(|a| (0..N).map(move |b| (a, b)))
        .filter(|&(a, b)| {
            let i = a * N + b;
            if f.cand[i].is_empty() {
                assert_eq!(&m.slots[i], &[BL]);
                return false;
            }
            let mut v = m.slots[i].clone();
            v.sort_unstable();
            assert_eq!(v, f.cand[i]);
            true
        })
        .count();
    assert_eq!(slotted, 49560);
    assert_eq!(f.fit.len(), m.tri.len());
    for &v in &f.fit {
        assert!(m.tri.contains(&super::tri(v)));
    }
    assert_eq!(q.p, t.p);
    assert_eq!(q.price, t.pay);
    for (&k, &a) in &t.default {
        assert_eq!(a, super::get(&q.limit, k));
    }
    for (&k, &a) in &q.limit {
        assert_eq!(a, t.default[&k]);
    }
    assert_eq!(t.duty.len(), q.owe.len());
    for (&[u, v, l, r], &a) in &t.duty {
        assert_eq!(q.owe[&super::rbill(m, [l, u, v, r])], a);
    }
    for (&[l, u, v, r], &a) in &q.owe {
        assert_eq!(t.duty[&f.dkey([u, v, l, r])], a);
    }
    assert_eq!(t.list.len(), q.amount.len());
    let mut counts = [0usize; 5];
    for (&k, &a) in &t.list {
        assert_eq!(a, q.amount[&k] + super::get(&q.ded, k));
        assert!(!q.extra.contains_key(&k));
        counts[0] += 1;
    }
    for (&k, &a) in &t.phi {
        let i = z.path.locate(m, k) as usize;
        assert_eq!(z.path.first[i], a[0]);
        if k[0] == BL {
            assert_eq!(z.path.second[i], a[1]);
        }
    }
    for (i, &k) in z.path.keys.iter().enumerate() {
        let a = t.phi.get(&k).copied().unwrap_or_default();
        assert_eq!(z.path.first[i], a[0]);
        if k[0] == BL {
            assert_eq!(z.path.second[i], a[1]);
        }
        assert_eq!(z.path.inverse[z.path.inverse[i] as usize] as usize, i);
        assert!(z.path.debit[i] >= half(a[if k[0] == BL { 1 } else { 0 }]));
    }
    let returns = t
        .forced
        .keys()
        .chain(q.extra.keys())
        .copied()
        .collect::<HashSet<_>>();
    for &k in &returns {
        let [u, v] = k;
        let omitted = z
            .path
            .omitted(z.path.locate(m, u), z.path.locate(m, v), u[0] != BL);
        let direct = q.extra.get(&k).copied().unwrap_or(omitted);
        assert!(!q.amount.contains_key(&k));
        assert_eq!(direct, t.role(&f, k), "{k:?}");
        if q.extra.contains_key(&k) {
            assert!(direct < omitted);
        } else {
            assert_eq!(direct, omitted);
            counts[3] += 1;
        }
        counts[if u[0] == BL { 2 } else { 1 }] += 1;
    }
    let mut requested = HashMap::new();
    for (&[e, l, r], &v) in &q.p {
        let due = -v - super::get(&q.limit, super::nx(m, e));
        if due <= 0 {
            continue;
        }
        counts[4] += 1;
        for [ee, ll, rr] in [[e, l, r], [f.h(e), f.h(r), f.h(l)]] {
            // Rebuild the requested halves for both readings independently.
            let right = f.joint([x(ee), rr]);
            let left = f.joint([f.r(ee), f.r(x(ll))]);
            plus(&mut requested, right, half(due));
            plus(&mut requested, left, half(due));
            let k1 = f.pair(right);
            let k2 = f.pair(left);
            for k in [k1, k2] {
                let v = super::get(&q.ded, k) - t.limits.get(&k).copied().unwrap_or(0);
                assert!(v >= half(due));
            }
        }
    }

    for (&k, &value) in &q.amount {
        let [u, v] = k;
        let estimate = requested.get(&f.joint(k)).copied().unwrap_or(0)
            + requested
                .get(&f.joint([f.r(v), f.r(u)]))
                .copied()
                .unwrap_or(0);
        let maximum = t.limits.get(&k).copied().unwrap_or(0);
        assert_eq!(estimate + maximum, super::get(&q.ded, k));
        assert_eq!(value + estimate, t.role(&f, k));
    }
    println!("Support [listed, triangular returns, marked returns, endpoint dominated, positive P losses] {counts:?}");
    println!(
        "Return union {} explicit {} deductions {} q {} positive defaults {}",
        returns.len(),
        q.extra.len(),
        q.owe.len(),
        q.price.len(),
        q.limit.len()
    );
    anchored(&p, &f, &mut t)
}
