// Run in the same module as the ledger implementation, after the independent check.
pub(super) fn compare(a: &super::Prices, dir: &str) {
    let m = &Map::new();
    let q = &Terms::read(
        m,
        "supplement/certificate/initial/prices.txt",
        &format!("{dir}/fees"),
    );
    let path = &Path::build(m, q);
    let f = &Offers::read(m, dir);
    for i in 0..N {
        for j in 0..N {
            assert_eq!(
                a.data.pairs[i * N + j],
                m.d.has[i * N + a.data.star[j] as usize]
            );
        }
    }
    assert_eq!(m.tri.len(), a.data.triples.len());
    for t in &a.data.triples {
        assert!(m.tri.contains(&tri(*t)));
    }
    let raws = &a.ids.words;
    let w = |i: u32| raws[i as usize];
    let mut endpoints = 0;
    for (i, &e) in raws.iter().enumerate() {
        let k = path.locate(m, e) as usize;
        assert_eq!(path.first[k], a.p1[i]);
        assert_eq!(path.second[k], a.p2[i]);
        assert_eq!(path.inverse[k], path.locate(m, a.data.reverse(e)));
        endpoints += 1;
    }
    for (k, &e) in path.keys.iter().enumerate() {
        if e[0] == BL && !a.ids.ids.contains_key(&e) {
            assert_eq!((path.first[k], path.second[k]), (0, 0));
        }
    }
    assert_eq!(q.amount.keys().filter(|k| k[0][0] == BL).count(), 46541);
    assert_eq!(q.extra.keys().filter(|k| k[0][0] == BL).count(), 19340);
    assert!(q.ded.keys().all(|k| q.amount.contains_key(k)));
    for (&[u, v], &p) in &a.old.cost {
        assert_eq!(base_step(m, q, path, w(u), w(v)), p);
    }
    for (&[u, v], &p) in &a.returns {
        assert_eq!(base_step(m, q, path, w(u), w(v)), -p);
    }
    assert_eq!(q.zz.len(), 25572);
    for (&k, &p) in &a.old.root {
        assert_eq!(q.zz[&roleq(m, k.map(w))], p);
    }
    assert_eq!(f.q.len(), 4988);
    assert_eq!(f.b1.len(), 663);
    assert_eq!(f.r.len(), 47680);
    for (&k, &p) in &a.new.cost {
        assert_eq!(get(&f.q, angle(m, k.map(w))), p);
    }
    for (&k, &p) in &a.new.root {
        assert_eq!(f.r[&roleq(m, k.map(w))], p);
    }
    for (&k, &p) in &a.h0 {
        assert_eq!(f.b1[&angle(m, k.map(w))], p);
    }
    println!(
        "comparison all literal initial and D4 entries and {endpoints} marked endpoint records passed"
    );
}
