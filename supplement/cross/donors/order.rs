// Reproduce the un-sorted grouping order of the donor generator.  Comparing
// with the sorted raw order verifies IDs, including absent or ineligible rows.
fn order(d: &Data) {
    let edges = fs::read("wide.edges").unwrap();
    assert_eq!(edges.len(), 12 * (1 + NE));
    assert_eq!(
        [0, 1, 2].map(|i| u32at(&edges, i)),
        [NL as u32, L as u32, NE as u32]
    );
    assert!(edges[12..24].iter().all(|&v| v == 0));
    let least = |r| (0..96).map(|g| d.c.act(g, r)).min().unwrap();
    let mut dict = HashMap::<Rec, Vec<(usize, usize)>>::new();
    for (j, s) in d.l.iter().enumerate() {
        let x = least(s.r);
        let bucket = dict.entry(x).or_default();
        for y in 0..96 {
            if x == d.c.act(y, s.r) {
                bucket.push((j, y));
            }
        }
    }
    let mut previous: Option<(usize, usize, usize)> = None;
    let mut k = 0usize;
    let mut multiplicity = 0usize;
    let mut hist = BTreeMap::new();
    for (i, s) in d.l.iter().enumerate() {
        let r = exchange(s.r);
        let z = least(r);
        let f = (0..96).find(|&g| d.c.act(g, r) == z).unwrap();
        for &(j, y) in dict.get(&z).into_iter().flatten() {
            let g = d.c.mul[d.c.inv[f]][y];
            let inv = d.c.inv[g];
            if (j, inv) < (i, g) {
                continue;
            }
            let raw = (i, j, g);
            assert_eq!(d.c.act(g, d.l[j].r), r);
            if let Some(prior) = previous {
                assert!(prior < raw, "out-of-order donor centres {prior:?} {raw:?}");
                if (prior.0, prior.1) != (i, j) {
                    *hist.entry(multiplicity).or_insert(0usize) += 1;
                    multiplicity = 0;
                }
            }
            previous = Some(raw);
            multiplicity += 1;
            k += 1;
            let flag = usize::from(d.l[s.pre].marked)
                + 2 * usize::from(s.marked)
                + 4 * usize::from(i == j && inv == g && g < 48);
            let stored = [0, 1, 2].map(|j| u32at(&edges, 3 * (1 + k) + j) as usize);
            assert_eq!(stored, [i, j, 8 * g + flag]);
        }
    }
    *hist.entry(multiplicity).or_insert(0usize) += 1;
    assert_eq!(k, NE - 1);
    println!("Donor order agrees at {k} raw LL contacts, multiplicities {hist:?}");
}
