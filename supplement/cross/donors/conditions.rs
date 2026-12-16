type Names = [usize; 3];
const NULL: usize = usize::MAX;
struct Conditions {
    needed: Vec<bool>,
    exact: HashMap<[usize; 4], Names>,
    observed: HashMap<(usize, [Rec; 2]), usize>,
    links: HashMap<(usize, bool, usize), I>,
    turns: HashSet<(usize, usize)>,
    trade: HashSet<(usize, usize)>,
}
fn readings(d: &Data, h: usize, j: usize, g: usize) -> [Rec; 2] {
    let s = d.h[d.rows[h].start + j];
    d.c.ordered(g, d.h[s.nex].r, d.h[s.pre].r)
}
impl Conditions {
    fn new(d: &Data) -> Self {
        let mut links = HashMap::new();
        let mut names = HashSet::new();
        for l in lines("active.links") {
            let a = l.split_ascii_whitespace().collect::<Vec<_>>();
            assert_eq!(a.len(), 4);
            let i = a[3].parse::<usize>().unwrap();
            let k = a[0].parse::<usize>().unwrap();
            assert!((730_000_000..740_000_000).contains(&k));
            let p = match a[1] {
                "P" => true,
                "I" => false,
                _ => panic!(),
            };
            assert!(
                links
                    .insert((i, p, a[2].parse().unwrap()), d.duty(k))
                    .is_none()
            );
            names.insert(i);
        }
        let mut obs = HashMap::new();
        let mut exact = HashMap::new();
        let mut needed = vec![false; L];
        let mut records = HashSet::new();
        for (ix, file) in ["levels.txt", "literal.txt"].into_iter().enumerate() {
            for l in lines(file) {
                let [i, u, h, j, g] = parse(&l).map(|x| x as usize);
                assert!(j < d.rows[h].n && g < 96);
                assert_eq!(d.c.act(g, d.h[d.rows[h].start + j].r), exchange(d.l[u].r));
                if ix == 0 {
                    let sig = (u, readings(d, h, j, g));
                    obs.entry(sig).and_modify(|z| *z = NULL).or_insert(i);
                }
                if !names.contains(&i) {
                    continue;
                }
                assert!(records.insert(i));
                needed[u] = true;
                let x = exact.entry([u, h, j, g]).or_insert([NULL; 3]);
                if x[0] == NULL {
                    x[0] = i;
                } else {
                    assert_eq!(x[1], NULL);
                    x[1] = i;
                }
            }
        }
        assert_eq!(records, names);
        obs.retain(|_, v| names.contains(v));
        let turns = d.arm.keys().map(|a| (a[0], a[1])).collect::<HashSet<_>>();
        let trade = d.trade.keys().map(|a| (a[0], a[1])).collect::<HashSet<_>>();
        for &[v, j, u, g, t, f] in d.arm.keys() {
            assert!(j < d.rows[v].n);
            let z = d.h[d.rows[v].start + j];
            assert!(!z.marked);
            for (r, i, c) in [(z.r, u, g), (d.h[z.nex].r, t, f)] {
                if i == L {
                    assert_eq!(c, 0);
                } else {
                    assert_eq!(exchange(d.l[i].r), d.c.act(c, r));
                }
            }
        }
        println!(
            "J names on exact readings {}, unique observations {}, named slots {}, conditional links {}, turns {}, trade turns {}",
            exact.len(),
            obs.len(),
            needed.iter().filter(|&&x| x).count(),
            links.len(),
            turns.len(),
            trade.len()
        );
        Self {
            needed,
            exact,
            observed: obs,
            links,
            turns,
            trade,
        }
    }
    #[inline]
    fn names(&self, d: &Data, v: usize, j: usize, u: usize, g: usize) -> Names {
        if !self.needed[u] {
            return [NULL; 3];
        }
        let mut ids = self.exact.get(&[u, v, j, g]).copied().unwrap_or([NULL; 3]);
        let obs = readings(d, v, j, g);
        if let Some(&id) = self.observed.get(&(u, obs)) {
            ids[2] = id;
        }
        ids
    }
    #[inline]
    fn due(&self, n: Names, p: bool, s: usize) -> I {
        if n == [NULL; 3] {
            return 0;
        }
        n.into_iter()
            .filter(|&x| x != NULL)
            .filter_map(|x| self.links.get(&(x, p, s)).copied())
            .max()
            .unwrap_or(0)
    }
}
// Verify all possible high counterparts of each negative entry in the low frame.
fn trades(d: &Data) {
    let mut needed = HashMap::<[Rec; 2], Vec<(usize, usize, usize, usize)>>::new();
    let mut owing = 0;
    for l in lines("active.trade") {
        let [v, j, t, u, g, k] = parse(&l);
        if k >= 0 {
            continue;
        }
        let [v, j, t, u, g] = [v, j, t, u, g].map(|x| x as usize);
        let i = d.rows[v].start + j;
        assert!(j < d.rows[v].n && !d.h[i].marked);
        let hi = d.h[i].nex;
        let (z, other) = if t == 0 { (i, hi) } else { (hi, i) };
        let g = d.c.inv[g];
        assert_eq!(d.c.act(g, d.h[z].r), exchange(d.l[u].r));
        let low_after = (t == 1) ^ (g >= 48);
        let l2 = if low_after { d.l[u].nex } else { d.l[u].pre };
        let turn = if low_after { u } else { l2 };
        let mask = if low_after { 2 } else { 1 };
        assert_eq!(
            (turn, mask),
            if k == -700000000 {
                (34371, 2)
            } else {
                (20865, 1)
            }
        );
        // In the low frame the other corner sees the paid high then the low,
        // when the low turn begins at its contact with that other corner.
        let r = exchange(d.c.act(g, d.h[other].r));
        let p = exchange(d.l[l2].r);
        let pair = if low_after { [p, r] } else { [r, p] };
        for f in 0..96 {
            let q = d.c.ordered(f, pair[0], pair[1]);
            let t2 = usize::from((!low_after) ^ (f >= 48));
            needed
                .entry(q)
                .or_default()
                .push((l2, t2, f, (-k) as usize));
        }
        owing += 1;
    }
    let mut hit = HashSet::new();
    let mut all = 0;
    for (v, row) in d.rows.iter().enumerate() {
        for j in 0..row.n {
            let z = d.h[row.start + j];
            if z.marked {
                continue;
            }
            let pair = [z.r, d.h[z.nex].r];
            for &(u, t, g, price) in needed.get(&pair).into_iter().flatten() {
                let id = [v, j, t, u, g];
                let x = d.duty(price);
                assert_eq!(d.trade[&id], x);
                hit.insert(id);
                all += 1;
            }
        }
    }
    println!(
        "trade decreases {}, matching counterpart presentations {all}, distinct keys {}",
        owing,
        hit.len()
    );
    assert_eq!((owing, hit.len()), (4, 166));
}

// The conditional dictionary also includes raw matches that fail the later
// physical filter. Distinguish missing radial states from a missing internal
// contact, then compare the reachable total with the actual transition count.
fn conditional_domain(d: &Data, p: &Claims, spokes: &[Vec<Spoke>]) -> usize {
    let mut radial = 0;
    let mut internal = 0;
    let mut reachable = 0;
    for &[h, k, u, g, v, f] in d.arm.keys() {
        let j = d.rows[h].start + k;
        let right = d.h[j].nex;
        let matched = |idx: usize, l: usize, c: usize| {
            l == L
                || spokes[idx]
                    .iter()
                    .any(|e| e.u as usize == l && e.g as usize == c)
        };
        if !matched(j, u, g) || !matched(right, v, f) {
            radial += 1;
            continue;
        }
        if u != L && v != L {
            let s = 2 * u + usize::from(g >= 48);
            let t = 2 * v + usize::from(f < 48);
            let a = d.c.mul[f][d.c.inv[g]];
            if !p.p[s]
                .iter()
                .any(|z| z.other_s as usize == t && z.left_to_right as usize == a)
            {
                internal += 1;
                continue;
            }
        }
        reachable += 1;
    }
    assert_eq!(radial + internal + reachable, d.arm.len());
    println!(
        "Conditional entries without eligible radial {radial}, without eligible internal side {internal}, reachable {reachable}"
    );
    reachable
}
