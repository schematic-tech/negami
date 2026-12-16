type Tag = [usize; 5];
type Query = (Pos, usize);
#[derive(Default)]
struct Costs {
    z: Map<(Pos, Tag), Price>,
    x: Map<(Pos, R), Price>,
    center: Map<(Tag, bool), Price>,
}
impl Costs {
    fn read() -> Self {
        let mut tbl = Self::default();
        let mut v = Map::new();
        let mut ids = Set::new();
        for l in std::fs::read_to_string("wings.txt")
            .unwrap()
            .lines()
            .skip(1)
        {
            let mut it = l.split_ascii_whitespace();
            let ty = it.next().unwrap();
            if !matches!(ty, "X" | "Y" | "W" | "Z") {
                continue;
            }
            let id = it.next().unwrap().parse::<Id>().unwrap();
            let amt = it.next().unwrap().parse::<Price>().unwrap();
            assert!(amt >= 0 && v.insert((ty.as_bytes()[0], id), amt).is_none());
        }
        for f in ["tt.txt", "exterior.txt"] {
            for l in std::fs::read_to_string(f).unwrap().lines() {
                let c = l.as_bytes()[0];
                let r = vecnums(l);
                assert!(ids.insert((c, r[0])));
                let p = v.remove(&(c, r[0])).unwrap_or(0);
                if p == 0 {
                    continue;
                }
                match c {
                    b'X' => {
                        let s = l.split(',').nth(1).unwrap().trim().parse::<i32>().unwrap();
                        assert!(s == 1 || s == -1);
                        let e: R = r[3..].try_into().unwrap();
                        assert!(tbl.x.insert(((r[1], usize::from(s > 0)), e), p).is_none());
                    }
                    b'Y' => {
                        assert!(
                            tbl.center
                                .insert((r[1..6].try_into().unwrap(), true), p)
                                .is_none()
                        );
                    }
                    b'Z' => {
                        assert!(l.contains(" I ") || l.contains(" P "));
                        let t = if l.contains(" I ") {
                            [73, r[2], r[3], r[4], 0]
                        } else {
                            [80, r[2], r[3], r[4], r[5]]
                        };
                        let loc = (r[1] / 2, 1 - (r[1] & 1));
                        assert!(tbl.z.insert((loc, t), p).is_none());
                    }
                    b'W' => {
                        assert!(l.contains(" P "));
                        assert!(
                            tbl.center
                                .insert(([80, r[1], r[2], r[3], r[4]], false), p)
                                .is_none()
                        );
                    }
                    _ => panic!(),
                }
            }
        }
        assert!(v.values().all(|&n| n == 0));
        tbl
    }
}
fn key(a: &Model, id: Addr, h: usize) -> Tag {
    if id[2] != 0 {
        return [87, id[0], id[1], id[2], h];
    }
    let [(s, u), (t, v)] = a.shape(id);
    [
        80,
        id[1] / 2,
        if u == 1 { s } else { a.prev[s] },
        if v == 1 { t } else { a.prev[t] },
        h,
    ]
}
fn address(a: &Model, k: Tag) -> Addr {
    let id = if k[0] == 87 {
        [k[1], k[2], k[3]]
    } else {
        tri(2 * k[1] + usize::from(a.raw(k[1])[0] != k[2]))
    };
    assert_eq!(key(a, id, k[4]), k);
    id
}
fn high_options(a: &Model, data: &Data, prices: &Costs) -> Map<Pos, Set<R>> {
    // A specified observation is possible only at a slot named in
    // levels.txt. Every direct and reflected high alignment is tried.
    let mut choices = Map::<Pos, Set<R>>::new();
    let enabled = rows("levels.txt")
        .map(|r| r[1] as usize)
        .collect::<Set<_>>();
    let mut ports = Set::new();
    let mut queries = HashMap::<R, Vec<(Pos, Id)>>::new();
    for (&(k, y), _) in &prices.center {
        if !y {
            continue;
        }
        let id = address(a, k);
        for (s, side) in a.shape(id) {
            let pos = (s, 1 - side);
            if !ports.insert(pos) {
                continue;
            }
            let high = if side == 0 { a.next[s] } else { a.prev[s] };
            if !enabled.contains(&high) {
                continue;
            }
            for f in 0..96 {
                queries
                    .entry(exchange(data.relabel(data.inv[f], data.facing[high])))
                    .or_default()
                    .push((pos, f));
            }
        }
    }
    let mut lookup = HashSet::new();
    let reach = read("reach.bin").unwrap();
    let at = |k| {
        std::array::from_fn(|j| {
            let off = 12 * k + 2 * j;
            u16::from_le_bytes([reach[off], reach[off + 1]]) as usize
        })
    };
    let mut nonspec = 0;
    assert_eq!(at(0), NIL);
    let mut represented = Set::new();
    let iq = read("radial.iq").unwrap();
    assert_eq!(iq.len() % 32, 0);
    for row in iq.chunks_exact(32) {
        if le32(row) != 73 || i128::from_le_bytes(row[16..].try_into().unwrap()) == -(1i128 << 120)
        {
            continue;
        }
        let i = le32(&row[4..]);
        let m = le32(&row[8..]);
        let r = le32(&row[12..]);
        if a.mark[i] || !(m == 1 || m == 2) {
            assert_eq!(r, 0);
            continue;
        }
        let p = if m == 1 { (i, 1) } else { (a.next[i], 0) };
        let h = if m == 1 { a.next[i] } else { i };
        if !ports.contains(&p) {
            continue;
        }
        represented.insert(p);
        assert_eq!(enabled.contains(&h), r != 0);
        if r == 0 {
            nonspec += 1;
            continue;
        }
        assert!(lookup.insert((p, at(r))));
    }
    assert_eq!(ports, represented);
    drop(iq);
    let mut all = 0;
    let mut admitted = 0;
    let mut survived = HashSet::new();
    for r in rows("high.txt") {
        let n = (r.len() - 5) / 2;
        let t = |i: usize| r[5 + 2 * (i % n)] as usize;
        let y = |i: usize| r[6 + 2 * (i % n)] as usize;
        let op = |i: usize| {
            let l = i + n - 1;
            [
                y(i),
                data.star[t(i)],
                data.star[y(l)],
                if y(l) == B { B } else { t(l) },
                t(i),
                if y(i) == B { B } else { t(i + 1) },
            ]
        };
        for j in 0..n {
            if let Some(options) = queries.get(&op(j)) {
                for &(p, f) in options {
                    let (s, side) = p;
                    let u = if side == 1 { a.next[s] } else { a.prev[s] };
                    all += 1;
                    let mut ok = true;
                    let mut obs = NIL;
                    for before in 0..=1 {
                        let turn = if before == 1 { a.prev[u] } else { u };
                        if a.mark[turn] {
                            continue;
                        }
                        let rad = if before == 1 { a.prev[u] } else { a.next[u] };
                        let next = (before == 1) ^ (f >= 48);
                        let exposed = if next { j + 1 } else { j + n - 1 };
                        let e = data.relabel(f, op(exposed));
                        let d = data.facing[rad];
                        if !third_owner_allows(data, d, e, before == 1) {
                            ok = false;
                        }
                        if before == side {
                            obs = e;
                        }
                    }
                    assert_ne!(obs, NIL);
                    // Retain even the failed matches for the wing test.
                    // Separately check exactly what the opening table uses.
                    choices.entry(p).or_default().insert(obs);
                    if ok {
                        survived.insert((p, obs));
                        admitted += 1;
                    }
                }
            }
        }
    }
    println!(
        "{} relevant ports, {nonspec} unspecified rows, {all} raw high matches, {admitted} independently admissible",
        ports.len()
    );
    println!(
        "Distinct high records {} calculated, {} in IQ, {} omitted, {} extra",
        survived.len(),
        lookup.len(),
        survived.difference(&lookup).count(),
        lookup.difference(&survived).count()
    );
    assert!(survived == lookup);
    choices
}
fn wings(a: &Model, data: &Data, prices: &Costs, live: &[bool], mut x: Map<Pos, Set<R>>) {
    let mut z = Map::<Query, Set<(Tag, R)>>::new();
    let mut interest = vec![false; a.selected.len()];
    let mut fixed = 0;
    let mut doubled = 0;
    for (&(k, y), _) in &prices.center {
        let id = address(a, k);
        match (y, k[0], k[4]) {
            (false, 80, 0 | 3) | (true, 80, 3) => assert!(live[id[1] / 2]),
            (true, 87, 1) => assert!(a.selected[id[0]] && live[id[1] / 2] && live[id[2] / 2]),
            _ => panic!("invalid credit {k:?}"),
        }
        if id[2] == 0 && a.raw(id[1] / 2)[2] & 4 != 0 {
            fixed += 1
        }
        let ends = a.shape(id);
        if ends[0] == ends[1] {
            doubled += 1
        }
        for (s, side) in ends {
            assert!(a.selected[s]);
            let pos = (s, side ^ 1);
            interest[s] = true;
            let turn = if side == 1 { a.prev[s] } else { s };
            assert!(!a.mark[turn]);
            if y {
                x.entry(pos).or_default().insert(NIL);
            } else {
                let bit = k[4] / 3;
                assert_eq!(k[4], 3 * bit);
                for h in 0..4 {
                    if (h >> side) & 1 != bit {
                        continue;
                    }
                    z.entry((pos, bit))
                        .or_default()
                        .insert(([73, data.row[s], turn, h, 0], NIL));
                }
            }
        }
    }
    println!(
        "{} wing credits, {fixed} fixed direct, {doubled} coincident endpoints",
        prices.center.len()
    );
    let mut got = 0;
    let mut selected_count = 0;
    for k in 1..live.len() {
        let [s, t, r] = a.raw(k);
        if !live[k] || !a.selected[s] || !a.selected[t] {
            continue;
        }
        selected_count += 1;
        for bit in 0..2 {
            if r & (2 >> bit) != 0 {
                continue;
            }
            let id = tri(2 * k + bit);
            let pair = a.shape(id);
            if !interesting(pair, &interest) {
                continue;
            }
            let g = data.relative_chart(id, a);
            for n in 0..2 {
                let p = pair[n];
                if !interest[p.0] {
                    continue;
                }
                let obs = data.relabel(
                    if n == 0 { g } else { data.inv[g] },
                    data.facing[pair[1 - n].0],
                );
                if let Some(m) = x.get_mut(&p) {
                    m.insert(obs);
                }
                for b in 0..2 {
                    if let Some(m) = z.get_mut(&(p, b)) {
                        m.insert((key(a, id, b * 3), obs));
                    }
                }
                got += 1;
            }
        }
    }
    println!(
        "{selected_count} eligible selected contacts, {got} directed selected pair exposures at queried slots"
    );
    let mut checks = [0u64; 2];
    let mut failing = [0; 2];
    let mut reasons = [[0u64; 5]; 2];
    let mut short = [0u64; 2];
    let mut margin = [Price::MAX; 2];
    for (&(k, y), &claim) in &prices.center {
        let j = y as usize;
        let id = address(a, k);
        let [(s, up), (t, vp)] = a.shape(id);
        let l = (s, 1 - up);
        let r = (t, 1 - vp);
        let g = data.relative_chart(id, a);
        let f = data.facing[s];
        let h = data.relabel(g, data.facing[t]);
        let mut test = |p: R, q: R, fee: Price| {
            checks[j] += 1;
            short[j] += u64::from(fee < claim);
            let mut chain = [p, f, h, data.relabel(g, q)];
            let reason = if y {
                if up == 1 {
                    chain.reverse();
                }
                let records = chain.into_iter().filter(|&z| z != NIL).collect::<Vec<_>>();
                let mut seq = vec![records[0][0]];
                seq.extend(records.iter().map(|r| r[1]));
                seq.push(records.last().unwrap()[2]);
                seq.retain(|&t| t != B);
                assert!(seq.len() >= 4);
                reject_reason(data, &seq)
            } else {
                data.repeated(&chain) as usize
            };
            reasons[j][reason] += 1;
            if reason == 0 {
                margin[j] = margin[j].min(fee - claim);
            }
            if reason == 0 && fee < claim {
                failing[j] += 1;
                if failing[j] < 5 {
                    println!(
                        "UNRESOLVED {j}, key={k:?} records {chain:?} need={}",
                        claim - fee
                    );
                }
            }
        };
        if y {
            for &p in &x[&l] {
                for &q in &x[&r] {
                    test(
                        p,
                        q,
                        prices.x.get(&(l, p)).copied().unwrap_or(0)
                            + prices.x.get(&(r, q)).copied().unwrap_or(0),
                    );
                }
            }
        } else {
            for &(i, p) in &z[&(l, k[4] / 3)] {
                for &(m, q) in &z[&(r, k[4] / 3)] {
                    test(
                        p,
                        q,
                        prices.z.get(&(l, i)).copied().unwrap_or(0)
                            + prices.z.get(&(r, m)).copied().unwrap_or(0),
                    );
                }
            }
        }
    }
    println!(
        "Wing pairs W,Y {checks:?} short before geometry {short:?} unresolved {failing:?}\nRetained and excluded by reason {reasons:?}\nLeast retained margins on D1 scale {margin:?}"
    );
    assert_eq!([0, 0], failing);
}
fn interesting(p: [Pos; 2], v: &[bool]) -> bool {
    v[p[0].0] || v[p[1].0]
}
