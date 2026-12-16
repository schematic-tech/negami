pub fn compute() {
    use std::io::{BufWriter, Write};
    let d = std::env::args().nth(1).unwrap();
    let dir = d.as_str();
    let m = &Map::new();
    let q = &Terms::read(
        m,
        "supplement/certificate/initial/prices.txt",
        &format!("{dir}/initial.txt"),
    );
    let path = &Path::build(m, q);
    let f = &Offers::read(m, dir);
    let (left, right, _, low) = load(dir, m);
    let mut price = Rooms {
        m,
        q,
        path,
        f,
        base: HashMap::new(),
        r: HashMap::new(),
    };

    let read = |p: &str| {
        std::fs::read(format!("{dir}/{p}"))
            .unwrap()
            .chunks_exact(4)
            .map(|v| u32::from_le_bytes(v.try_into().unwrap()))
            .collect::<Vec<_>>()
    };
    let raw = read("wide.edges");
    let aa = read("q2expanded.bin");
    let mut active = vec![false; 104290];
    for l in getrows(&format!("{dir}/selected.txt")) {
        active[l.parse::<usize>().unwrap()] = true;
    }
    let mut named = vec![];
    for (i, l) in getrows(&format!("{dir}/below")).enumerate() {
        named.extend(std::iter::repeat_n(
            active[i],
            (l.split_ascii_whitespace().count() - 5) / 2,
        ));
    }
    let mut inv = [0usize; 96];
    for g in 0..48 {
        let i = (0..48)
            .find(|&w| {
                m.d.maps[g]
                    .iter()
                    .enumerate()
                    .all(|(j, &v)| m.d.maps[w][v as usize] as usize == j)
            })
            .unwrap();
        inv[g] = i;
        inv[g + 48] = i + 48;
    }
    let mut keys = getrows(&format!("{dir}/mq.select"))
        .map(|s| s.parse::<u32>().unwrap())
        .collect::<HashSet<_>>();
    let target = std::env::args().nth(2).unwrap();
    let mut o = BufWriter::new(File::create(target).unwrap());
    let mut rows = 0;
    for r in aa.chunks_exact(5) {
        if !keys.remove(&r[0]) {
            continue;
        }
        let code = r[0] as usize;
        let base = r[1] as i64;
        let k = code / 2;
        let before = code % 2 == 1;
        let [i, j, flag] = std::array::from_fn(|l| raw[3 + 3 * k + l] as usize);
        let g = flag / 8;
        assert_ne!(named[i], named[j]);
        let (u, v, t, a, b) = if !before {
            let ([e, _, w], hot) = low[i];
            let ([_, l, r], z) = low[j];
            (
                ex(e),
                w,
                ex(relabel(m, if g < 48 { l } else { r }, g)),
                hot,
                z,
            )
        } else {
            let ([e, w, _], hot) = low[i];
            let ([_, l, r], z) = low[j];
            (e, relabel(m, if g < 48 { r } else { l }, g), ex(w), z, hot)
        };
        let mut by = std::collections::BTreeMap::new();
        let rr = &right[&t];
        for &(e, s) in &left[&ex(v)] {
            let loc = rr.partition_point(|p| p.0 < e);
            if loc == rr.len() || rr[loc].0 != e {
                continue;
            }
            for &(_, h) in rr[loc..].iter().take_while(|p| p.0 == e) {
                for w in 0..2 {
                    for z in 0..2 {
                        if s >> w & 1 != 0 && h >> z & 1 != 0 {
                            let y = price.price([u, v, e, t], [a as u8, w, z, b as u8]);
                            assert!(y >= 0);
                            let obs = if named[i] {
                                if before { ex(e) } else { e }
                            } else {
                                relabel(m, if before { e } else { ex(e) }, inv[g])
                            };
                            let amount = (y / UNIT).min(1_000_000_000);
                            let val = by.entry(obs).or_insert(amount);
                            *val = (*val).min(amount);
                        }
                    }
                }
            }
        }
        assert_eq!(*by.values().min().unwrap(), base);
        for ([p0, p1, p2, p3, p4, p5], v) in by {
            writeln!(o, "{code} {p0} {p1} {p2} {p3} {p4} {p5} {v}").unwrap();
            rows += 1;
        }
    }
    o.flush().unwrap();
    assert!(keys.is_empty());
    println!("mq rows {rows}");
}
