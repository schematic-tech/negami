// All marked contact sides, generated from the low declaration list.
#[allow(dead_code, unused_imports)]
mod raw {
    include!("../../audit/exterior/check.rs");
    const F: usize = 654907;
    const UNIT: i128 = 179625600000;
    const DEN: i128 = 28800000;
    pub fn test(d: &str) {
        let mut m = Model {
            f: Group::new(),
            fit: Fit::new(),
            e: vec![],
            left: vec![],
            right: vec![],
            x: vec![],
            ang: HashMap::new(),
            table: HashMap::new(),
        };
        let sel = lines(&format!("{d}/selected.txt"))
            .map(|v| v.parse::<usize>().unwrap())
            .collect::<HashSet<_>>();
        let mut on = Vec::new();
        for (id, t) in lines(&format!("{d}/wide.rows")).enumerate() {
            let o = owner(&t).1;
            let n = o.len();
            let p = m.e.len();
            m.e.extend(m.f.f.ring(&o));
            for j in 0..n {
                m.left.push(p + (j + n - 1) % n);
                m.right.push(p + (j + 1) % n);
                on.push(sel.contains(&id));
            }
        }
        assert_eq!(on.len(), F);
        assert_eq!(on.iter().filter(|&&u| u).count(), 87243);
        let mut fee = vec![[0i128; 2]; F];
        for (i, t) in lines(&format!("{d}/values.txt")).enumerate() {
            if i == 0 {
                assert_eq!(t.parse::<i128>().unwrap(), DEN);
                continue;
            }
            let mut w = t.split_ascii_whitespace();
            if w.next() != Some("V") {
                continue;
            }
            let k = w.next().unwrap().parse::<usize>().unwrap();
            if (2 * F..4 * F).contains(&k) {
                fee[k / 2 - F][k % 2] = w.next().unwrap().parse::<i128>().unwrap() * (UNIT / DEN);
            }
        }
        for i in 0..F {
            if !on[i] {
                fee[i] = [33000000 * UNIT; 2];
            }
        }
        let p = std::fs::read(format!("{d}/prices.P")).unwrap();
        let edges = std::fs::read(format!("{d}/wide.edges")).unwrap();
        let pay = std::fs::read(format!("{d}/wide.sides")).unwrap();
        let mut groups = HashMap::<E, Vec<(usize, usize)>>::new();
        for (i, &e) in m.e.iter().enumerate() {
            let (h, charts) = m.charts(e);
            for g in charts {
                groups.entry(h).or_default().push((i, g));
            }
        }
        let (mut count, mut raw, mut n) = (0, 0, 0);
        let mut lo = (i128::MAX, 0, 0);
        for (i, &e) in m.e.iter().enumerate() {
            let (h, opts) = m.charts(x(e));
            let a = m.f.inv[opts[0]] as usize;
            for &(j, b) in groups.get(&h).into_iter().flatten() {
                let g = m.f.p[a][b] as usize;
                let key = (i, j, g);
                let rev = m.flip(key);
                if key > rev {
                    continue;
                }
                raw += 1;
                let o = 12 * (raw + 1);
                let get = |k: usize| {
                    u32::from_le_bytes(edges[o + 4 * k..o + 4 * k + 4].try_into().unwrap()) as usize
                };
                assert_eq!((get(0usize), get(1), get(2) / 8), key);
                let mrk = usize::from(e[0] == BL) + 2 * usize::from(e[2] == BL);
                assert_eq!(get(2) % 4, mrk);
                let allowed = m.facing(key);
                let l =
                    i64::from_le_bytes(pay[16 * raw..16 * raw + 8].try_into().unwrap()) != i64::MAX;
                assert_eq!(allowed, l, "edge {raw} {key:?}");
                if !allowed {
                    continue;
                }
                n += 1;
                let z = i128::from_le_bytes(p[16 * raw..16 * raw + 16].try_into().unwrap());
                for s in [0usize, 1] {
                    if (mrk >> s) & 1 == 0 {
                        continue;
                    }
                    let v = s ^ usize::from(g < 48);
                    assert!(m.e[j][2 * v] == BL);
                    let net = fee[i][s] + fee[j][v] + if s == 0 { z } else { -z };
                    assert!(net >= 0, "{key:?} slot {s} loss{net}");
                    count += 1;
                    lo = lo.min((net, raw, 1 - s));
                }
            }
        }
        assert_eq!(edges.len(), 12 * (raw + 2));
        assert_eq!(p.len(), 16 * (raw + 1));
        println!("raw {raw} allowed {n} marked {count} minimum {lo:?} denominator {UNIT}");
    }
}
fn main() {
    raw::test(&std::env::args().nth(1).unwrap());
}
