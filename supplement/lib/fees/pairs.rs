use super::*;

pub fn check(
    m: &Map,
    p: &HashMap<WK, I>,
    arms: &HashMap<Bill, I>,
    ff: &HashMap<WK, I>,
    zz: &HashMap<WK, I>,
) {
    let mut by = HashMap::<Key, Vec<(WK, I, usize)>>::new();
    let mut keys = p.iter().map(|(&k, &v)| (k, v)).collect::<Vec<_>>();
    keys.sort_unstable();
    for (i, &([e, l, r], a)) in keys.iter().enumerate() {
        for h in [[e, l, r], [e, r, l].map(|x| flip(&m.d, x))] {
            let s = sg(m, h[0]);
            for &g in &m.best[first(h[0])] {
                if act(m, h[0], g) == s {
                    by.entry(s)
                        .or_default()
                        .push((h.map(|x| act(m, x, g)), a, i));
                }
            }
        }
    }
    for h in by.values_mut() {
        h.sort_unstable_by_key(|x| (-x.1, x.0));
        h.dedup();
    }
    let fit = four::prepare()
        .terms()
        .iter()
        .copied()
        .collect::<HashSet<_>>();
    let mut totals = [[0u64; 3]; 3];
    let mut pk = [i64::MIN; 3];
    for (i, &(k, a)) in keys.iter().enumerate() {
        let x = ex(k[0]);
        let h = sg(m, x);
        let mode = usize::from(x[0] == BL) + usize::from(x[2] == BL);
        let Some(v) = by.get(&h) else {
            continue;
        };
        let &g = m.best[first(x)]
            .iter()
            .find(|&&g| act(m, x, g) == h)
            .unwrap();
        let [e, l, r] = k.map(|x| act(m, x, g));
        assert_eq!(ex(e), h);
        for &([_, u, v], b, j) in v {
            let d = a + b;
            if d <= 0 {
                break;
            }
            if i > j {
                continue;
            }
            totals[mode][0] += 1;
            let t = [[h, r, ex(u)], [e, v, ex(l)]];
            if !t.into_iter().filter(|k| k[0][0] != BL).all(|[a, b, c]| {
                [[a, b], [b, c], [c, a]]
                    .into_iter()
                    .all(|[x, y]| possible(m, &fit, x, y))
            }) {
                continue;
            }
            totals[mode][1] += 1;
            let mut paid = 0;
            for ([x, y, w], ls, rs) in [(t[0], l, v), (t[1], u, r)] {
                let k = roleq(m, [x, y, w]);
                if x[0] == BL {
                    paid += get(zz, k);
                    continue;
                }
                paid += get(ff, k)
                    + get(arms, armkey(m, [x, y, w, ls]))
                    + get(
                        arms,
                        armkey(m, [rev(m, x), rev(m, w), rev(m, y), flip(&m.d, rs)]),
                    );
            }
            assert!(paid >= d, "pair {d} {paid}");
            totals[mode][2] += u64::from(d == paid);
            pk[mode] = pk[mode].max(d - paid);
        }
    }
    println!("positive compatible tight by marks {totals:?} excess {pk:?}");
}
