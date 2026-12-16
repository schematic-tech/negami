//! A compensation can be positive only when both Q updates are present.
//! Restrict the search by that necessary condition before matching any owner.
use super::*;
use observations::Catalog;

pub fn check(c: &Charts, l: &Low, p: &Prices, names: &Catalog) {
    let mut flags = vec![0u8; N];
    for &(i, t, _) in names.q.keys() {
        flags[i] |= 1 << t;
        assert_eq!(l.record[i][2 * t], BL, "unmarked Q update");
    }
    let mut bins = [0usize; 4];
    for &v in &flags {
        bins[v as usize] += 1;
    }
    println!("Q support none, before, after, both {bins:?}");

    // Rebuild ordinary lists only at the slots where clipping could matter.
    let mut ordinary = HashMap::<Exposure, Vec<i64>>::new();
    for path in ["parts.txt", "synthetic.txt", "updates.txt"] {
        for text in lines(path) {
            if text.starts_with("Q ") {
                continue;
            }
            let row = text.strip_prefix("I ").unwrap_or(&text);
            let (id, (i, t, rec)) = exposure(row, path != "synthetic.txt");
            if flags[i] != 3 {
                continue;
            }
            let key = if path == "updates.txt" {
                exchange(rec)
            } else {
                rec
            };
            let amount = if path == "parts.txt" {
                p.v[id]
            } else {
                p.j[id]
            };
            ordinary.entry((i, t, key)).or_default().push(amount);
        }
    }
    let high = lines("high.txt")
        .map(|row| c.owner(&row))
        .collect::<Vec<_>>();
    assert_eq!(high.len(), HIGH);
    let neighbors = |h: usize, k: usize, g: usize| {
        let a = &high[h];
        let n = a.len();
        let forward = if g < 48 { 1 } else { n - 1 };
        [
            c.act(g, a[(k + forward) % n]),
            c.act(g, a[(k + n - forward) % n]),
        ]
    };
    let mut named = HashSet::new();
    let mut grouped = HashMap::new();
    for file in ["levels.txt", "literal.txt"] {
        for line in lines(file) {
            let [_, i, h, k, g] = ints(&line);
            if flags[i] != 3 {
                continue;
            }
            assert_eq!(c.act(g, high[h][k]), exchange(l.record[i]));
            named.insert((h, k, i, g));
            if file == "levels.txt" {
                *grouped.entry((i, neighbors(h, k, g))).or_insert(0usize) += 1;
            }
        }
    }

    let mut needed = HashMap::<Record, Vec<(usize, usize)>>::new();
    for i in 0..N {
        if flags[i] != 3 {
            continue;
        }
        // Neither side has a triangular test at these slots.
        assert!(l.marked(i) && l.marked(l.prev[i]));
        for g in 0..96 {
            let query = c.act(c.inv[g], exchange(l.record[i]));
            needed.entry(query).or_default().push((i, g));
        }
    }

    let mut table = HashMap::new();
    let mut rows = lines("radial.qq");
    assert_eq!(rows.next().unwrap().parse::<i128>().unwrap(), D1);
    for line in rows {
        let [h, k, i, g, value] = ints(&line);
        assert!(
            value > 0
                && table
                    .insert((h, k, i, g), i64::try_from(value).unwrap())
                    .is_none()
        );
    }
    let mut matched = 0;
    let mut dual = 0;
    let mut crossing = 0;
    let mut named_crossing = 0;
    let mut clipped = 0;
    let mut positive = 0;
    let mut reflected = 0;
    let mut peak = 0;
    for (h, a) in high.iter().enumerate() {
        for (k, e) in a.iter().enumerate() {
            let Some(opts) = needed.get(e) else { continue };
            for &(i, g) in opts {
                assert_eq!(c.act(g, *e), exchange(l.record[i]));
                matched += 1;
                let pair = neighbors(h, k, g);
                let [r, s] = pair;
                let (Some(&u), Some(&v)) = (names.q.get(&(i, 0, r)), names.q.get(&(i, 1, s)))
                else {
                    continue;
                };
                dual += 1;
                let (x, y) = (p.j[u], p.j[v]);
                if x <= y {
                    continue;
                }
                crossing += 1;
                let key = (h, k, i, g);
                // A primary name fixes both endpoints to the same level.
                if named.contains(&key) || grouped.get(&(i, pair)) == Some(&1) {
                    named_crossing += 1;
                    continue;
                }
                let choices = |t: usize, record: Record| {
                    let mut entries = ordinary[&(i, t, WILD)].clone();
                    if let Some(values) = ordinary.get(&(i, t, record)) {
                        entries.extend(values);
                    }
                    entries
                };
                let lo = *choices(0, r).iter().max().unwrap();
                let hi = *choices(1, s).iter().min().unwrap();
                assert!(lo <= hi);
                let excess = x.clamp(lo, hi) - y.clamp(lo, hi);
                assert!(excess >= 0);
                clipped += usize::from(excess != x - y);
                if excess == 0 {
                    continue;
                }
                assert_eq!(table.remove(&key), Some(excess), "payment at {key:?}");
                peak = peak.max(excess);
                positive += 1;
                reflected += usize::from(g >= 48);
            }
        }
    }
    assert!(table.is_empty(), "unexplained compensation");
    println!(
        "Two-sided matches {matched} applicable Q pairs {dual} crossings {crossing} named {named_crossing} changed by clipping {clipped}"
    );
    println!("Exact positive payments {positive} reflected {reflected} peak numerator {peak}");
}
