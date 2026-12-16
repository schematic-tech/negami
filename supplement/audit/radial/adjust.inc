// Recover the two marked-corner allowances from the arm bounds.
// A side is encoded as twice the exposed slot plus 1 for after,
// 0 for before. This is the side at the high contact.
struct Adjust {
    paired: Vec<[i64; 4]>,
    single: Vec<i64>,
    portals: HashSet<[E; 2]>,
}
fn nominal(x: i64) -> i64 {
    547 + (x.max(0) + 1) / 2
}
impl Adjust {
    fn read(r: &Reading, donor: &str) -> Self {
        let x = file("slots.txt")
            .map(|l| numbers(&l)[0])
            .collect::<Vec<_>>();
        assert_eq!(x.len(), N);
        let fees = file("pairs.txt")
            .map(|s| {
                let v = numbers(&s);
                ([v[0] as usize, v[1] as usize, v[2] as usize], v[3])
            })
            .collect::<HashMap<_, _>>();
        let he = binary(&format!("{donor}/q139.he"), 4)
            .chunks_exact(4)
            .map(|v| i64::from(ints::<1>(v)[0]))
            .collect::<Vec<_>>();
        let hh = binary(&format!("{donor}/q139.hh"), 8);
        assert_eq!(he.len(), 2 * N);
        let data = binary("wide.edges", 12);
        let side = binary("wide.sides", 16);
        let mut floor = vec![0i64; 2 * N];
        for i in 0..N {
            if r.mark[i] {
                let y = (nominal(x[i]) - 2_060_000).max(0);
                floor[2 * i + 1] = y;
                floor[2 * r.next[i]] = y;
            }
        }
        let mut high = floor.clone();
        let mut live = vec![false; 2 * N];
        let mut active = vec![];
        let q2 = binary("q2expanded.bin", 20);
        assert_eq!(q2.len() / 20, hh.len() / 8);
        for (k, (edge, bill)) in data[12..]
            .chunks_exact(12)
            .zip(side.chunks_exact(16))
            .enumerate()
            .skip(1)
        {
            if i64::from_le_bytes(bill[..8].try_into().unwrap()) == i64::MAX {
                continue;
            }
            let [u, v, flags] = ints::<3>(edge).map(|a| a as usize);
            let g = flags / 8;
            let p = fees.get(&[u, v, g]).copied().unwrap_or(0);
            for pre in [0, 1] {
                if flags & (2 >> pre) == 0 {
                    continue;
                }
                let which = 2 * k + pre;
                let second = pre ^ usize::from(g < 48);
                let ends = [(u, pre), (v, second)];
                let [a, b] = ends.map(|(i, s)| if s == 0 { i } else { r.prev[i] });
                assert!(r.mark[a] && r.mark[b]);
                let y = x[a] + x[b] + if pre == 0 { p } else { -p };
                let price = nominal(y).min(9_100_000);
                let arms = ends.map(|(i, s)| {
                    if s == 0 {
                        2 * r.next[i]
                    } else {
                        2 * r.prev[i] + 1
                    }
                });
                for j in arms {
                    live[j] = true;
                    high[j] = high[j].max(price);
                }
                let prev = ints::<1>(&q2[20 * active.len()..])[0] as usize;
                assert_eq!(which, prev);
                active.push((which, arms, y));
            }
        }
        assert_eq!(active.len(), hh.len() / 8);
        let mut delimited = HashSet::new();
        for l in file(&format!("{donor}/q139.allow")) {
            let h = l.parse::<usize>().unwrap();
            for &e in &r.high[h] {
                if e[0] == B || e[2] == B {
                    for g in 0..96 {
                        delimited.insert(r.view(g, exch(e)));
                    }
                }
            }
        }
        let restricted = r
            .low
            .iter()
            .map(|e| delimited.contains(e))
            .collect::<Vec<_>>();
        println!(
            "Low slots in exceptional high orbits {}",
            restricted.iter().filter(|&&b| b).count()
        );
        let mut reversals = 0;
        let mut collapsed = 0;
        let mut paired = Vec::new();
        for ((id, [l, u], y), ends) in active.into_iter().zip(hh.chunks_exact(8)) {
            let [a, b] = ints::<2>(ends).map(i64::from);
            // The same exposed arm can serve both ends of a reflected
            // low pair. Either ordering must then earn either allowance.
            let [a, b] = if l == u {
                collapsed += usize::from(a.min(high[l]) != b.min(high[u]));
                [a.min(b); 2]
            } else {
                [a, b]
            };
            let ml = a.min(high[l]);
            let mr = b.min(high[u]);
            let need = nominal(y).min(9_100_000);
            assert!(ml >= need && mr >= need);
            let fixed = ints::<3>(&data[12 * (1 + id / 2)..])[2] & 4 != 0;
            let value = |k: usize, v: i64| {
                if !fixed {
                    v
                } else if restricted[k / 2] {
                    v.max(floor[k])
                } else {
                    high[k]
                }
            };
            let add = value(l, ml) + value(u, mr) - y.max(0) - 547;
            reversals += usize::from(add != ml + mr - y.max(0) - 547);
            assert!(add >= 0);
            paired.push([id as i64, add, he[u].min(high[u]), he[l].min(high[l])]);
        }
        let mut single = Vec::new();
        let mut portals = HashSet::new();
        for i in 0..N {
            let j = r.next[i];
            let cap = nominal(x[i]);
            let pay = |k: usize| {
                if live[k] {
                    cap.max(2_060_000 + high[k].min(he[k]))
                } else {
                    cap
                }
            };
            single.push(pay(2 * i + 1) + pay(2 * j) - x[i].max(0));
            if !r.mark[i] {
                continue;
            }
            for g in 0..96 {
                let mut pair = [exch(r.view(g, r.low[j])), exch(r.view(g, r.low[i]))];
                if g >= 48 {
                    pair.reverse();
                }
                portals.insert(pair);
            }
        }
        println!(
            "Paired allowances {}, equal-arm reductions {collapsed}, reversal changes {reversals}, marked portal signatures {}",
            paired.len(),
            portals.len()
        );
        Self {
            paired,
            single,
            portals,
        }
    }
    fn amount(&self, i: usize, p: E, q: E, base: i64) -> i64 {
        if self.portals.contains(&[p, q]) {
            base
        } else {
            2 * base + self.single[i]
        }
    }
}
