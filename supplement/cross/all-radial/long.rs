//! Test each actual long exposure against the ordinary signed level.
//! The turn and internal low-low terms belong to the openings check.
use super::*;
use observations::Catalog;
use readings::Book;

pub fn check(l: &Low, p: &Prices, names: &Catalog, book: &Book) {
    let mut duty = HashMap::new();
    for s in lines("duty.txt").skip(1) {
        let mut w = s.split_ascii_whitespace();
        let role = w.next().unwrap().as_bytes()[0];
        let id = w.next().unwrap().parse::<usize>().unwrap();
        let value = w.next().unwrap().parse::<i128>().unwrap();
        assert!(duty.insert((role, id), value).is_none());
    }
    let mut costs = HashMap::new();
    for row in lines("angle.fees") {
        let v = row
            .split_ascii_whitespace()
            .map(|s| s.parse::<i128>().unwrap())
            .collect::<Vec<_>>();
        let [i, t, j, p, q, c] = <[i128; 6]>::try_from(v).unwrap();
        if [j, p, q] == [0; 3] {
            assert!(costs.insert((i as usize, t as usize), c).is_none());
        }
    }
    assert_eq!(costs.len(), 65);
    let fee = |role, id| duty.get(&(role, id)).copied().unwrap_or(0);
    let mut n = [0usize; 3];
    let mut margins = [i128::MAX; 2];
    for u in 0..N {
        for t in 0..2 {
            if l.record[u][2 * t] != BL {
                continue;
            }
            let q = if l.selected[u] {
                i128::from(p.v[2 * N + 2 * u + t])
            } else {
                33_000_000 * D1
            };
            let k = 2_060_000 * D1;
            let hd = k + if l.hot[u] {
                fee(b'b', u) + fee(b'b', 710_000_000 + u)
            } else {
                0
            };
            let ed = k + if l.hot[u] {
                fee(b'e', u)
            } else {
                1_657_500 * D1
            };
            let sign = if t == 1 { 1 } else { -1 };
            let extra = costs.get(&(u, t)).copied().unwrap_or(0);
            let e =
                (2 * (q - sign * i128::from(p.exterior(l, u))) + ed) * (LAMBDA / D1) - 2 * extra;
            assert!(e >= 0, "long exterior {u} {t}");
            margins[1] = margins[1].min(e);
            n[1] += 1;
            let side = &book.side[u][t];
            let bound = if names.enabled[u] {
                side.ordinary
            } else {
                Some(0)
            };
            if let Some(upper) = bound {
                let margin = (2 * (q - i128::from(upper)) + hd) * (LAMBDA / D1);
                assert!(margin >= 0, "long high {u} {t}");
                margins[0] = margins[0].min(margin);
                n[0] += 1;
                for group in &side.groups {
                    for sight in side.read(group) {
                        assert!(sight.value <= upper);
                        n[2] += 1;
                    }
                }
            } else {
                assert_eq!(side.len(), 0);
            }
        }
    }
    println!(
        "Long H exposures {} E exposures {} H presentations {} least H and E margins {margins:?}",
        n[0], n[1], n[2]
    );
}
