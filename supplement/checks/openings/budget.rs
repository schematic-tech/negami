// A local capacity check at an exterior occurrence.
// Input face inequalities and the four designated H receipts are external.
#[allow(dead_code)]
#[path = "../../lib/turns/support.rs"]
mod support;
use std::{
    collections::{HashMap, HashSet},
    fs::File,
    io::{BufRead, BufReader},
};
const DEN: i64 = 2395008;
const C: i64 = 39000000;
const A: i64 = 32700000;
const K: i64 = 2060000;
const F: i64 = 174166;
const B: i64 = 15849001;
const BL: u16 = 1296;
fn lines(d: &str, p: &str) -> impl Iterator<Item = String> + use<> {
    BufReader::new(File::open(format!("{d}/{p}")).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn capacities() {
    // Neighbour 0 low, 1 exterior, 2 high without, 3 high with transfer.
    // At a high with no transfer take the strongest permitted claim.
    let mut modes = [0; 6];
    let mut tight = 0;
    for left in 0..4 {
        for right in 0..4 {
            let n = i64::from(left == 0) + i64::from(right == 0);
            let transfer = i64::from(left == 3) + i64::from(right == 3);
            let assisted = transfer == 0;
            for (face, opposite) in [(3, false), (4, false), (4, true), (5, false)] {
                let (kind, ordinary, per_turn, mark, side) = match (face, n, opposite) {
                    (3, 1, _) => (0, 0, F, 0, 758750 + 1100000 * i64::from(assisted)),
                    (3, 2, _) => (1, 0, F, 0, 0),
                    (4, 1 | 2, false) => (2, n * 16350000, n * 87083, n * 1030000, 0),
                    (4, 1, true) => (3, A, F, 0, 758750 + 1100000 * i64::from(assisted)),
                    (4, 2, true) => (4, A, F, 0, 0),
                    _ => (5, 0, 0, 0, 0),
                };
                modes[kind] += 1;
                assert!(ordinary <= A * i64::from(face >= 4));
                assert!(per_turn <= F);
                assert!(mark <= K * i64::from(face >= 4 && !opposite));
                let side_limit = (2 - n) * 758750 + (2 - n - transfer) * 1100000;
                assert!(side <= side_limit);
                if side == side_limit
                    && per_turn == F
                    && ordinary == A * i64::from(face >= 4)
                    && mark == K * i64::from(face >= 4 && !opposite)
                {
                    tight += 1;
                }
            }
        }
    }
    println!("I3 P3 I4 P4 W rest {modes:?}, saturated {tight}");
    // Gross budget left after applying the worst directed exterior costs.
    let mut tests = 0;
    let mut smallest = (i64::MAX, 0);
    let cold = (12 * (140175i64 - 85000) * (199584000000000 / 1000000)
        - 12 * 8376620000i64
        - (4 * 45737200000i64).max(3 * 87041200000))
        / DEN;
    assert_eq!(cold, 55024001);
    let mut outside_min = i64::MAX;
    for d in 4i64..=24 {
        let mut excess = vec![];
        if d <= 9 {
            excess.push(0)
        } // Every explicit exterior.
        if d <= 11 {
            excess.push(55000061 - C - B)
        } // Lower bound over all other registered exterior owners.
        // Outside the register, each distinguished slot adds 34 million
        // to the owner's lower bound, covering both incident turns.
        for n in 0..=d {
            let free = 2508000 + d * (cold - C - B - 104500 - F) + n * 34_000_000;
            let required = 2 * n * 17_000_000;
            assert!(free >= required);
            outside_min = outside_min.min(free - required);
        }
        excess.push(cold - C - B);
        for r in 0..=d {
            for j in 0..=d - r {
                for m in 0..=d {
                    for t in 0..=m {
                        for &extra in &excess {
                            tests += 1;
                            let have = C * d + 209000 * (12 - 2 * d - m) + d * extra;
                            let committed = 34969000 * d - 2269000 * m
                                + 1657500 * r
                                + K * (r + t)
                                + 2200000 * j;
                            let demand = F * d
                                + 2 * 758750 * (d - r)
                                + 2 * 1100000 * (d - r - j)
                                + 2060000 * (m - t);
                            let left = have - committed - demand;
                            assert_eq!(left, 2508000 + (extra - 104500 - F) * d);
                            assert!(left >= 0);
                            smallest = smallest.min((left, d));
                        }
                    }
                }
            }
        }
    }
    println!("aggregate count {tests} least {smallest:?}");
    println!(
        "outside register least after two guarded payments per distinguished slot {outside_min}"
    );
}
type Record = [u16; 6];
fn at(d: &support::Dict, w: &[u16], k: usize) -> Record {
    let n = w.len() / 2;
    let (p, s) = ((k + n - 1) % n, (k + 1) % n);
    let (a, b, c) = (w[2 * p + 1], w[2 * k], w[2 * k + 1]);
    [
        if a == BL { BL } else { w[2 * p] },
        b,
        if c == BL { BL } else { w[2 * s] },
        c,
        d.inv[b as usize],
        d.inv[a as usize],
    ]
}
fn row(s: &str) -> Vec<u16> {
    s.split_whitespace()
        .skip(5)
        .map(|z| z.parse().unwrap())
        .collect()
}
fn main() {
    let dir = std::env::args().nth(1).unwrap();
    let d = &dir;
    capacities();
    let mut by = [0; 10];
    let mut least = i64::MAX;
    for s in lines(d, "ex140.txt") {
        let rate = s.split_whitespace().next().unwrap().parse::<i64>().unwrap();
        let degree = (s.split_whitespace().count() - 5) / 2;
        assert!(degree >= 4);
        by[degree] += 1;
        let floor = rate / (degree as i64 * DEN);
        assert!((C..55000000).contains(&floor));
        least = least.min(floor - C);
    }
    assert_eq!(by.iter().sum::<i32>(), 639008);
    println!("explicit {by:?} least whole increment {least}");

    let mut dict = support::Dict::new();
    dict.inv.push(BL);
    dict.rev.push(BL);
    for map in &mut dict.maps {
        map.push(BL);
    }
    let selected = include_str!("../../generated/selected.txt")
        .lines()
        .map(|l| l.parse::<usize>().unwrap())
        .collect::<HashSet<_>>();
    let mut cards = HashMap::<Record, Vec<usize>>::new();
    let mut sparse = vec![];
    let mut mark = vec![];
    for (k, l) in lines(d, "below").enumerate() {
        let w = row(&l);
        for i in 0..w.len() / 2 {
            let rec = at(&dict, &w, i);
            let slot = sparse.len();
            cards.entry(rec).or_default().push(slot);
            sparse.push(!selected.contains(&k));
            mark.push([rec[0] == BL, rec[2] == BL]);
        }
    }
    assert_eq!(sparse.len(), 654907);
    assert_eq!(selected.len(), 14004);
    let mut tt = 0;
    let mut hits = HashSet::new();
    for l in lines(d, "values.txt").skip(1) {
        let mut v = l.split_whitespace();
        if v.next() != Some("v") {
            continue;
        }
        let id = v.next().unwrap().parse::<usize>().unwrap();
        if id >= 2 * sparse.len() {
            continue;
        }
        let value = v.next().unwrap().parse::<i128>().unwrap();
        assert!(hits.insert(id));
        let s = id / 2;
        if sparse[s] && mark[s].iter().any(|&b| b) {
            assert_eq!(value, 0);
        }
        if value != 0 && id % 2 == 1 {
            assert!(sparse[s] && mark[s] == [false, false]);
            tt += 1;
        }
    }
    let cnt = (0..sparse.len())
        .filter(|&j| sparse[j] && mark[j] != [false, false])
        .count();
    println!("other slots incident with a mark {cnt} nonzero other E levels TT {tt}");
    assert_eq!((cnt, tt), (63864, 757));
    let mut actual = HashMap::<usize, u8>::new();
    for l in lines(d, "e119exc.txt") {
        let (u, v) = l.split_once(' ').unwrap();
        assert!(
            actual
                .insert(u.parse().unwrap(), v.parse().unwrap())
                .is_none()
        );
    }
    let mut expected = HashMap::<usize, u8>::new();
    let mut raw = 0;
    // Consider both actual faces of one E-H transfer. At H, the edge
    // to L is immediately before or immediately after the receiving slot.
    for (id, line) in lines(d, "high.txt").enumerate() {
        let r = match id {
            84037 | 84717 => 4,
            302464 | 217109 => 3,
            _ => continue,
        };
        let w = row(&line);
        let n = w.len() / 2;
        for t in [false, true] {
            let j = if t { (r + n - 1) % n } else { (r + 1) % n };
            let [a, b, c, e, f, g] = at(&dict, &w, j);
            let marked = if t { c == BL } else { a == BL };
            for map in &dict.maps {
                for neg in [false, true] {
                    let y = if neg {
                        [g, f, e, c, b, a].map(|z| dict.rev[z as usize])
                    } else {
                        [e, f, g, a, b, c]
                    };
                    let record = y.map(|z| map[z as usize]);
                    let low_after = if neg { t } else { !t };
                    for &s in cards.get(&record).into_iter().flatten() {
                        raw += 1;
                        assert_eq!(mark[s][usize::from(low_after)], marked);
                        let bit = match (marked, low_after) {
                            (false, false) => 1,
                            (false, true) => 2,
                            (true, false) => 4,
                            (true, true) => 8,
                        };
                        *expected.entry(s).or_default() |= bit;
                    }
                }
            }
        }
    }
    assert_eq!(actual, expected);
    let bits: [usize; 4] =
        std::array::from_fn(|k| actual.values().filter(|&&v| v & (1 << k) != 0).count());
    println!(
        "receiver matches {raw} slots {} bits {bits:?}",
        actual.len()
    );
    println!("PASS");
}
