// Independent checks of the per-turn allocation. All prices use native
// numerator units. The wide.edges rows include ineligible contacts.
use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{BufRead, BufReader};
const D: i128 = 28_800_000;
const N: usize = 654907;
fn lines(n: &str) -> impl Iterator<Item = String> {
    BufReader::new(File::open(n).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn rows(n: &str) -> impl Iterator<Item = Vec<i64>> {
    lines(n).map(|s| {
        s.split_ascii_whitespace()
            .map(|x| x.parse().unwrap())
            .collect()
    })
}
fn prices(n: &str, kind: &str) -> BTreeMap<usize, i128> {
    let mut a = lines(n);
    assert_eq!(a.next().unwrap(), D.to_string());
    let mut v = BTreeMap::new();
    for line in a {
        let mut p = line.split_ascii_whitespace();
        if p.next() != Some(kind) {
            continue;
        }
        assert!(
            v.insert(
                p.next().unwrap().parse().unwrap(),
                p.next().unwrap().parse().unwrap()
            )
            .is_none()
        );
    }
    v
}
fn inverse() -> [usize; 96] {
    let mut perms = vec![];
    for x in 0..6 {
        for y in 0..6 {
            for z in 0..6 {
                if x / 2 != y / 2 && y / 2 != z / 2 && x / 2 != z / 2 {
                    perms.push([x, x ^ 1, y, y ^ 1, z, z ^ 1]);
                }
            }
        }
    }
    std::array::from_fn(|i| {
        perms
            .iter()
            .position(|r| r.map(|v| perms[i % 48][v]) == [0, 1, 2, 3, 4, 5])
            .unwrap()
            + i / 48 * 48
    })
}
fn main() {
    std::env::set_current_dir(std::env::args().nth(1).unwrap()).unwrap();
    let inv = inverse();
    let mut req = BTreeSet::new();
    let mut pair_req = BTreeSet::new();
    let mut r = rows("active.req");
    while let Some(s) = r.next() {
        if (500000000..600000000).contains(&s[0]) {
            assert_eq!(r.next().unwrap()[0], s[0] + 100000000);
            continue;
        }
        if (600000000..700000000).contains(&s[0]) {
            assert!(req.insert((s[0] - 600000000) as usize));
        } else {
            assert!((400000000..500000000).contains(&s[0]));
            pair_req.insert((s[0] - 400000000) as usize);
        }
    }
    let cost = prices("duty.txt", "b");
    let mut literals = BTreeMap::new();
    let mut one = 0;
    let mut one_req = 0;
    let mut payer_type = BTreeMap::new();
    let mut combinations = [0usize; 4];
    for l in lines("active.links") {
        let mut p = l.split_ascii_whitespace();
        let k = p.next().unwrap().parse::<usize>().unwrap();
        let is_p = match p.next().unwrap() {
            "P" => true,
            "I" => false,
            _ => panic!(),
        };
        let raw = p.next().unwrap().parse::<usize>().unwrap();
        let also = if is_p {
            pair_req.contains(&raw)
        } else {
            req.contains(&raw)
        };
        combinations[2 * usize::from(is_p) + usize::from(also)] += 1;
        if let Some(prior) = payer_type.insert(k, is_p) {
            assert_eq!(prior, is_p);
        }
    }
    for row in rows("active.arms") {
        let [key, h, t, i, g, j, f]: [usize; 7] = row
            .into_iter()
            .map(|v| usize::try_from(v).unwrap())
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();
        assert!((730000000..740000000).contains(&key));
        assert!(cost.get(&key).copied().unwrap_or(0) >= 0);
        let state = [h, t, i, g, j, f];
        assert!(literals.insert(state, key).is_none());
        assert!(i != N || j != N);
        assert_eq!(payer_type[&key], i != N && j != N);
        if i == N || j == N {
            let (k, g0, r0) = if j == N {
                assert_eq!(f, 0);
                (i, g, 0)
            } else {
                assert_eq!(g, 0);
                (j, f, 1)
            };
            let s = 2 * k + (r0 ^ usize::from(g0 >= 48));
            one += 1;
            if req.contains(&s) {
                one_req += 1;
            }
        }
    }
    let mut traded = BTreeSet::new();
    let mut overlap = 0;
    let mut negative = 0;
    let mut overlap_paid = 0;
    for row in rows("pw24.trade") {
        let [h, t, p, i, g] = std::array::from_fn(|j| row[j] as usize);
        let s = 2 * i + (p ^ usize::from(g >= 48));
        assert!(req.contains(&s));
        let mut state = [h, t, N, 0, N, 0];
        state[2 + 2 * p] = i;
        state[3 + 2 * p] = inv[g];
        assert!(traded.insert(state));
        if let Some(k) = literals.get(&state) {
            overlap += 1;
            if cost.get(k).copied().unwrap_or(0) > 0 {
                overlap_paid += 1;
            }
        }
        let x = row[5];
        assert!(cost.get(&(x.unsigned_abs() as usize)).copied().unwrap_or(0) >= 0);
        if x < 0 {
            negative += 1;
            assert!(matches!((s, x), (68743, -700000000) | (41732, -700000001)));
        }
    }
    println!(
        "730 {} single {one} single with 600 {one_req}",
        literals.len()
    );
    println!("730 link counts [I, I+600, P, P+400] {combinations:?}");
    println!(
        "700 with 600 {} negative {negative} overlap 730 {overlap} paid {overlap_paid}",
        traded.len()
    );
    println!("PASS");
}
