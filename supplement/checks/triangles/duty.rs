//! Support of the signed singleton and pair replacements in the open ledger.
//! Arguments are specified in the hand audit.
use std::collections::{BTreeSet, HashMap};
use std::fs::read_to_string;
type Id = usize;
type Z = i128;
const SLOTS: usize = 654907;
const EDGES: usize = 28997079;
const INF: i64 = 1 << 59;
const U: i64 = 2395008;
fn list(path: &str) -> Vec<Vec<i64>> {
    read_to_string(path)
        .unwrap()
        .lines()
        .map(|l| {
            l.split_ascii_whitespace()
                .map(|s| s.parse().unwrap())
                .collect()
        })
        .collect()
}
fn one(path: &str, n: usize) -> BTreeSet<Id> {
    let mut s = BTreeSet::new();
    for a in list(path) {
        assert_eq!(a.len(), 1);
        assert!(s.insert(a[0] as Id));
    }
    assert_eq!(s.len(), n);
    s
}
fn bytes<const K: usize, T>(path: &str, n: usize, decode: fn([u8; K]) -> T) -> Vec<T> {
    let a = std::fs::read(path).unwrap();
    assert_eq!(a.len(), n * K);
    a.chunks_exact(K)
        .map(|v| decode(v.try_into().unwrap()))
        .collect()
}
fn main() {
    let arg = std::env::args().collect::<Vec<_>>();
    assert_eq!(arg.len(), 8);
    let d = &arg[1];
    let selected = one(&format!("{d}/selected.txt"), 14004);
    let t = one(&format!("{d}/statall"), 877);
    assert!(t.is_subset(&selected));
    let mut owners = vec![];
    let mut marked = vec![];
    for (v, a) in list(&format!("{d}/wide.rows")).iter().enumerate() {
        assert_eq!(a.len() % 2, 1);
        let marks = a[6..]
            .iter()
            .step_by(2)
            .map(|&v| v == 1296)
            .collect::<Vec<bool>>();
        let n = marks.len();
        assert!((4..=24).contains(&n));
        for i in 0..n {
            owners.push(v);
            marked.push((marks[(i + n - 1) % n], marks[i]));
        }
    }
    assert_eq!(owners.len(), SLOTS);
    let mut mx = [i64::MIN; 2];
    let mut count_x = 0;
    for (i, row) in read_to_string(format!("{d}/slots.txt"))
        .unwrap()
        .lines()
        .enumerate()
    {
        let x = row
            .split_ascii_whitespace()
            .next()
            .unwrap()
            .parse::<i64>()
            .unwrap();
        let a = usize::from(marked[i].1);
        mx[a] = mx[a].max(x);
        count_x += 1;
    }
    assert_eq!(count_x, SLOTS);
    assert_eq!(mx, [18199303, 7499259]);
    let mut fee = 0i64;
    for line in read_to_string(format!("{d}/pairs.txt")).unwrap().lines() {
        let y = line
            .split_ascii_whitespace()
            .map(|s| s.parse::<i64>().unwrap())
            .collect::<Vec<_>>();
        let (b, a) = marked[y[0] as usize];
        if a || b {
            fee = fee.max(y[3].abs());
        }
    }
    assert_eq!(fee, 11558373);
    println!("defaults {mx:?} marked fee {fee}");
    let hot = |i: Id| t.contains(&owners[i]);
    let sel = |i: Id| selected.contains(&owners[i]);
    let direct = one(&arg[4], 99);
    let mut pair = HashMap::new();
    let mut single = BTreeSet::new();
    let mut walls = BTreeSet::new();
    let mut it = list(&arg[3]).into_iter();
    while let Some(a) = it.next() {
        assert_eq!(a.len(), 8);
        let k = a[0] as Id;
        match k / 100000000 {
            4 => {
                let s = k - 400000000;
                if let Some(old) = pair.insert(s, a[4]) {
                    assert_eq!(old, a[4]);
                }
            }
            5 => {
                walls.insert((a[5], a[6], a[7]));
                let b = it.next().unwrap();
                assert_eq!(b.len(), 8);
                assert_eq!(b[0] / 100000000, 6);
            }
            6 => {
                single.insert(k - 600000000);
            }
            _ => panic!("unexpected key {k}"),
        }
    }
    assert_eq!(
        (pair.len(), walls.len(), single.len()),
        (21350, 145980, 315)
    );
    let data = read_to_string(&arg[2]).unwrap();
    let mut it = data.lines();
    assert_eq!(it.next(), Some("28800000"));
    let mut prices = HashMap::new();
    for l in it {
        let mut col = l.split_ascii_whitespace();
        let a = col.next().unwrap();
        let k = col.next().unwrap().parse::<usize>().unwrap();
        let y = col.next().unwrap().parse::<Z>().unwrap();
        assert!(col.next().is_none());
        assert!(prices.insert((a, k), y).is_none());
    }
    let mut mat = vec![];
    for x in 0..6 {
        for y in 0..6 {
            for z in 0..6 {
                if x / 2 != y / 2 && y / 2 != z / 2 && x / 2 != z / 2 {
                    mat.push([x, x ^ 1, y, y ^ 1, z, z ^ 1]);
                }
            }
        }
    }
    assert_eq!(mat.len(), 48);
    let inv: [usize; 96] = std::array::from_fn(|g| {
        mat.iter()
            .position(|p| p.map(|b| mat[g % 48][b]) == [0, 1, 2, 3, 4, 5])
            .unwrap()
            + 48 * (g / 48)
    });
    let edge = bytes(
        &format!("{d}/wide.edges"),
        3 * (EDGES + 1),
        u32::from_le_bytes,
    );
    assert_eq!(&edge[..6], &[104290, 654907, 28997079, 0, 0, 0]);
    let get = |k: usize| {
        let i = 3 * (k + 1);
        (edge[i] as usize, edge[i + 1] as usize, edge[i + 2] as usize)
    };
    let h = bytes(&arg[6], 2 * EDGES, i64::from_le_bytes);
    let e = bytes(&arg[7], 2 * EDGES, i32::from_le_bytes);
    let mut fx = 0;
    for k in 1..EDGES {
        let (i, j, bits) = get(k);
        let g = bits / 8;
        let fixed = i == j && g < 48 && inv[g] == g;
        assert_eq!(fixed, bits & 4 != 0);
        assert_eq!(
            bits & 3,
            usize::from(marked[i].0) + 2 * usize::from(marked[i].1)
        );
        if fixed && bits & 2 == 0 {
            fx += 1;
            assert_eq!(bits & 1, 0);
            assert_eq!(h[2 * k], h[2 * k + 1]);
            assert_eq!(e[2 * k], e[2 * k + 1]);
        }
    }
    let mut caps = [0; 4];
    for (&s, &amount) in &pair {
        let (_, _, bits) = get(s / 2);
        assert!(s % 2 == 0 || bits & 4 == 0);
        assert_eq!(bits & (2 >> (s % 2)), 0);
        caps[if h[s] == INF {
            0
        } else {
            match h[s].cmp(&((amount + 30000000) * U)) {
                std::cmp::Ordering::Less => 1,
                std::cmp::Ordering::Equal => 2,
                std::cmp::Ordering::Greater => 3,
            }
        }] += 1;
    }
    let r = bytes(&arg[5], 58000000 + 2 * SLOTS, i32::from_le_bytes);
    let mut other = vec![];
    for &k in &single {
        let y = prices[&("b", 600000000 + k)];
        if !sel(k / 2) {
            assert!(!hot(k / 2));
            assert!(y + Z::from(r[58000000 + k]) * 28800000 >= 0);
            other.push(k);
        }
    }
    let mut count = [0usize; 5];
    assert!(prices.get(&("b", 720000461)).copied().unwrap_or(0) == 0);
    for (i, key) in [(34371usize, 700000000), (20865, 700000001)] {
        assert!(sel(i) && !marked[i].1);
        assert!(prices.get(&("b", key)).copied().unwrap_or(0) >= 0);
    }
    for (&(a, k), &y) in &prices {
        if a == "b" && (600000000..700000000).contains(&k) {
            assert!(single.contains(&(k - 600000000)));
        }
        if y == 0 {
            continue;
        }
        match (a, k) {
            ("b" | "e", 0..SLOTS) => {
                assert!(hot(k));
                count[0] += 1;
            }
            ("b", 710000000..=710654906) => {
                let i = k - 710000000;
                assert!(hot(i) && direct.contains(&i));
                count[1] += 1;
            }
            ("b", 740000000..=740654906) => {
                let i = k - 740000000;
                let (l, r) = marked[i];
                assert!(hot(i) && l != r);
                count[2] += 1;
            }
            ("b" | "e", 210000000..=211309813) => {
                let i = (k - 210000000) / 2;
                assert!(hot(i));
                count[3] += 1;
            }
            ("b" | "e", 300000000..=357994157) => {
                let (i, j, _) = get((k - 300000000) / 2);
                assert!(hot(i) && hot(j));
                count[4] += 1;
            }
            ("b", 400000000..=457994157) => assert!(pair.contains_key(&(k - 400000000))),
            _ => (),
        }
    }
    assert_eq!(caps, [0, 21350, 0, 0]);
    println!("fixed triangular {fx} targeted lower bounds [missing,below,equal,above] {caps:?}");
    println!("non-selected specified H singles {other:?}");
    println!("nonzero base, 710, 740, 210, 300 ranges {count:?}");
    println!("PASS");
}
