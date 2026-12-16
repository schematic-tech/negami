//! Recover the exterior triangle increments from the sparse preliminary rates.
//! The proof independently prices every side using the resulting table in §9.
#![allow(dead_code)]
include!("../lib/geometry.rs");
use std::collections::HashMap;
use std::io::{BufWriter, Write};

const SINGLE: usize = 58_000_000;
const ORDINARY: i64 = 34_969_000;
const DIRECT: i64 = 1_657_500;
const TRIANGLE: i64 = 103;

struct Pair {
    left: u32,
    right: u32,
    weight: i64,
}

fn main() {
    let n = Nat::make();
    let special: HashSet<_> = input("statall").map(|r| r[0] as usize).collect();
    let special_slot = |i: usize| special.contains(&n.who[i]);
    let mut seed = input("exterior.seed");
    let den = seed.next().unwrap()[0];
    assert_eq!(den, 9_580_032);
    let k = ORDINARY * den;
    let mut rates = HashMap::new();
    for r in seed {
        let [key, amount] = r.try_into().unwrap();
        assert!(
            rates
                .insert(usize::try_from(key).unwrap(), amount)
                .is_none()
        );
    }
    let rate = |key| rates.get(&key).copied().unwrap_or(0);
    let defaults: Vec<_> = input("slots.txt").map(|r| r[0]).collect();
    let gamma: HashMap<_, _> = input("gamma.txt")
        .map(|r| ([r[0], r[1], r[2]], r[3]))
        .collect();
    let slots = defaults.len();
    assert_eq!(slots, n.who.len());
    let bonus: Vec<_> = (0..slots)
        .map(|i| rate(i) - if special_slot(i) { DIRECT * den } else { 0 })
        .collect();
    let turn = |s: usize| if s % 2 == 0 { n.prev[s / 2] } else { s / 2 };
    let initial: Vec<_> = (0..2 * slots)
        .map(|s| {
            let t = turn(s);
            let amount = if n.q[t] {
                k
            } else {
                2 * (den * (defaults[t].max(0) + TRIANGLE) + rate(210_000_000 + s)) - k
            };
            amount + bonus[s / 2]
        })
        .collect();

    // Raw contact indices include ineligible contacts. Walk the sparse default
    // prices in the same lexicographic order as the contact enumeration.
    let mut prices = input("pairs.txt").peekable();
    let sides = bytes("wide.sides");
    let edges = bytes("wide.edges");
    assert_eq!(edges.len(), 12 * (sides.len() / 16 + 1));
    let mut pairs = Vec::with_capacity(31_800_119);
    let mut codes = Vec::with_capacity(pairs.capacity());
    for (id, data) in edges.chunks_exact(12).skip(1).enumerate().skip(1) {
        if sides[16 * id..16 * id + 8] == i64::MAX.to_le_bytes() {
            continue;
        }
        let [i, j, bits] = row::<3>(data).map(|a| usize::try_from(a).unwrap());
        let g = bits / 8;
        let address = [i as i64, j as i64, g as i64];
        let (price, tag) = if prices.peek().is_some_and(|p| p[..3] == address) {
            let p = prices.next().unwrap();
            (p[3], p[4])
        } else {
            (0, 0)
        };
        let end = |slot: usize, after: bool| {
            let t = if after { slot } else { n.prev[slot] };
            let u = if after { n.next[slot] } else { n.prev[slot] };
            let value = if tag == 0 {
                defaults[t]
            } else if after {
                gamma[&[t as i64, tag, 0]]
            } else {
                gamma[&[t as i64, 0, tag]]
            };
            (2 * u + usize::from(!after), value)
        };
        for side in 0..2 {
            if bits & (2 >> side) != 0 {
                continue;
            }
            let after = side == 0;
            let (s, a) = end(i, after);
            let (h, b) = end(j, after == (g >= 48));
            let code = 2 * id + if bits & 4 != 0 { 0 } else { side };
            let cost = a + b + if after { price } else { -price };
            let base = den * (cost.max(0) + TRIANGLE)
                + if special_slot(i) && special_slot(j) {
                    rate(300_000_000 + code)
                } else {
                    0
                };
            let weight = 2 * base + bonus[s / 2] + bonus[h / 2] - 2 * k;
            pairs.push(Pair {
                left: s as u32,
                right: h as u32,
                weight,
            });
            codes.push(code as u32);
        }
    }
    assert!(prices.next().is_none());
    assert_eq!(pairs.len(), 31_800_119);
    drop((edges, sides));

    // Least solution of the lower bounds on opposite sides. Each pass
    // extends paths by at least one edge. Stop only at a fixed point.
    let mut f = initial.clone();
    let mut passes = 0;
    loop {
        passes += 1;
        let mut changed = false;
        for p in &pairs {
            let (s, h) = (p.left as usize, p.right as usize);
            for (u, v) in [(s, h), (h, s)] {
                let candidate = f[v ^ 1] + p.weight;
                if candidate > f[u] {
                    f[u] = candidate;
                    changed = true;
                }
            }
        }
        assert!(f.chunks_exact(2).all(|a| a[0] + a[1] <= 2 * k));
        if !changed {
            break;
        }
    }
    // Midpoints between the lower bound and the reflected upper bound.
    // All values are doubled. Round only the final nonnegative surplus.
    let twice: Vec<_> = (0..2 * slots).map(|i| f[i] + 2 * k - f[i ^ 1]).collect();
    let mut file = BufWriter::new(File::create(path("e37single.bin")).unwrap());
    for s in 0..2 * slots {
        let amount = if !special_slot(s / 2) && !n.q[turn(s)] && n.q[turn(s ^ 1)] {
            let surplus = 2 * k - twice[s];
            assert!(surplus >= 0);
            i32::try_from(surplus / (4 * den)).unwrap()
        } else {
            0
        };
        file.write_all(&amount.to_le_bytes()).unwrap();
    }
    file.flush().unwrap();
    let grant = |v: i64| {
        assert!(v >= 0);
        i32::try_from(v / (4 * den)).unwrap()
    };
    let mut out = vec![0i32; SINGLE + 2 * slots];
    for s in 0..2 * slots {
        if !special_slot(s / 2) && !n.q[turn(s)] {
            out[SINGLE + s] = grant(twice[s] - 2 * initial[s]);
        }
    }
    for (p, code) in pairs.iter().zip(codes) {
        let (s, h) = (p.left as usize, p.right as usize);
        if special_slot(s / 2) && special_slot(h / 2) {
            continue;
        }
        let value = grant(twice[s] + twice[h] - 2 * p.weight - 4 * k);
        let old = std::mem::replace(&mut out[code as usize], value);
        assert!(old == 0 || old == value);
    }
    let mut file = BufWriter::new(File::create(path("ee85.bin")).unwrap());
    for v in &out {
        file.write_all(&v.to_le_bytes()).unwrap();
    }
    file.flush().unwrap();
    println!(
        "Exterior search: {} sides, {passes} passes, {} entries",
        pairs.len(),
        out.len()
    );
}
