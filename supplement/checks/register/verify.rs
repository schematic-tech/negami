//! Direct pricing of the weighted register and verification of the three
//! lists, including the reserve at every exterior declaration.
mod model;
use model::{Book, Price, B, D, GMAX, Q, T, U, W};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::File;
use std::io::{BufWriter, Write};

type Active = HashMap<Vec<W>, (i128, i32, i32)>;
const BASE: i128 = 140175 * (D / 1_000_000);
const EXTRA: i128 = 34 * (D / 1000);
const CALL: i128 = 17_000_000;
const TARGET: [model::E; 2] = [
    [783, 473, 219, 582, 814, 897],
    [733, 473, 219, 582, 814, 897],
];
const SIZE: usize = 15_655_409;

// Return U*d*sigma after the three list decisions.
fn free(d: i128, fee: i128) -> i128 {
    assert!(fee >= 39_000_000 * U * d);
    let locked = if fee < 55_000_000 * U * d {
        fee
    } else {
        54_849_001 * U * d
    };
    fee - locked + 2_508_000 * U - (104_500 + 174_166) * U * d
}
fn generate(dir: &str, one: &str, b: &Book, price: &Price, mut active: Active) {
    let mut target = vec![HashSet::new(); B as usize];
    for p in &b.signed {
        for e in TARGET {
            for h in [e, b.mirror(e)] {
                let u = h.map(|w| p[w as usize]);
                target[u[1] as usize].insert(u);
            }
        }
    }
    let mut low = HashMap::new();
    for row in model::lines(dir, "below") {
        let id = row
            .split_ascii_whitespace()
            .nth(3)
            .unwrap()
            .parse::<i64>()
            .unwrap();
        assert!(low.insert(id, row).is_none());
    }
    let mut high = model::lines(dir, "high.txt");
    let output = |s: &str| BufWriter::new(File::create(format!("{one}/{s}")).unwrap());
    let mut ex = output("ex140.txt");
    let mut outside = output("outside-active.txt");
    let mut strict = output("strict");
    let mut strict85 = output("strict85");
    let mut out = BTreeMap::new();
    let mut prev = None;
    let mut classes = [[0usize; 2]; 4];
    let mut cnts = [0i64; 4];
    let mut slots = [[0usize; 4]; 4];
    let mut degrees = [0usize; 25];
    let mut multiplicity = [0usize; 25];
    let mut minimum = [i128::MAX; 4];
    let mut closest = i128::MAX;
    let mut added_min = i128::MAX;
    for row in model::lines(one, "register") {
        let (s0, v) = model::read(&row);
        if let Some((s, ref old)) = prev {
            assert!((s, old) < (s0, &v));
        }
        b.canonical(&v);
        let n = v.len() / 2;
        let d = n as i128;
        degrees[n] += 1;
        let m = (0..n)
            .filter(|&i| {
                let pool = &target[v[2 * i] as usize];
                !pool.is_empty() && pool.contains(&b.record(&v, i))
            })
            .count();
        assert!(s0 < BASE * d + EXTRA * m as i128);
        multiplicity[m] += 1;
        let scale = d * U;
        let (s, id, t) = active.remove(&v).unwrap_or((s0, -1, -1));
        assert_eq!(s, s0);
        let score = price.assess(b, &v, s0, t);
        let y = score.fee;
        let inside = s0 < 140 * (D / 1000) * d;
        let class = [9_650_000, 39_000_000, 55_000_000]
            .into_iter()
            .take_while(|&r| y >= r * scale)
            .count();
        if class < 3 || t >= 0 {
            let z = b.transformed(&v, true, n - 1, (n * 17 + 3) % 48);
            assert_eq!(score, price.assess(b, &z, s0, t));
        }
        classes[class][usize::from(t >= 0)] += 1;
        for (cell, k) in slots[class]
            .iter_mut()
            .zip([n, score.m, score.pairs, score.both])
        {
            *cell += k;
        }
        minimum[class] = minimum[class].min(y.div_euclid(scale));
        if inside {
            writeln!(strict, "{row}").unwrap();
            if s0 < 85 * (D / 1000) * d {
                writeln!(strict85, "{row}").unwrap();
            }
        } else {
            assert!(class == 3);
            added_min = added_min.min(y.div_euclid(scale));
        }
        match class {
            0 => {
                assert!(s0 < 95 * (D / 1000) * d);
                assert_eq!(
                    low.remove(&cnts[1]).unwrap(),
                    format!("{y} {t} {id} {} {row}", cnts[1])
                );
            }
            1 => {
                assert!(s0 < 125 * (D / 1000) * d);
                assert_eq!(
                    high.next().unwrap(),
                    format!("{y} {t} {id} {} {row}", cnts[2])
                );
            }
            2 => writeln!(ex, "{y} {t} {id} -1 {row}").unwrap(),
            3 => assert!(y >= 55_000_061 * scale),
            _ => unreachable!(),
        }
        if class >= 2 {
            if t >= 0 {
                assert!(out.insert(id, format!("0 {t} {id} 0 {row}")).is_none());
            }
            let f = free(d, y);
            assert!(f >= 0);
            closest = closest.min(f);
        }
        for (i, k) in [85, 95, 125, 140].into_iter().enumerate() {
            cnts[i] += i64::from(s0 < k * (D / 1000) * d);
        }
        prev = Some((s0, v));
    }
    assert!(low.is_empty() && high.next().is_none() && active.is_empty());
    assert_eq!(out.len(), 231);
    for row in out.into_values() {
        writeln!(outside, "{row}").unwrap();
    }
    for mut f in [ex, outside, strict, strict85] {
        f.flush().unwrap();
    }
    assert_eq!(degrees.iter().sum::<usize>(), SIZE);
    assert_eq!(cnts, [3193929, 4404885, 10441830, 15578986]);
    println!("strict 85, 95, 125, 140 counts {cnts:?}");
    println!("classes {classes:?} by degree {degrees:?}");
    println!("slot counts {slots:?} minimum rates {minimum:?}");
    println!("distinguished multiplicities {multiplicity:?}");
    println!("minimum rate beyond 140 {added_min}, least total reserve numerator {closest}");
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    assert_eq!(args.len(), 3);
    let dir = &args[1];
    let one = &args[2];
    let b = &Book::new();
    assert_eq!(12 * D, U * 1_000_000_000);
    let omitted = 12 * (BASE - 85 * (D / 1000) - GMAX) - (4 * T).max(3 * Q);
    assert!(omitted >= 55_024_001 * U);
    assert_eq!(12 * EXTRA, 2 * CALL * U);
    println!("base {BASE}, extra {EXTRA}, omitted rate {}", omitted / U);
    let mut active = HashMap::new();
    let mut tags = HashSet::new();
    for (i, l) in model::lines(dir, "active").enumerate() {
        let (t, s) = l.split_once(' ').unwrap();
        let t = t.parse::<i32>().unwrap();
        let (s0, v) = model::read(s);
        assert!(t >= 0 && s0 < 85 * (D / 1000) * (v.len() / 2) as i128);
        assert!(active.insert(v, (s0, i as i32, t)).is_none());
        tags.insert(t);
    }
    assert_eq!(active.len(), 176942);
    assert_eq!(tags.len(), 14487);
    let price = &Price::new(dir, b, &tags);
    generate(dir, one, b, price, active);
    println!("PASS");
}
