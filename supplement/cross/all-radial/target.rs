//! Derive the smallest reported margin without reading a radial bound.
use super::*;
use observations::Catalog;
use std::io::{Seek, SeekFrom};

pub const CONTACT: usize = 2_530_519;
pub const SIDE: usize = 2 * CONTACT + 1;

fn at<const K: usize>(name: &str, index: usize) -> [u8; K] {
    let mut file = File::open(name).unwrap();
    file.seek(SeekFrom::Start((index * K) as u64)).unwrap();
    let mut data = [0u8; K];
    file.read_exact(&mut data).unwrap();
    data
}

pub fn check(c: &Charts, l: &Low, edge: &Edges, p: &Prices, names: &Catalog) -> i128 {
    let [s, t, flag] = edge.at(CONTACT);
    let g = flag / 8;
    assert_eq!([s, t, g], [10117, 24943, 95]);
    assert_eq!(g, c.inv[g]);
    assert_eq!(flag & 1, 0);
    assert_eq!(c.act(g, l.record[t]), exchange(l.record[s]));
    let [a, b] = [l.prev[s], l.prev[t]];
    assert!(!l.marked(a) && !l.marked(b));
    assert!(!l.selected[a] && l.selected[b] && !l.hot[a] && !l.hot[b]);
    assert!(!names.enabled[a] && !names.named[b]);
    println!(
        "Raw contact {CONTACT} before, chart {g} exposed positive slots {a} {b} owners {} {}",
        l.owner[a], l.owner[b]
    );

    // Both signs are positive. The O end contributes zero. At S the
    // adjacent spoke at the common H must face the O end in this frame.
    let observation = c.act(c.inv[g], exchange(l.record[a]));
    println!(
        "Low records {:?} {:?} S observation {observation:?}",
        l.record[a], l.record[b]
    );
    let mut after = vec![];
    for file in ["parts.txt", "synthetic.txt", "updates.txt"] {
        for text in lines(file) {
            if text.starts_with("Q ") {
                continue;
            }
            let line = text.strip_prefix("I ").unwrap_or(&text);
            let (id, (i, side, r)) = exposure(line, file != "synthetic.txt");
            if i != b || side != 1 {
                continue;
            }
            let rec = if file == "updates.txt" {
                exchange(r)
            } else {
                r
            };
            if rec == WILD || rec == observation {
                let (kind, v) = if file == "parts.txt" {
                    ('V', p.v[id])
                } else {
                    ('J', p.j[id])
                };
                after.push((kind, rec, v));
            }
        }
    }
    // Compare the actual observations and prices, independently of label IDs.
    after.sort_unstable();
    println!("After prices by record {after:?}");
    let level = i128::from(after.iter().map(|v| v.2).min().unwrap());

    // Check the absence of every optional term for this O,S,H case.
    for row in lines("active.links") {
        let w = row.split_ascii_whitespace().collect::<Vec<_>>();
        assert!(w[1] != "P" || w[2].parse::<usize>().unwrap() != SIDE);
    }
    for row in lines("active.req") {
        assert_ne!(
            row.split_ascii_whitespace()
                .next()
                .unwrap()
                .parse::<usize>()
                .unwrap(),
            400_000_000 + SIDE
        );
    }
    for row in lines("duty.txt").skip(1) {
        let mut f = row.split_ascii_whitespace();
        if f.next() != Some("b") {
            continue;
        }
        let i = f.next().unwrap().parse::<usize>().unwrap();
        if [
            a,
            b,
            710_000_000 + a,
            710_000_000 + b,
            740_000_000 + a,
            740_000_000 + b,
            300_000_000 + SIDE,
            400_000_000 + SIDE,
        ]
        .contains(&i)
        {
            assert_eq!(f.next().unwrap().parse::<i128>().unwrap(), 0);
        }
    }
    // 2*b (positive) is the wing side number. A mixed triangle
    // with a high third position would use singleton label I, mask 0.
    for row in lines("tt.txt") {
        let f = row.split_ascii_whitespace().collect::<Vec<_>>();
        if f[0] == "Z" && f[3] == "I" {
            let key = [f[2], f[4], f[5], f[6]].map(|s| s.parse::<usize>().unwrap());
            assert_ne!(key, [2 * b, l.owner[b], b, 0]);
        }
    }

    let mut rows = lines("closed.txt");
    assert_eq!(rows.next().unwrap().parse::<i128>().unwrap(), LAMBDA);
    let mut correction = HashMap::new();
    for line in rows {
        let mut f = line.split_ascii_whitespace();
        let kind = f.next().unwrap();
        let i = f.next().unwrap().parse::<usize>().unwrap();
        if [("y", a), ("y", b), ("p", CONTACT)].contains(&(kind, i)) {
            let value = f.next().unwrap().parse::<i128>().unwrap();
            assert!(correction.insert(i, value).is_none());
        }
    }
    let z = correction[&a] + correction[&b] - correction[&CONTACT];
    let slots = lines("slots.txt")
        .map(|s| {
            s.split_ascii_whitespace()
                .next()
                .unwrap()
                .parse::<i128>()
                .unwrap()
        })
        .collect::<Vec<_>>();
    assert_eq!(slots.len(), N);
    let mut fee = None;
    for row in lines("pairs.txt") {
        let mut f = row.split_ascii_whitespace();
        let key = std::array::from_fn(|_| f.next().unwrap().parse::<usize>().unwrap());
        if key == [s, t, g] {
            assert!(
                fee.replace(f.next().unwrap().parse::<i128>().unwrap())
                    .is_none()
            );
            assert_eq!(f.next(), Some("0")); // no tagged override
        }
    }
    let x = slots[a] + slots[b] - fee.unwrap();
    let omega = i128::from(i32::from_le_bytes(at("oePW7.bin", SIDE)));
    let slack = i64::from_le_bytes(at("minhighfull.bin", SIDE));
    assert!((0..INF).contains(&slack));
    let floor = 103 * LAMBDA;
    let other = i128::from(slack) * (LAMBDA / U) - (30_000_000 + x) * LAMBDA;
    assert!(other < floor);
    let direct = 2_060_000 * LAMBDA;
    let bound = level * (SCALE / D1);
    let margin = 2 * (direct + omega * LAMBDA + floor.max(other) - z) - bound;
    println!("X {x} Z {z}/{LAMBDA} slack minimum {slack}/{U} omega {omega}");
    println!("Allowance branches {floor} {other} in Lambda units");
    println!("Direct signed bound {bound} margin {margin} in twice Lambda units");
    assert_eq!(margin, 5_520_828);
    bound
}
