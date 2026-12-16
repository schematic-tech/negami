//! Independent arithmetic for equal radial sides on marked low-low contacts.
//! Input is the final release data directory, including radial.iq and q139.bin.
use std::collections::{BTreeMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader};
const LAMBDA: i128 = 179625600000;
const K: i128 = 2060000;
const Q: i128 = 547;
fn number(r: &[u8], i: usize) -> i128 {
    i128::from_le_bytes(r[16 * i..16 * i + 16].try_into().unwrap())
}
fn group<const N: usize>(r: &[u8]) -> [usize; N] {
    std::array::from_fn(|i| u32::from_le_bytes(r[4 * i..4 * i + 4].try_into().unwrap()) as usize)
}
fn lines(name: &str) -> impl Iterator<Item = String> {
    BufReader::new(File::open(name).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn indices(name: &str) -> HashSet<usize> {
    lines(name).map(|s| s.parse().unwrap()).collect()
}
fn inverse() -> [usize; 96] {
    let mut labels = vec![];
    for i in 0..6 {
        for j in 0..6 {
            for k in 0..6 {
                if i / 2 != j / 2 && i / 2 != k / 2 && j / 2 != k / 2 {
                    labels.push([i, i ^ 1, j, j ^ 1, k, k ^ 1]);
                }
            }
        }
    }
    assert_eq!(labels.len(), 48);
    std::array::from_fn(|i| {
        labels
            .iter()
            .position(|s| (0..6).all(|j| s[labels[i % 48][j]] == j))
            .unwrap()
            + 48 * (i / 48)
    })
}
fn main() {
    std::env::set_current_dir(std::env::args().nth(1).unwrap()).unwrap();
    let mut who = vec![];
    let mut before = vec![];
    let mut after = vec![];
    let mut marked = vec![];
    for (owner, line) in lines("below").enumerate() {
        let row = line
            .split_ascii_whitespace()
            .skip(5)
            .map(|s| s.parse::<u16>().unwrap())
            .collect::<Vec<_>>();
        let n = row.len() / 2;
        let base = who.len();
        for j in 0..n {
            who.push(owner);
            before.push(base + (j + n - 1) % n);
            after.push(base + (j + 1) % n);
            marked.push(row[2 * j + 1] == 1296);
        }
    }
    assert_eq!(who.len(), 654907);
    let t = indices("statall");
    let selected = indices("selected.txt");
    let extra = indices("active.direct");
    let mut duty = lines("duty.txt");
    let scale = duty.next().unwrap().parse::<i128>().unwrap();
    assert_eq!(LAMBDA % scale, 0);
    let b = duty
        .filter(|l| l.starts_with("b "))
        .map(|l| {
            let mut fields = l.split_ascii_whitespace().skip(1);
            let k = fields.next().unwrap().parse::<usize>().unwrap();
            let amount = fields.next().unwrap().parse::<i128>().unwrap();
            (k, amount * (LAMBDA / scale))
        })
        .collect::<BTreeMap<_, _>>();
    let entry = |i| b.get(&i).copied().unwrap_or(0);
    let x: Vec<i128> = lines("slots.txt")
        .map(|l| l.split_ascii_whitespace().next().unwrap().parse().unwrap())
        .collect();
    let mut fee = std::collections::HashMap::new();
    for l in lines("pairs.txt") {
        let r = l
            .split_ascii_whitespace()
            .map(|s| s.parse::<i128>().unwrap())
            .collect::<Vec<_>>();
        if r[0] == r[1] {
            assert!(fee.insert((r[0] as usize, r[2] as usize), r[3]).is_none());
        }
    }
    let bytes = |name: &str| std::fs::read(name).unwrap();
    let edges = bytes("wide.edges");
    let q2 = bytes("q2expanded.bin");
    let shifts = bytes("q139.bin");
    let mask = bytes("q139.hh");
    let y = bytes("prices.Y");
    let p = bytes("prices.P");
    let inv = inverse();
    assert_eq!(group::<3>(&edges), [104290, 654907, 28997079]);
    assert_eq!(q2.len(), 6908629 * 20);
    assert_eq!(shifts.len(), 6908629 * 16);
    assert_eq!(mask.len(), 6908629 * 8);
    let mut obs = BTreeMap::new();
    for name in ["radial.iq", "radial.pwb", "radial.hh"] {
        let tmp = bytes(name);
        assert_eq!(tmp.len() % 32, 0);
        for r in tmp.chunks_exact(32) {
            let [tag, k, bit, kind] = group::<4>(r);
            if tag != 80 || kind != 0 {
                continue;
            }
            let [u, v, h] = group::<3>(&edges[12 * (k + 1)..]);
            if h & (2 >> bit) != 0 && u == v && h / 8 >= 48 {
                assert!(obs.insert(2 * k + bit, number(r, 1)).is_none());
            }
        }
    }
    // All equal exposed radial sides come from equal contact slots
    // on a reflected reading. Rebuild both sides from the contact itself.
    let mut maxima = vec![0; 2 * who.len()];
    let mut coincident = vec![];
    let mut all = 0usize;
    let internal = lines("pairs.txt")
        .map(|l| {
            let mut it = l.split_ascii_whitespace();
            let key =
                std::array::from_fn::<_, 3, _>(|_| it.next().unwrap().parse::<usize>().unwrap());
            (key, it.next().unwrap().parse::<i128>().unwrap())
        })
        .collect::<std::collections::HashMap<_, _>>();
    for (row, z) in q2.chunks_exact(20).enumerate() {
        let [raw, base, _, _, _] = group::<5>(z);
        let k = raw / 2;
        let sign = raw % 2 == 0;
        let [u, v, h] = group::<3>(&edges[12 * (k + 1)..]);
        let g = h / 8;
        let end = |s: usize, follow: bool| {
            let at = if follow { s } else { before[s] };
            assert!(marked[at]);
            if follow {
                (at, 2 * after[at])
            } else {
                (at, 2 * at + 1)
            }
        };
        let (i, l) = end(u, sign);
        let (j, r) = end(v, sign == (g >= 48));
        let amount = internal.get(&[u, v, g]).copied().unwrap_or(0);
        let total = x[i] + x[j] + if sign { amount } else { -amount };
        let payment = (Q + (total.max(0) + 1) / 2).min(9100000);
        for (turn, radius) in [(i, l), (j, r)] {
            let j = Q + (x[turn].max(0) + 1) / 2;
            maxima[radius] = maxima[radius].max(payment.max(j - K));
        }
        assert_eq!(l == r, u == v && g >= 48);
        if l == r {
            all += 1;
            assert_eq!(fee.get(&(u, g)).copied().unwrap_or(0), amount);
            coincident.push((row, raw, base, u, g, i, l, total, payment));
        }
    }
    let mut counts = [0; 8];
    let mut peak = 0;
    let mut worst = (i128::MAX, 0);
    let mut worst_changed = worst;
    for (row, raw, base, u, g, i, l, total, payment) in coincident {
        let [a, b] = group::<2>(&mask[8 * row..]).map(|n| n as i128);
        let shared = maxima[l].min(a.min(b));
        assert!(shared >= payment);
        let delta = maxima[l].min(a) + maxima[l].min(b) - 2 * shared;
        let guaranteed = 2 * shared - Q - total.max(0);
        assert!(guaranteed >= 0);
        let [code, h, _, _] = group::<4>(&shifts[16 * row..]);
        assert_eq!(raw, code);
        assert_eq!(guaranteed, h as i128);
        if inv[g] == g {
            counts[0] += 1;
            assert_eq!(b, i128::from(i32::MAX));
            counts[1] += usize::from(base != 0);
            counts[2] += usize::from(a != b);
        }
        if delta > 0 {
            counts[3] += 1;
            assert_eq!(inv[g], g);
            assert!(base > 0);
            peak = peak.max(delta);
        }
        if base == 0 {
            continue;
        }
        let k = raw / 2;
        let ang = if selected.contains(&who[u]) {
            if delta > 0 {
                counts[4] += 1;
            }
            obs[&raw]
        } else {
            if delta > 0 {
                counts[5] += 1;
            }
            -2 * LAMBDA * (base as i128 + guaranteed)
        };
        if ang == -(1i128 << 120) {
            counts[6] += 1;
            continue;
        }
        let side = l / 2;
        let mut direct = K * LAMBDA;
        if t.contains(&who[u]) {
            direct += entry(side);
        }
        if extra.contains(&side) {
            direct += entry(710000000 + side);
        }
        let low = 2 * number(&y, i)
            + if raw % 2 == 0 {
                number(&p, k)
            } else {
                -number(&p, k)
            };
        let slack = 2 * direct + 2 * LAMBDA * (2 * K + Q + (-total).max(0)) - 2 * low - ang;
        assert!(slack >= 0, "row {raw} slack {slack}");
        worst = worst.min((slack, raw));
        counts[7] += 1;
        if delta > 0 {
            worst_changed = worst_changed.min((slack, raw));
            println!(
                "raw {raw} low {u} chart {g} joint {guaranteed} difference {delta} surplus {slack}"
            );
        }
    }
    println!(
        "equal exposed sides {all}, self-inverse {}, HH positive {}, unequal stored {}",
        counts[0], counts[1], counts[2]
    );
    println!(
        "adjusted {}, selected {}, other {}, maximum difference {peak}",
        counts[3], counts[4], counts[5]
    );
    println!(
        "eligible angles {}, excluded {}, minimum {:?}, adjusted minimum {:?}",
        counts[7], counts[6], worst, worst_changed
    );
    assert_eq!(counts[..6], [937, 95, 48, 38, 23, 15]);
    assert_eq!(peak, 6665715);
    println!("PASS");
}
