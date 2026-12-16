//! Exact low signatures which might use the non-low side transfer at H–E.
#[allow(dead_code)]
#[path = "../../lib/turns/support.rs"]
mod support;
use std::{
    collections::HashMap,
    fs::File,
    io::{BufRead, BufReader, BufWriter, Write},
};
use support::{Dict, N};
const BL: u16 = N as u16;
type E = [u16; 6];
fn rings(dir: &str, file: &str) -> impl Iterator<Item = Vec<u16>> {
    BufReader::new(File::open(format!("{dir}/{file}")).unwrap())
        .lines()
        .map(|s| {
            let f = s
                .unwrap()
                .split_ascii_whitespace()
                .skip(5)
                .map(|x| x.parse::<u16>().unwrap())
                .collect::<Vec<_>>();
            assert!(f.len() % 2 == 0 && f.len() >= 6);
            f
        })
}
fn record(d: &Dict, data: &[u16], j: usize) -> E {
    let n = data.len() / 2;
    let l = (j + n - 1) % n;
    let r = (j + 1) % n;
    let before = data[2 * l + 1];
    let after = data[2 * j + 1];
    [
        if before == BL { BL } else { data[2 * l] },
        data[2 * j],
        if after == BL { BL } else { data[2 * r] },
        after,
        d.inv[data[2 * j] as usize],
        d.inv[before as usize],
    ]
}

fn main() {
    let dir = std::env::args().nth(1).unwrap();
    let mut d = Dict::new();
    d.inv.push(BL);
    d.rev.push(BL);
    for m in &mut d.maps {
        m.push(BL);
    }
    let mut set = HashMap::<E, u8>::new();
    let recv = [(84037usize, 4usize), (84717, 4), (302464, 3), (217109, 3)];
    let mut count = 0;
    for (h, w) in rings(&dir, "high.txt").enumerate() {
        let Some(&(_, t)) = recv.iter().find(|x| x.0 == h) else {
            continue;
        };
        let n = w.len() / 2;
        assert!(t < n);
        count += 1;
        for (j, after) in [((t + n - 1) % n, true), ((t + 1) % n, false)] {
            let [a, b, c, e, f, g] = record(&d, &w, j);
            let mark = if after { c == BL } else { a == BL };
            for reflection in [false, true] {
                let r = if reflection {
                    [g, f, e, c, b, a].map(|v| d.rev[v as usize])
                } else {
                    [e, f, g, a, b, c]
                };
                let bit = 2 * usize::from(mark) + usize::from(after == reflection);
                for m in &d.maps {
                    *set.entry(r.map(|v| m[v as usize])).or_default() |= 1 << bit;
                }
            }
        }
    }
    assert_eq!(count, 4);
    let mut out = BufWriter::new(File::create(format!("{dir}/e119exc.txt")).unwrap());
    let mut seen = [0usize; 4];
    let mut n = 0;
    let mut at = 0;
    for w in rings(&dir, "low.txt") {
        for j in 0..w.len() / 2 {
            if let Some(&mask) = set.get(&record(&d, &w, j)) {
                writeln!(out, "{at} {mask}").unwrap();
                n += 1;
                for (bit, val) in seen.iter_mut().enumerate() {
                    *val += usize::from((mask >> bit) & 1);
                }
            }
            at += 1;
        }
    }
    out.flush().unwrap();
    assert_eq!(at, 654907);
    println!("{n} slots. Bit counts {seen:?}");
}
