//! Rebuild the low-low and low-high edge table by direct 96-chart minimization.
//! Emit its three base prices and the raw LL identification bit.
#![allow(dead_code)]
#[path = "../../lib/ledger/ledger.rs"]
mod ledger;
#[path = "../../lib/turns/support.rs"]
mod support;
use std::collections::{HashMap, HashSet};
use std::io::{BufWriter, Write};
use support::{Dict, N};
include!("../../lib/rings/ring.rs");
const NL: usize = 654907;
struct Owner {
    data: Vec<u16>,
    tag: i32,
    shift: i64,
}
fn shape(s: &Sym, e: Port) -> Port {
    (0..96).map(|g| s.port(e, g)).min().unwrap()
}
fn main() {
    let arg = std::env::args().collect::<Vec<_>>();
    let dir = &arg[1];
    let s = Sym::new();
    let mut rows = vec![];
    let mut records = vec![];
    for name in ["low", "high"] {
        if name == "high" {
            assert_eq!(records.len(), NL);
            assert_eq!(rows.len(), 104290);
        }
        for l in std::fs::read_to_string(format!("{dir}/{name}.txt"))
            .unwrap()
            .lines()
        {
            let mut v = l.split_ascii_whitespace();
            let shift = v.next().unwrap().parse().unwrap();
            let tag = v.next().unwrap().parse().unwrap();
            let data = v
                .skip(3)
                .map(|x| x.parse::<u16>().unwrap())
                .collect::<Vec<_>>();
            assert!(data.len().is_multiple_of(2));
            let word: Word = data.chunks_exact(2).map(|k| [k[0], k[1]]).collect();
            records.extend((0..word.len()).map(|k| s.edge(&word, k)));
            rows.push(Owner { data, tag, shift });
        }
    }
    assert_eq!(rows.len(), 646320);
    assert_eq!(records.len(), NL + 3463089);
    let keys = records[..NL]
        .iter()
        .map(|&e| shape(&s, exch(e)))
        .collect::<HashSet<_>>();
    let mut jobs = HashMap::<Port, Vec<(u32, usize)>>::new();
    for (j, &e) in records.iter().enumerate() {
        let best = shape(&s, e);
        if !keys.contains(&best) {
            continue;
        }
        let a = jobs.entry(best).or_default();
        for g in 0..96 {
            if s.port(e, g) == best {
                a.push((j as u32, g));
            }
        }
    }
    let mut lists = Vec::with_capacity(230922405);
    lists.push([0; 3]);
    let mut ll = 0usize;
    for (i, &e) in records[..NL].iter().enumerate() {
        let goal = exch(e);
        let best = shape(&s, goal);
        let Some(choices) = jobs.get(&best) else {
            continue;
        };
        let a = (0..96).find(|&a| s.port(goal, a) == best).unwrap();
        for &(u, h) in choices {
            let j = u as usize;
            let g = s.mul[s.inv[a]][h];
            let b = s.inv[g];
            if i > j || i == j && g > b {
                continue;
            }
            assert_eq!(goal, s.port(records[j], g));
            let mask = (e[0] == Z) as u32
                + 2 * (e[2] == Z) as u32
                + 4 * (i == j && g == b && g < 48) as u32;
            lists.push([i as u32, u, 8 * g as u32 + mask]);
            ll += usize::from(j < NL);
        }
    }
    println!("raw LL {ll} LH {}", lists.len() - 1 - ll);
    assert_eq!((ll, lists.len()), (28997078, 230922405));
    drop(records);
    drop(jobs);
    let old = ledger::evaluate(dir, &rows, &lists, 16);
    assert_eq!(old.len(), lists.len());
    let mut n = [0usize; 2];
    let mut at = 0u32;
    let mut out = BufWriter::with_capacity(1 << 21, std::fs::File::create(&arg[2]).unwrap());
    for (&[i, j, m], v) in lists.iter().zip(old).skip(1) {
        let high = j as usize >= NL;
        if !high {
            at += 1;
        }
        if v[0] == i64::MAX {
            continue;
        }
        n[high as usize] += 1;
        for t in [i, j, m, if high { 0 } else { at }] {
            out.write_all(&t.to_le_bytes()).unwrap();
        }
        for t in v {
            out.write_all(&t.to_le_bytes()).unwrap();
        }
    }
    out.flush().unwrap();
    println!("eligible LL {} LH {}", n[0], n[1]);
    assert_eq!(n[0] + n[1], 155341586);
}
