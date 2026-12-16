//! Regenerate high-owner grants by two cyclic maximizations. See README.md.
#![allow(dead_code)]
include!("../../lib/geometry.rs");
use std::collections::HashMap;
use std::io::{BufWriter, Read, Write};
type I = i64;
const U: i64 = 2395008;
include!("contacts.inc");
include!("transitions.inc");
include!("budget.inc");

fn search(
    a: &Atlas,
    p: &Plan,
    price: &Prices,
    second: bool,
    bonus: &[I],
    restore: &[bool],
) -> Vec<I> {
    price.validate(a, p);
    let table = (0..SZ)
        .map(|_| AtomicI32::new(CAP as i32))
        .collect::<Vec<_>>();
    let pos = AtomicUsize::new(0);
    let results = std::thread::scope(|s| {
        let run = || {
            let mut out = Vec::new();
            loop {
                let id = pos.fetch_add(1, Relaxed);
                if id >= a.tests.len() {
                    break;
                }
                let t = &a.tests[id];
                if !second && !t.first_pass {
                    continue;
                }
                let mut steps = p.check_ring(TARGET, a, t);
                if !second {
                    for h in &mut steps {
                        h.over.clear();
                        h.trade.clear();
                    }
                } else {
                    for h in &mut steps {
                        for (k, &z) in h.issue.iter().enumerate() {
                            if z != NONE {
                                h.s[k].2 += bonus[z];
                            }
                        }
                    }

                    for ii in 0..steps.len() {
                        let right = steps[(ii + 1) % steps.len()].owned.clone();
                        let h = &mut steps[ii];
                        for (l, r, v, id) in &mut h.over {
                            if *id < 500000000 && !(h.owned[*l] != 0 && right[*r] != 0) {
                                *v += bonus[(*id - 400000000) as usize];
                            }
                            if *id >= 600000000 && !a.slots_on[((*id - 600000000) / 2) as usize] {
                                *v += bonus[Z0 + (*id - 600000000) as usize];
                            }
                        }
                        if !h.over.is_empty() && !h.issue.is_empty() {
                            let chosen = h
                                .over
                                .iter()
                                .map(|&(l, r, _, _)| (l, r))
                                .collect::<std::collections::HashSet<_>>();
                            let mut ids = vec![];
                            let mut counter = 0;
                            let mut extra = vec![];
                            h.s.retain(|&(l, r, _)| {
                                let state = h.issue[counter];
                                counter += 1;
                                if chosen.contains(&(l, r)) {
                                    extra.push(((l, r), state));
                                    false
                                } else {
                                    ids.push(state);
                                    true
                                }
                            });
                            for &(l, r, _, _) in &h.over {
                                ids.push(extra.iter().find(|v| v.0 == (l, r)).unwrap().1);
                            }
                            h.issue = ids;
                        }
                    }
                }
                out.push(reserve(&steps, t, price, &table, restore));
            }
            out
        };
        let threads = (0..20).map(|_| s.spawn(run)).collect::<Vec<_>>();
        threads
            .into_iter()
            .flat_map(|j| j.join().unwrap())
            .collect::<Vec<_>>()
    });
    println!(
        "{} cyclic maxima, least reserve {:?}",
        results.len(),
        results.iter().min().unwrap()
    );
    table.into_iter().map(|x| I::from(x.into_inner())).collect()
}
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let d = &args[1];
    let a = Atlas::new(d, &path("statall"));
    let p = Plan::new(d, &a, &args[2]);
    let mut restore = vec![true; SZ];
    let initial = search(
        &a,
        &p,
        &Prices::read(&path("high-first.seed")),
        false,
        &[],
        &restore,
    );
    // Keep the specified addresses fixed during the second maximization.
    // This seed selects a subset of contacts to hold fixed in pass two.
    // Most are identified by the finer grid of their closed price. Explicit
    // anchors add the remaining cases, including zero-priced reversals.
    let mut live = vec![0u8; 28_997_079];
    let selected = bytes("selected.mask");
    for line in lines(ROOT, "closed.txt") {
        if let Some(price) = line.strip_prefix("p ") {
            let (address, amount) = price.split_once(' ').unwrap();
            let k = address.parse::<usize>().unwrap();
            if selected[k] == 1 && amount.parse::<i128>().unwrap() % (6237 * 40) != 0 {
                live[k] = 1;
            }
        }
    }
    for row in input("high-anchors.txt") {
        let k = usize::try_from(row[0]).unwrap();
        assert_eq!(selected[k], 1);
        assert_eq!(std::mem::replace(&mut live[k], 1), 0);
    }
    assert_eq!(live.iter().filter(|&&on| on == 1).count(), 427_644);
    // The raw contact code range ends short of the first singleton.
    // The unused positions between the two ranges retain the initial cap.
    restore[2 * live.len()..Z0].fill(false);
    let raw = bytes("wide.edges");
    let mut keep = vec![false; NS as usize];
    assert_eq!(live.len(), 28_997_079);
    for (k, &on) in live.iter().enumerate() {
        if on == 0 {
            continue;
        }
        assert_eq!(on, 1);
        restore[2 * k..2 * k + 2].fill(false);
        for slot in row::<2>(&raw[12 * (k + 1)..]) {
            keep[slot as usize] = true;
        }
    }
    let mut offset = 0;
    let mut owners = 0;
    for row in input("below") {
        let end = offset + (row.len() - 5) / 2;
        if keep[offset..end].contains(&true) {
            restore[Z0 + 2 * offset..Z0 + 2 * end].fill(false);
            owners += 1;
        }
        offset = end;
    }
    assert_eq!(owners, 13378);
    let bonus: Vec<_> = initial
        .iter()
        .zip(&restore)
        .map(|(&v, &open)| if open { 0 } else { v })
        .collect();
    let refined = search(
        &a,
        &p,
        &Prices::read(&path("high-second.seed")),
        true,
        &bonus,
        &restore,
    );
    let mut f = BufWriter::new(File::create(path("oePW7.bin")).unwrap());
    for i in 0..SZ {
        let x = if restore[i] {
            initial[i].min((refined[i] - 2).max(0))
        } else {
            initial[i]
        };
        f.write_all(&i32::try_from(x).unwrap().to_le_bytes())
            .unwrap();
    }
    f.flush().unwrap();
}
