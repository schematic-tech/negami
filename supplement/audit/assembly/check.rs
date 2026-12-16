// Independent integer checks of the common owner and radial interfaces.
// All input paths are relative to the one directory on the command line.
use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{BufRead, BufReader};
const N: usize = 654907;
const U: i128 = 2395008;
const UNIT: i128 = 179625600000;
const DEN: i128 = 28800000;
fn lines(s: &str) -> impl Iterator<Item = String> {
    BufReader::new(File::open(s).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn raw(line: &str) -> Vec<i128> {
    line.split_ascii_whitespace()
        .map(|s| s.parse().unwrap())
        .collect()
}
fn idx(s: &str) -> BTreeSet<usize> {
    let mut set = BTreeSet::new();
    for line in lines(s) {
        assert!(set.insert(line.parse().unwrap()));
    }
    set
}
fn main() {
    std::env::set_current_dir(std::env::args().nth(1).unwrap()).unwrap();
    assert_eq!(UNIT, U * 75000);
    assert_eq!(UNIT, DEN * 6237);
    let c0 = 999791000_i128;
    let d = 199584000000000_i128;
    let q = 87041200000_i128;
    let residue = |k: i128| {
        let c = if k == 5 {
            389897680506708
        } else {
            9 * d * k / 16
        };
        3 * UNIT * c0 * (k - 4)
            - 12 * 75000 * c
            - k * ((123000000 + 19057632 + 67000000) * UNIT - 3 * q * 75000)
    };
    let w = [
        24 * c0 * UNIT,
        residue(5),
        residue(6),
        residue(7) - residue(6),
    ];
    assert!(w.iter().all(|&x| x > 0));
    println!("constant, 5, 6 and increment {w:?}");

    let mut y = vec![None; N];
    let mut prices = lines("low.txt");
    assert_eq!(prices.next().unwrap(), UNIT.to_string());
    for r in prices {
        let mut s = r.split_ascii_whitespace();
        let ty = s.next().unwrap();
        if ty == "p" {
            continue;
        }
        assert_eq!(ty, "y");
        let i = s.next().unwrap().parse::<usize>().unwrap();
        let v = s.next().unwrap().parse::<i128>().unwrap();
        assert!(s.next().is_none() && y[i].replace(v).is_none());
    }
    let sel = idx("selected.txt");
    let hot = idx("statall");
    assert_eq!(sel.len(), 14004);
    assert_eq!(hot.len(), 877);
    assert!(hot.is_subset(&sel));
    let direct = idx("active.direct");
    assert_eq!(direct.len(), 99);
    let mut owners = Vec::new();
    let mut mark = Vec::new();
    let mut next = Vec::new();
    let mut prev = Vec::new();
    let mut slots = lines("slots.txt");
    let mut nz = 0;
    let mut high = 0;
    let mut count = 0;
    for (row, r) in lines("below").enumerate() {
        let z = raw(&r);
        let d = (z.len() - 5) / 2;
        assert!((4..=24).contains(&d) && z.len() == 2 * d + 5 && z[0] < 9650000 * U * d as i128);
        let start = owners.len();
        let mut c = 12 - 2 * d as i128;
        let mut bill = 75000 * z[0];
        for s in 0..d {
            let i = start + s;
            let m = z[6 + 2 * s] == 1296;
            owners.push(row);
            mark.push(m);
            next.push(start + (s + 1) % d);
            prev.push(start + (s + d - 1) % d);
            let default = raw(&slots.next().unwrap())[0];
            if m {
                assert!(default <= 7499259);
                c -= 1;
            }
            bill += UNIT * default + y[i].unwrap();
        }
        bill += 209000 * UNIT * c;
        assert!(bill >= 0);
        if bill == 0 {
            nz += 1;
        }
        high = high.max(bill);
        count += 1;
    }
    assert_eq!((count, owners.len()), (104290, N));
    assert!(slots.next().is_none());
    assert!(sel.last().copied().unwrap() < count);
    println!("owners {count} slots {N} residual zero {nz} maximum {high}");
    let mut max_fee = 0;
    for s in lines("pairs.txt") {
        let w = raw(&s);
        let i = w[0] as usize;
        if mark[i] || mark[prev[i]] {
            max_fee = max_fee.max(w[3].abs());
        }
    }
    assert!(max_fee <= 11558373);
    println!("largest absolute default price touching a mark {max_fee}");

    let mut req = BTreeSet::new();
    let mut r = lines("active.req");
    while let Some(s) = r.next() {
        let w = raw(&s);
        let k = w[0] as usize;
        match k {
            400000000..500000000 => {}
            500000000..600000000 => {
                assert_eq!(raw(&r.next().unwrap())[0] as usize, k + 100000000);
            }
            600000000..700000000 => {
                assert!(req.insert(k - 600000000));
            }
            _ => panic!(),
        }
    }
    assert_eq!(req.len(), 315);
    let mut duty = lines("duty.txt");
    assert_eq!(duty.next().unwrap(), DEN.to_string());
    let mut b = BTreeMap::new();
    for line in duty {
        let mut q = line.split_ascii_whitespace();
        let c = q.next().unwrap();
        let j = q.next().unwrap().parse::<usize>().unwrap();
        let v = q.next().unwrap().parse::<i128>().unwrap();
        assert!(q.next().is_none());
        if (210000000..220000000).contains(&j) {
            let i = (j - 210000000) / 2;
            assert!(hot.contains(&owners[i]));
            assert!(!mark[if j % 2 == 0 { prev[i] } else { i }]);
        }
        if c == "b" {
            assert!(b.insert(j, v).is_none());
        } else {
            assert_eq!(c, "e");
        }
    }
    let fee = |i: usize| *b.get(&i).unwrap_or(&0);
    let mut split = [0; 2];
    let mut nd = 0;
    for (&k, &x) in &b {
        if x != 0 {
            match k {
                740000000.. => {
                    let i = k - 740000000;
                    assert!(hot.contains(&owners[i]) && mark[i] != mark[prev[i]]);
                    split[usize::from(mark[prev[i]])] += 1;
                }
                730000000..740000000 => {}
                720000000..730000000 => panic!("unexpected nonzero 720 charge"),
                710000000..720000000 => {
                    let i = k - 710000000;
                    assert!(direct.contains(&i) && hot.contains(&owners[i]));
                    nd += 1;
                }
                600000000..700000000 => assert!(req.contains(&(k - 600000000))),
                _ => {}
            }
        }
    }
    let oh = std::fs::read("oePW7.bin").unwrap();
    let ex = std::fs::read("e37single.bin").unwrap();
    assert_eq!(oh.len(), 4 * (58000000 + 2 * N));
    assert_eq!(ex.len(), 4 * 2 * N);
    assert!(req.last().copied().unwrap() < 2 * N);
    let int = |v: &[u8], i: usize| {
        i128::from(i32::from_le_bytes(v[4 * i..4 * i + 4].try_into().unwrap()))
    };
    let mut non = 0;
    let mut assigned = 0;
    for i in 0..N {
        let r = owners[i];
        let t = hot.contains(&r);
        let in_sel = sel.contains(&r);
        let direct_bill = if t {
            fee(i) + fee(710000000 + i) - fee(740000000 + i)
        } else {
            0
        };
        let ordinary = if t { fee(i) } else { 0 };
        let extra = if direct.contains(&i) {
            fee(710000000 + i)
        } else {
            0
        };
        let side = |z: bool| ordinary + extra - if z { 0 } else { 2 * fee(740000000 + i) };
        assert_eq!(2 * direct_bill, side(mark[i]) + side(mark[prev[i]]));
        for s in 2 * i..2 * i + 2 {
            let specified = req.contains(&s);
            let fixed = int(&oh, 58000000 + s) * DEN;
            let donor = if specified {
                fee(600000000 + s)
            } else if t {
                fee(210000000 + s)
            } else {
                0
            } + if !t && (in_sel || specified) {
                fixed
            } else {
                0
            };
            let open = if !in_sel {
                0
            } else {
                let k = if b.contains_key(&(600000000 + s)) {
                    600000000 + s
                } else {
                    210000000 + s
                };
                fee(k) + if !t { fixed } else { 0 }
            };
            assert!(open <= donor, "slot {i} side {s}");
            if !in_sel && specified {
                non += 1;
            }
            let a = int(&ex, s);
            if t {
                assert_eq!(a, 0)
            }
            if a != 0 {
                assigned += 1
            }
        }
    }
    println!("710 {nd} 740 [before unmarked, after unmarked] {split:?} 600 {} outside selected {non} e37 nonzeros {assigned}",req.len());
    let mut enabled = vec![false; N];
    let mut e = vec![None; N];
    for line in lines("passive.txt") {
        let s = line.replace(['[', ']', ','], " ");
        let w = raw(&s);
        let i = w[1] as usize;
        if w[2] == 0 && w[3..] == [1296; 6] {
            assert_eq!(w[0] as usize, 2 * i);
            assert!(!enabled[i]);
            enabled[i] = true;
        }
    }
    let mut levels = lines("values.txt");
    assert_eq!(levels.next().unwrap(), DEN.to_string());
    for line in levels {
        let mut p = line.split_ascii_whitespace();
        if p.next() != Some("v") {
            continue;
        }
        let k = p.next().unwrap().parse::<usize>().unwrap();
        if k < 2 * N && k % 2 == 1 {
            let x = p.next().unwrap().parse::<i128>().unwrap();
            assert!(e[k / 2].replace(x).is_none());
        }
    }
    let mut present = vec![0u8; N];
    for file in ["radial.hh", "radial.iq"] {
        let v = std::fs::read(file).unwrap();
        assert_eq!(v.len() % 32, 0);
        for item in v.chunks_exact(32) {
            let u =
                |i: usize| u32::from_le_bytes(item[4 * i..4 * i + 4].try_into().unwrap()) as usize;
            if u(0) == 73 {
                assert!(u(2) < 4);
                present[u(1)] |= 1 << u(2);
            }
        }
    }
    let mut f = BTreeMap::new();
    let mut marked_o = 0;
    for i in 0..N {
        let j = next[i];
        if mark[i] && !sel.contains(&owners[i]) {
            marked_o += 1;
            assert!(!enabled[i] && !enabled[j]);
            assert_eq!(e[i].unwrap_or(0), 0);
            assert_eq!(e[j].unwrap_or(0), 0);
        }
        if present[i] == 15 {
            continue;
        }
        assert!(!sel.contains(&owners[i]));
        assert!(!enabled[i] && !enabled[j]);
        for mask in 0..4 {
            if present[i] & (1 << mask) == 0 {
                if mask & 1 != 0 {
                    assert_eq!(e[i].unwrap_or(0), 0);
                }
                if mask & 2 != 0 {
                    assert_eq!(e[j].unwrap_or(0), 0);
                }
            }
        }
        *f.entry((mark[i], present[i])).or_insert(0) += 1;
    }
    println!("all-zero unselected marked turns {marked_o}");
    println!("fallback (marked, present-mask bits) {f:?}");
    println!("PASS");
}
