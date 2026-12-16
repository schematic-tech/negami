//! Reconstruct the three projections of the observation list used in the proof.
//! Inputs are the signed level names, the selected contacts and the word windows.
//! Output rows have seven little-endian i32 fields. Their row numbers are local
//! to this run: extra.bin is always regenerated against the same enumeration.
#![allow(dead_code)]
include!("../lib/geometry.rs");
use std::collections::{BTreeMap, HashMap};
use std::io::{BufWriter, Write};

type Request = [i32; 7];

fn emit(out: &mut impl Write, row: Request) {
    for n in row {
        out.write_all(&n.to_le_bytes()).unwrap();
    }
}

// Each selected turn has a block of triangle pairs followed by two
// wildcards. The remaining entries of parts.txt are keyed by exposure.
fn singles(n: &Nat, parts: &mut impl Iterator<Item = (i32, usize, i32, E)>, out: &mut impl Write) {
    let mut count = 0;
    for &i in &n.selected {
        loop {
            let (p, u, s, a) = parts.next().unwrap();
            let (q, v, t, b) = parts.next().unwrap();
            assert_eq!(q, p + 1);
            if a == [BL; 6] {
                assert_eq!(b, a);
                assert!([(u, s), (v, t)].contains(&(i, 1)));
                assert!([(u, s), (v, t)].contains(&(n.next[i], -1)));
                break;
            }
            assert!(!n.q[i]);
            assert_eq!((u, v, s, t), (i, n.next[i], 1, -1));
            assert_eq!(x(a), b);
            emit(out, [73, n.who[i] as i32, i as i32, 0, 0, p + 1, -q - 1]);
            count += 1;
        }
    }
    assert_eq!(count, 466_742);
}

// A marked pair can request a gain exactly at matching chord records.
// Index the two sides separately and apply Q substitutions after the join.
fn pairs(
    n: &Nat,
    c: &Charts,
    parts: impl Iterator<Item = (i32, usize, i32, E)>,
    out: &mut impl Write,
) {
    let mut names = HashMap::<(usize, usize), BTreeMap<E, i32>>::new();
    for (id, i, s, r) in parts {
        let t = usize::from(s > 0);
        if n.q[if t == 1 { i } else { n.prev[i] }] {
            assert!(names.entry((i, t)).or_default().insert(r, id).is_none());
        }
    }
    let mut replace = HashMap::new();
    for line in lines(ROOT, "updates.txt") {
        if let Some(q) = line.strip_prefix("Q ") {
            let (id, original) = q.split_once(' ').unwrap();
            assert!(
                replace
                    .insert(
                        original.parse::<i32>().unwrap(),
                        20_000_000 + id.parse::<i32>().unwrap()
                    )
                    .is_none()
            );
        }
    }
    let signed = |v: i32, t: usize| {
        let name = replace.get(&v).copied().unwrap_or(v) + 1;
        if t == 1 { name } else { -name }
    };
    let edges = bytes("wide.edges");
    let mask = bytes("selected.mask");
    assert_eq!(edges.len(), 12 * (mask.len() + 1));
    let turn = |i: usize, t: usize| if t == 1 { n.prev[i] } else { i };
    let exposed = |i: usize, t: usize| (if t == 1 { n.prev[i] } else { n.next[i] }, t);
    let mut count = 0;
    for (k, &live) in mask.iter().enumerate() {
        if live == 0 {
            continue;
        }
        let [a, b, h] = row::<3>(&edges[12 * (k + 1)..]).map(|v| v as usize);
        let g = h / 8;
        for t in [1, 0] {
            let u = t ^ usize::from(g < 48);
            let (i, j) = (turn(a, t), turn(b, u));
            if !n.q[i] {
                continue;
            }
            assert!(n.q[j]);
            let (Some(left), Some(right)) = (names.get(&exposed(a, t)), names.get(&exposed(b, u)))
            else {
                continue;
            };
            for (&r, &v) in right {
                if let Some(&p) = left.get(&x(c.act(r, g as u8))) {
                    let (s, z) = (signed(p, t), signed(v, u));
                    let (s, z) = if p <= v { (s, z) } else { (z, s) };
                    emit(out, [80, k as i32, i as i32, j as i32, 0, s, z]);
                    count += 1;
                }
            }
        }
    }
    assert_eq!(count, 1_285_490);
}

// Expand all words in Fit4 and permit erasure at either outside position.
fn windows(c: &Charts) -> HashSet<[u16; 4]> {
    let mut fit = HashSet::with_capacity(25_162_344);
    for line in input("../base/language-tables/fit4.tsv") {
        let w: [u16; 4] = std::array::from_fn(|i| u16::try_from(line[i]).unwrap());
        let reverse = [w[3], w[2], w[1], w[0]].map(|t| c.d.rev[t as usize]);
        for chart in &c.d.maps {
            for key in [w, reverse] {
                let [a, b, d, e] = key.map(|t| chart[t as usize]);
                for u in [a, BL] {
                    for v in [e, BL] {
                        fit.insert([u, b, d, v]);
                    }
                }
            }
        }
    }
    assert_eq!(fit.len(), 25_162_344);
    fit
}

// Index every raw high match at a visible slot, before triangle filtering.
// The first occurrence fixes the number. Scan slots and charts in order,
// and take the after side before the before side, as in the original table.
fn reach(n: &Nat, c: &Charts, low: &[E]) {
    let visible: HashSet<_> = input("levels.txt").map(|r| r[1] as usize).collect();
    let mut lookup = HashMap::<E, Vec<(usize, u8)>>::new();
    for &i in &n.selected {
        if visible.contains(&i) {
            for g in 0..96 {
                let key = c.act(x(low[i]), c.inv[g]);
                lookup.entry(key).or_default().push((i, g as u8));
            }
        }
    }
    let mut seen = HashSet::new();
    let mut file = BufWriter::new(File::create(path("reach.bin")).unwrap());
    let mut add = |key: E| {
        if seen.insert(key) {
            for word in key {
                file.write_all(&word.to_le_bytes()).unwrap();
            }
        }
    };
    add([BL; 6]);
    for row in input("high.txt") {
        let high = records(c, &row);
        let d = high.len();
        for (k, e) in high.iter().enumerate() {
            let Some(list) = lookup.get(e) else { continue };
            for &(i, g) in list {
                for after in [true, false] {
                    if n.q[if after { i } else { n.prev[i] }] {
                        continue;
                    }
                    let j = if after == (g >= 48) {
                        (k + 1) % d
                    } else {
                        (k + d - 1) % d
                    };
                    add(x(c.act(high[j], g)));
                }
            }
        }
    }
    file.flush().unwrap();
    assert_eq!(seen.len(), 132_772);
}

// Join both ends of each selected three-low run at the exterior owner.
// A fixed reversal has one directed code and two incidences.
fn walls(n: &Nat, c: &Charts, low: &[E], out: &mut impl Write) {
    let fit = windows(c);
    let edges = bytes("wide.edges");
    let multiplicity = |code: usize| {
        let [i, j, h] = row::<3>(&edges[12 * (code / 2 + 1)..]);
        1 + usize::from(i == j && h / 8 == i32::from(c.inv[(h / 8) as usize]))
    };
    let exterior = |j: usize, after: bool| {
        let value = (n.who.len() + j + 1) as i32;
        if after { value } else { -value }
    };
    let (mut total, mut distinct, mut count) = (0, 0, 0);
    for line in input("mkeys.all") {
        let [i, p, q, j, g, k, h] = <[i64; 7]>::try_from(line).unwrap().map(|v| v as usize);
        total += 1;
        let left = x(c.act(low[j], g as u8));
        let right = x(c.act(low[k], h as u8));
        if !fit.contains(&[right[0], right[1], left[1], left[2]]) {
            continue;
        }
        distinct += 1;
        let mut names = [exterior(j, g < 48), exterior(k, h >= 48)];
        names.sort_by_key(|v| v.abs());
        if names[0] == -names[1] {
            names = [0, 0];
        }
        for _ in 0..multiplicity(p) * multiplicity(q) {
            emit(
                out,
                [87, i as i32, p as i32, q as i32, 1, names[0], names[1]],
            );
            count += 1;
        }
    }
    assert_eq!((total, distinct, count), (10_055_267, 3_785_596, 3_800_280));
}
fn main() {
    let n = Nat::make();
    let c = Charts::new();
    let mut parts = lines(ROOT, "parts.txt").map(|s| {
        let mut fields = s
            .split(|c: char| !c.is_ascii_digit() && c != '-')
            .filter(|s| !s.is_empty())
            .map(|s| s.parse::<i32>().unwrap());
        let id = fields.next().unwrap();
        let slot = usize::try_from(fields.next().unwrap()).unwrap();
        let sign = fields.next().unwrap();
        let r = std::array::from_fn(|_| u16::try_from(fields.next().unwrap()).unwrap());
        assert!(fields.next().is_none() && sign.abs() == 1);
        (id, slot, sign, r)
    });
    let mut out = BufWriter::new(File::create(path("obs.bin")).unwrap());
    singles(&n, &mut parts, &mut out);
    pairs(&n, &c, parts, &mut out);
    let low = input("below")
        .flat_map(|row| records(&c, &row))
        .collect::<Vec<_>>();
    walls(&n, &c, &low, &mut out);
    out.flush().unwrap();
    reach(&n, &c, &low);
}
