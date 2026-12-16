//! Search the high readings at selected low slots and rebuild their addresses.
#![allow(dead_code)]
include!("../lib/geometry.rs");
use std::collections::HashMap;
use std::io::{BufWriter, Write};

type Reading = (usize, usize, u8);
type Key = (usize, bool, E);
struct Matches {
    low: Vec<E>,
    high: Vec<Vec<E>>,
    pool: Vec<Vec<Reading>>,
}
fn matches(n: &Nat, c: &Charts) -> Matches {
    let low: Vec<_> = input("below").flat_map(|r| records(c, &r)).collect();
    let mut lookup = HashMap::<E, Vec<(usize, u8)>>::new();
    for &i in &n.selected {
        for g in 0..96 {
            lookup
                .entry(c.act(x(low[i]), c.inv[g]))
                .or_default()
                .push((i, g as u8));
        }
    }
    let mut pool = vec![Vec::new(); low.len()];
    let mut high = Vec::new();
    for (id, row) in input("high.txt").enumerate() {
        let h = records(c, &row);
        for (j, e) in h.iter().enumerate() {
            if let Some(targets) = lookup.get(e) {
                for &(i, g) in targets {
                    pool[i].push((id, j, g));
                }
            }
        }
        high.push(h);
    }
    Matches { low, high, pool }
}
fn step(k: usize, d: usize, g: u8, after: bool) -> usize {
    if after == (g < 48) {
        (k + d - 1) % d
    } else {
        (k + 1) % d
    }
}
fn neighbours(c: &Charts, m: &Matches, (id, k, g): Reading) -> [E; 2] {
    let row = &m.high[id];
    [false, true].map(|side| c.act(row[step(k, row.len(), g, side)], g))
}
fn edge(edges: &[u8], k: usize) -> [usize; 3] {
    row::<3>(&edges[12 * (k + 1)..]).map(|t| usize::try_from(t).unwrap())
}

// A prescribed P side or W path selects the two exposed low slots.
// Try every high turn meeting both contacts in a common frame. Labels
// normally identify the two observations. The detailed slots distinguish
// each placement, even if both observations agree.
fn levels(n: &Nat, c: &Charts, m: &Matches, edges: &[u8]) -> HashSet<(usize, Reading)> {
    let mut out = BufWriter::new(File::create(path("levels.txt")).unwrap());
    let detailed: HashSet<_> = input("level-slots.seed")
        .map(|r| usize::try_from(r[0]).unwrap())
        .collect();
    let mut known = HashSet::new();
    let mut seen = HashSet::new();
    for codes in input("level-requests.seed") {
        let (u, v, sign, g) = match codes.as_slice() {
            &[p] => {
                let [i, j, h] = edge(edges, p as usize / 2);
                let left = p % 2 == 1;
                let right = left == (h / 8 >= 48);
                (
                    if left { n.prev[i] } else { n.next[i] },
                    if right { n.prev[j] } else { n.next[j] },
                    left,
                    h / 8,
                )
            }
            &[p, q] => {
                let (i, g) = mate(c, edges, p);
                let (j, h) = mate(c, edges, q);
                (
                    if g < 48 { n.prev[i] } else { n.next[i] },
                    if h < 48 { n.next[j] } else { n.prev[j] },
                    g < 48,
                    c.comp[c.inv[g as usize] as usize][h as usize] as usize,
                )
            }
            _ => panic!(),
        };
        let start = seen.len();
        for &(id, k, h) in &m.pool[u] {
            let a = &m.high[id];
            let j = step(k, a.len(), h, sign);
            let r = c.comp[c.inv[g] as usize][h as usize];
            if c.act(a[j], r) != x(m.low[v]) {
                continue;
            }
            for (slot, position, chart) in [(u, k, h), (v, j, r)] {
                let key = (id, position, chart);
                let stamp = (
                    slot,
                    neighbours(c, m, key),
                    detailed.contains(&slot).then_some(key),
                );
                let label = seen.len();
                if seen.insert(stamp) {
                    assert!(known.insert((slot, key)));
                    writeln!(out, "{label} {slot} {id} {position} {chart}").unwrap();
                }
            }
        }
        assert!(seen.len() > start);
    }
    out.flush().unwrap();
    assert_eq!(known.len(), 1_144_978);
    println!("Levels: {} placements", seen.len());
    known
}
fn mate(c: &Charts, edges: &[u8], v: i64) -> (usize, u8) {
    let [i, j, bits] = edge(edges, v as usize / 2);
    if v % 2 == 0 {
        (j, (bits / 8) as u8)
    } else {
        (i, c.inv[bits / 8])
    }
}
// Build the V label dictionary in first-occurrence order. Singleton
// turns join their two records, pairs transport across the shared
// contact, and three-low runs use the available wall bounds. Finally
// add the new keys from the marked singleton comparisons.
fn parts(n: &Nat, c: &Charts, m: &Matches, edges: &[u8]) {
    let mut half: Vec<[Vec<E>; 2]> = vec![Default::default(); m.low.len()];
    for &u in &n.selected {
        let sets = &mut half[u];
        for &key in &m.pool[u] {
            let [a, b] = neighbours(c, m, key);
            sets[0].push(a);
            sets[1].push(b);
        }
        for side in sets {
            side.sort_unstable();
            side.dedup();
        }
    }
    let mut out = BufWriter::new(File::create(path("parts.txt")).unwrap());
    let mut seen = HashSet::<Key>::new();
    let mut label = 4 * m.low.len();
    let mut emit = |i, after, e| {
        if seen.insert((i, after, e)) {
            let sign = if after { 1 } else { -1 };
            writeln!(out, "{label} {i} {sign} {e:?}").unwrap();
            label += 1;
        }
    };
    let join =
        |u: usize, v: usize, s: bool, t: bool, g: usize, emit: &mut dyn FnMut(usize, bool, E)| {
            let right = &half[v][t as usize];
            for &a in &half[u][s as usize] {
                let b = c.act(x(a), c.inv[g]);
                if right.binary_search(&b).is_ok() {
                    emit(u, s, a);
                    emit(v, t, b);
                }
            }
        };
    for &i in &n.selected {
        if !n.q[i] {
            join(i, n.next[i], true, false, 0, &mut emit);
        }
        emit(i, true, [BL; 6]);
        emit(n.next[i], false, [BL; 6]);
    }
    let live = bytes("selected.mask");
    for (k, &mask) in live.iter().enumerate() {
        if mask == 0 {
            continue;
        }
        let [i, j, h] = edge(edges, k);
        let g = h / 8;
        for s in [true, false] {
            let t = s == (g >= 48);
            let u = if s { n.prev[i] } else { n.next[i] };
            let v = if t { n.prev[j] } else { n.next[j] };
            if n.q[if s { u } else { i }] {
                join(u, v, s, t, g, &mut emit);
            } else {
                emit(u, s, x(c.act(m.low[v], g as u8)));
                emit(v, t, x(c.act(m.low[u], c.inv[g])));
            }
        }
    }
    for fields in input("wall.rules") {
        let [_, p, q, bound] = fields.try_into().unwrap();
        if bound < 0 {
            continue;
        }
        let (i, g) = mate(c, edges, p);
        let (j, h) = mate(c, edges, q);
        let u = if g < 48 { n.prev[i] } else { n.next[i] };
        let v = if h < 48 { n.next[j] } else { n.prev[j] };
        let t = c.comp[c.inv[g as usize] as usize][h as usize];
        emit(u, g < 48, x(c.act(m.low[v], t)));
        emit(v, h >= 48, x(c.act(m.low[u], c.inv[t as usize])));
    }
    assert_eq!(seen.len(), 1_438_520);
    // The marked singleton catalogue may be traversed in any order.
    // Number only new addresses, lexicographically by slot, side and record.
    let mut marked = std::collections::BTreeSet::new();
    let mut chosen = vec![false; m.low.len()];
    for &i in &n.selected {
        chosen[i] = n.q[i];
    }
    let file = File::open(path("q1exact.bin")).unwrap();
    let count = file.metadata().unwrap().len();
    assert_eq!(count, 32 * 29_290_023);
    let mut src = BufReader::new(file);
    use std::io::Read;
    let mut data = [0u8; 32];
    for _ in 0..count / 32 {
        src.read_exact(&mut data).unwrap();
        let i = row::<1>(&data)[0] as usize;
        if !chosen[i] {
            continue;
        }
        for (j, after, e) in [
            (i, true, word::<6>(&data[4..])),
            (n.next[i], false, word::<6>(&data[16..])),
        ] {
            if seen.insert((j, after, e)) {
                marked.insert((j, after, e));
            }
        }
    }
    assert_eq!(marked.len(), 419_001);
    for (j, after, e) in marked {
        let sign = if after { 1 } else { -1 };
        writeln!(out, "{label} {j} {sign} {e:?}").unwrap();
        label += 1;
    }
    out.flush().unwrap();
    assert_eq!(seen.len(), 1_857_521);
    println!("Parts: {} observation labels", seen.len());
}
// Literal names use the same chart search as levels. The sparse choices
// refer to observation classes at each slot. Runs toggle membership in
// lexicographic order on the two records. Sort the resulting placements
// in high-register order within each batch before assigning prices.
fn literal(c: &Charts, m: &Matches, mut known: HashSet<(usize, Reading)>) {
    let mut out = BufWriter::new(File::create(path("literal.txt")).unwrap());
    let mut rows = Vec::new();
    let mut first = None;
    let mut total = 0;
    let mut ties = 0;
    for line in lines(ROOT, "literal.seed").chain(std::iter::once(String::from("batch 0"))) {
        if let Some(label) = line.strip_prefix("batch ") {
            if let Some(base) = first {
                rows.sort_unstable();
                for (j, &(h, k, u, g)) in rows.iter().enumerate() {
                    let id: usize = base + j;
                    if !known.insert((u, (h, k, g))) {
                        ties += 1;
                    }
                    writeln!(out, "{id} {u} {h} {k} {g}").unwrap();
                }
                total += rows.len();
                rows.clear();
            }
            first = Some(label.parse::<usize>().unwrap());
            continue;
        }
        let (names, runs) = line.split_once('/').unwrap();
        let mut keys = names
            .split_ascii_whitespace()
            .map(|s| s.parse::<i32>().unwrap());
        let key = keys.next().unwrap();
        let u = if key < 0 {
            (-key - 1) as usize
        } else {
            key as usize
        };
        let candidates: Vec<_> = m.pool[u]
            .iter()
            .copied()
            .filter(|&q| key < 0 || !known.contains(&(u, q)))
            .map(|q| (neighbours(c, m, q), q))
            .collect();
        let mut sides = HashSet::new();
        let mut all = false;
        for r in keys {
            if r == 0 {
                all = true;
                continue;
            }
            let side = usize::from(r > 0);
            let e = candidates[r.unsigned_abs() as usize - 1].0[side];
            assert!(sides.insert((side, e)));
        }
        let mut cuts = runs
            .split_ascii_whitespace()
            .map(|s| s.parse::<usize>().unwrap());
        let mut next = cuts.next();
        let mut toggle = false;
        let mut order: Vec<_> = (0..candidates.len()).collect();
        order.sort_by_key(|&i| candidates[i].0);
        for (pos, j) in order.into_iter().enumerate() {
            if next == Some(pos) {
                toggle = !toggle;
                next = cuts.next().map(|step| pos + step);
            }
            let ([a, b], (h, k, g)) = candidates[j];
            if toggle ^ (all || sides.contains(&(0, a)) || sides.contains(&(1, b))) {
                rows.push((h, k, u, g));
            }
        }
        assert_eq!(
            next,
            None,
            "slot {u} count {} batch {first:?}",
            candidates.len()
        );
    }
    assert_eq!((total, ties), (606_432, 18));
    out.flush().unwrap();
    println!("Literal levels: {total} readings, {ties} repeated");
}

fn main() {
    let n = Nat::make();
    let c = Charts::new();
    let m = matches(&n, &c);
    let edges = bytes("wide.edges");
    let known = levels(&n, &c, &m, &edges);
    literal(&c, &m, known);
    parts(&n, &c, &m, &edges);
}
