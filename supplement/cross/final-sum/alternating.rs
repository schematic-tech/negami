// Exactly two nonempty low runs can share a short face, only in L,N,L,N.
// Join the opposite HH observations and make ONE gross face comparison.
// This diagnostic uses no radial.iq values, no single-run net amounts and
// no increase from a failed opposite-low test.
use super::*;
type Pair = [Record; 2];

fn opposite(d: &Data, i: usize, g: usize) -> Pair {
    let mut pair = [d.low[i].next, i].map(|u| d.charts.chart(g, exchange(d.low[u].record)));
    if g >= 48 {
        pair.swap(0, 1);
    }
    pair
}

fn ends(d: &Data, i: usize) -> [End; 2] {
    [End { slot: i, after: true }, End { slot: d.low[i].next, after: false }]
}

fn high_bands(d: &Data) -> HashMap<(usize, Record), i128> {
    let mut tab = HashMap::new();
    for line in text("radial.bands").lines() {
        let [u, t, a, b, c, e, f, g, v] = ints::<9>(line);
        let s = End { slot: u as usize, after: t == 1 };
        if !d.low[s.turn(&d.low)].marked() {
            continue;
        }
        let key = [a, b, c, e, f, g].map(|x| u16::try_from(x).unwrap());
        if key == ANY || v == i64::MIN as i128 {
            continue;
        }
        assert!(d.low[s.slot].selected);
        assert_eq!(tab.insert((s.side(), key), v * (PPB / D1)), None);
    }
    tab
}

pub fn verify(d: &Data, tables: &Path) {
    let mut keys: HashMap<Pair, Vec<(u32, u8)>> = HashMap::new();
    let mut exterior = [(i128::MIN, 0usize, 0usize); 2];
    for (i, l) in d.low.iter().enumerate() {
        if !l.marked() {
            continue;
        }
        for g in 0..96 {
            keys.entry(opposite(d, i, g)).or_default().push((i as u32, g as u8));
        }
        // At an exterior we allow the two worst roles independently.
        // One adjacent high, if present, makes no corner contribution.
        for m in 1usize..4 {
            let mut net = l.x * PPB + l.y;
            let mut valid = true;
            for (a, s) in ends(d, i).into_iter().enumerate() {
                let ext = m & (1 << a) != 0;
                net -= d.direct(s, ext);
                if ext {
                    net += d.signed_e(s) + d.book.angle(s, [0; 3]);
                } else if let Some(h) = d.low[s.slot].high[s.after as usize] {
                    net += h;
                } else {
                    valid = false;
                }
            }
            let j = m.count_ones() as usize - 1;
            if valid {
                exterior[j] = exterior[j].max((net, i, m));
            }
        }
    }
    for (j, (net, i, m)) in exterior.into_iter().enumerate() {
        let n = 1 + j as i128;
        let margin = n * (E + K + EACH) - 2 * net;
        assert!(margin > 0);
        println!("Alternating E count {n} independent worst pair surplus {margin} at I {i} mask {m}");
    }
    let band = high_bands(d);
    let raw = binary("q1exact.bin");
    let extra = array("q145.bin", 29_290_023, i32::from_le_bytes);
    assert_eq!(raw.len(), extra.len() * 32);
    let mut halves = HashMap::new();
    let mut matches = 0;
    let mut absent = 0;
    let mut missing = 0;
    let mut required = HashSet::new();
    for (row, inc) in raw.chunks_exact(32).zip(extra) {
        let i = word(row, 0);
        let pair: Pair = std::array::from_fn(|arm| {
            std::array::from_fn(|j| {
                let p = 4 + 12 * arm + 2 * j;
                u16::from_le_bytes(row[p..p + 2].try_into().unwrap())
            })
        });
        if !keys.contains_key(&pair) {
            continue;
        }
        matches += 1;
        assert_eq!(inc, 0);
        assert!(d.low[i].marked());
        let mut cost = d.low[i].x * PPB + d.low[i].y;
        let mut valid = true;
        for (n, s) in ends(d, i).into_iter().enumerate() {
            cost -= d.direct(s, false);
            if d.low[i].selected {
                if let Some(&x) = band.get(&(s.side(), pair[n])) {
                    cost += x;
                } else {
                    missing += 1;
                    required.insert((s.side(), pair[n]));
                    valid = false;
                }
            }
        }
        if !valid {
            absent += 1;
            continue;
        }
        let gain = word(row, 7);
        assert!(gain <= 1_000_000_000);
        assert_eq!(halves.insert((i, pair), (cost, gain as i128 * PPB)), None);
    }
    prove_absence(d, required, tables);
    let mut count = 0usize;
    let mut min = (i128::MAX, [0usize; 3]);
    let mut split = (i128::MAX, [0usize; 3]);
    let mut unequal = 0;
    for (&(i, pair), &(left, a)) in &halves {
        for &(j, g) in &keys[&pair] {
            let (j, g) = (j as usize, g as usize);
            let other = opposite(d, i, d.charts.inverse[g]);
            let Some(&(right, b)) = halves.get(&(j, other)) else {
                continue;
            };
            // The two half-bounds concern the SAME slack. Use the better
            // bound on the whole face. Both high turns together pay at
            // least 2Q+2J, including the special redistribution at 199323.
            let half = |u: usize| (d.low[u].x.max(0) + 1) / 2;
            let total = (half(i) + half(j)) * PPB;
            let high = 2 * (Q + total);
            let special = 2 * Q + (total - 1_300_000 * PPB).max(0) + total + 1_300_000 * PPB;
            assert!(special >= high);
            let surplus = high + 2 * a.max(b) - left - right;
            split = split.min((high + a + b - left - right, [i, j, g]));
            count += 1;
            unequal += usize::from(a != b);
            min = min.min((surplus, [i, j, g]));
        }
    }
    println!(
        "Alternating HH keys {} matches {matches} excluded rows {absent} missing observations {missing} ordered joins {count} unequal half bounds {unequal} min {min:?}",
        keys.len()
    );
    assert!(count > 0 && min.0 >= split.0 && split.0 > 0);
    println!("Alternating HH split half allowances min {split:?}");
}

// If a required record has no named band, prove the omission directly.
// Try each marked high turn in all charts. The non-marked flank at the
// exposed contact, if present, must pass all three triangle windows.
fn prove_absence(d: &Data, needed: HashSet<(usize, Record)>, t: &Path) {
    let mut wanted: HashMap<Pair, Vec<End>> = HashMap::new();
    for &(side, obs) in &needed {
        let s = End { slot: side / 2, after: side % 2 != 0 };
        let high = exchange(d.low[s.slot].record);
        let pair = if s.after { [obs, high] } else { [high, obs] };
        wanted.entry(pair).or_default().push(s);
    }
    let triples: HashSet<_> = fs::read_to_string(t.join("fit3.tsv"))
        .unwrap()
        .lines()
        .map(|line| ints::<3>(line).map(|u| u16::try_from(u).unwrap()))
        .collect();
    let fours: HashSet<_> = fs::read_to_string(t.join("fit4.tsv"))
        .unwrap()
        .lines()
        .map(|line| ints::<4>(line).map(|u| u16::try_from(u).unwrap()))
        .collect();
    let fits = |a: Record, b: Record| {
        let [i, j, k, l] = [a[3], a[4], a[5], b[2]];
        match (i == BLANK, l == BLANK) {
            (true, true) => true,
            (true, false) => triples.contains(&d.charts.window([j, k, l])),
            (false, true) => triples.contains(&d.charts.window([i, j, k])),
            (false, false) => fours.contains(&d.charts.window([i, j, k, l])),
        }
    };
    let mut n = 0usize;
    let mut layouts = 0usize;
    let mut candidates = 0usize;
    let mut reached = HashSet::new();
    for line in text("high.txt").lines() {
        let v: Vec<_> = fields(line).map(number).collect();
        let slots = d.charts.declaration(&v);
        n += slots.len();
        let len = slots.len();
        for j in 0..len {
            if slots[j][2] != BLANK {
                continue;
            }
            for g in 0..96 {
                let at = |offset: usize| {
                    let shift = if g < 48 { offset } else { len + 1 - offset };
                    d.charts.chart(g, slots[(j + shift) % len])
                };
                layouts += 1;
                let pair = [at(0), at(1)];
                let Some(matches) = wanted.get(&pair) else {
                    continue;
                };
                for &s in matches {
                    candidates += 1;
                    reached.insert((s.side(), pair[usize::from(!s.after)]));
                    let l = &d.low[s.slot];
                    let ring = if s.after {
                        assert!(!d.low[l.prev].marked());
                        [l.record, at(2), exchange(d.low[l.prev].record)]
                    } else {
                        assert!(!l.marked());
                        [exchange(l.record), d.low[l.next].record, exchange(at(len - 1))]
                    };
                    assert!(
                        !(0..3).all(|u| fits(ring[u], ring[(u + 1) % 3])),
                        "compatible high missing at {s:?} pair {pair:?}"
                    );
                }
            }
        }
    }
    assert_eq!(n, 3_463_089);
    assert_eq!(reached, needed);
    println!(
        "Alternating missing side records {} high layouts {layouts} matches rejected by triangle tests {candidates}",
        needed.len()
    );
}
