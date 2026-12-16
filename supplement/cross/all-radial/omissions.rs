//! Reconstruct expected domains instead of accepting absent rows as impossible.
use super::*;
use observations::Catalog;

struct Bands {
    high: Vec<i64>,
    observed: HashSet<(usize, usize, usize)>,
}
impl Bands {
    fn read(l: &Low, p: &Prices, names: &Catalog) -> Self {
        let mut high = vec![LOW; 2 * N];
        let mut wildcard = vec![None; 2 * N];
        let mut observed = HashSet::new();
        for row in lines("radial.bands") {
            let mut f = row.split_ascii_whitespace();
            let u = f.next().unwrap().parse::<usize>().unwrap();
            let t = f.next().unwrap().parse::<usize>().unwrap();
            assert!(names.enabled[u] && t < 2);
            let rec: Record = std::array::from_fn(|_| f.next().unwrap().parse::<u16>().unwrap());
            assert!(rec.iter().all(|&w| w <= BL));
            let v = f.next().unwrap().parse::<i64>().unwrap();
            assert!(f.next().is_none());
            let id = 2 * u + t;
            if rec == WILD {
                assert!(wildcard[id].replace(v).is_none());
            } else {
                assert!(v.checked_abs().unwrap() <= p.peak);
                high[id] = high[id].max(v);
                let i = if t == 0 { l.prev[u] } else { u };
                if names.visible[u] && !l.marked(i) {
                    let r = names.reach[&exchange(rec)];
                    assert_ne!(r, 0);
                    assert!(observed.insert((u, t, r)));
                }
            }
        }
        let mut absent_long = 0;
        for id in 0..2 * N {
            let u = id / 2;
            if names.enabled[u] {
                assert_eq!(wildcard[id], Some(high[id]));
                let turn = if id % 2 == 0 { l.prev[u] } else { u };
                if l.marked(turn) && high[id] == LOW {
                    absent_long += 1;
                }
            } else {
                assert!(wildcard[id].is_none());
                high[id] = 0;
            }
        }
        println!(
            "Expected separate mixed triangle observations {} absent marked H exposures {absent_long}",
            observed.len()
        );
        Self { high, observed }
    }
}

// On a selected marked turn, count the full Cartesian product of
// outgoing contacts at its two slots. Check each W key for membership
// and strict order below. Equal cardinality then proves no omission.
fn eligibility(c: &Charts, l: &Low, edge: &Edges) -> (Vec<bool>, usize) {
    let mut live = vec![false; EDGES + 1];
    let mut degree = vec![0usize; N];
    let count = records::<16>("wide.sides", |k, row| {
        if k == 0 || i64_at(row, 0) == i64::MAX {
            return;
        }
        live[k] = true;
        let [u, v, h] = edge.at(k);
        assert_eq!(
            h & 3,
            2 * usize::from(l.marked(u)) + usize::from(l.marked(l.prev[u]))
        );
        let g = h / 8;
        let fixed = u == v && c.inv[g] == g;
        assert_eq!(h & 4 != 0, fixed && g < 48);
        if l.selected[u] && l.selected[v] {
            degree[u] += 1;
            if !fixed {
                degree[v] += 1;
            }
        }
    });
    assert_eq!(count, EDGES + 1);
    let paths = (0..N)
        .filter(|&i| l.marked(i))
        .map(|i| degree[i] * degree[l.next[i]])
        .sum();
    (live, paths)
}
fn start(c: &Charts, l: &Low, edge: &Edges, live: &[bool], code: usize) -> usize {
    let k = code / 2;
    assert!(live[k]);
    let [a, b, flag] = edge.at(k);
    assert!(l.selected[a] && l.selected[b]);
    if code % 2 == 0 {
        a
    } else {
        assert!(a != b || c.inv[flag / 8] != flag / 8);
        b
    }
}

pub fn check(c: &Charts, l: &Low, edge: &Edges, p: &Prices, names: &Catalog, critical: i128) {
    let mut bands = Bands::read(l, p, names);
    let (live, paths) = eligibility(c, l, edge);
    let mut single = vec![0u8; N];
    let mut pair = vec![0u8; 2 * (EDGES + 1)];
    let mut no_high = vec![false; pair.len()];
    let mut last_w = None;
    let mut count_w = 0usize;
    let mut exact_o = 0usize;
    let mut found = false;
    for file in ["radial.iq", "radial.hh", "radial.pwb"] {
        let mut peak = 0i128;
        let mut missing = 0;
        let count = records::<32>(file, |_, b| {
            let [kind, k, m, r] = std::array::from_fn(|j| u32_at(b, j));
            let v = i128::from_le_bytes(b[16..].try_into().unwrap());
            if v != VOID {
                assert!(v.checked_abs().unwrap() < 1i128 << 107);
                peak = peak.max(v.abs());
            } else {
                missing += 1;
            }
            match u8::try_from(kind).unwrap() {
                b'W' => {
                    assert_eq!(file, "radial.pwb");
                    assert!(l.marked(k));
                    assert_eq!(start(c, l, edge, &live, m), k);
                    assert_eq!(start(c, l, edge, &live, r), l.next[k]);
                    let key = (k, m, r);
                    assert!(last_w.is_none_or(|last| last < key));
                    last_w = Some(key);
                    count_w += 1;
                }
                b'P' => {
                    assert!(live[k] && m < 2 && r < 4);
                    let [u, _, _] = edge.at(k);
                    let mark = l.marked(if m == 0 { u } else { l.prev[u] });
                    let id = 2 * k + m;
                    assert_eq!(pair[id] & (1 << r), 0);
                    pair[id] |= 1 << r;
                    if mark {
                        assert_eq!(file, "radial.iq");
                    } else {
                        assert_eq!(file, "radial.pwb");
                        assert_eq!(r, 0);
                        no_high[id] = v == VOID;
                        if id == target::SIDE {
                            assert_eq!(v, critical);
                            found = true;
                        }
                    }
                }
                b'I' => {
                    let i = k;
                    let j = l.next[i];
                    let mark = l.marked(i);
                    assert!(m < 4);
                    assert_eq!(
                        file,
                        if m == 0 && !mark {
                            "radial.hh"
                        } else {
                            "radial.iq"
                        }
                    );
                    let mut specific = false;
                    if m == 1 || m == 2 {
                        let (u, t) = if m == 1 { (j, 0) } else { (i, 1) };
                        let h = bands.high[2 * u + t];
                        if !mark && names.visible[u] && h != LOW {
                            assert!(bands.observed.remove(&(u, t, r)));
                            assert_ne!(v, VOID);
                            specific = true;
                        }
                    }
                    if !specific {
                        assert_eq!(r, 0);
                        assert_eq!(single[i] & (1 << m), 0);
                    }
                    single[i] |= 1 << m;
                    if m != 0 {
                        let e1 = if m & 1 == 1 { p.exterior(l, i) } else { 0 };
                        let e2 = if m & 2 == 2 { p.exterior(l, j) } else { 0 };
                        let h = match m {
                            1 => bands.high[2 * j],
                            2 => bands.high[2 * i + 1],
                            _ => 0,
                        };
                        assert_eq!(v == VOID, h == LOW);
                        if h != LOW && (m == 3 || mark || !l.selected[i]) {
                            // There is no conditional duty in any of these cases.
                            assert_eq!(v, i128::from(e1 - e2 + h) * (SCALE / D1));
                            if !l.selected[i]
                                && (m & 1 != 0 || !names.enabled[i])
                                && (m & 2 != 0 || !names.enabled[j])
                            {
                                exact_o += 1;
                            }
                        }
                    }
                }
                _ => panic!("unexpected table kind"),
            }
        });
        println!("{file} rows {count} impossible {missing} peak absolute finite numerator {peak}");
    }
    assert!(found && bands.observed.is_empty());
    assert_eq!(paths, count_w);
    println!("Selected W Cartesian products and distinct valid rows {paths}");

    let disabled = |u: usize| !names.enabled[u] && p.exterior(l, u) != 0;
    let mut omitted = 0;
    let mut touches = 0;
    let mut both = 0;
    for i in 0..N {
        let j = l.next[i];
        let on = names.enabled[i] || names.enabled[j];
        if disabled(i) || disabled(j) {
            touches += 1;
            both += usize::from(on);
        }
        for m in 0..4 {
            let present = single[i] & (1 << m) != 0;
            let e = p.exterior(l, i) != 0 || p.exterior(l, j) != 0;
            assert_eq!(present, on || (e && m != 0));
            if !present {
                assert!(!l.selected[i] && !on);
                assert!(m & 1 == 0 || p.exterior(l, i) == 0);
                assert!(m & 2 == 0 || p.exterior(l, j) == 0);
                omitted += 1;
            }
        }
    }
    let count_disabled = (0..N).filter(|&i| disabled(i)).count();
    println!(
        "H disabled and E nonzero {count_disabled} I turns touched {touches} also H enabled {both}"
    );
    println!(
        "O singleton masks omitted with zero applicable levels {omitted} scalar-only E comparisons {exact_o}"
    );

    let mut last = 0;
    let mq = records::<20>("q2expanded.bin", |_, b| {
        let id = u32_at(b, 0);
        assert!(id > last && live[id / 2]);
        last = id;
        let [u, v, _] = edge.at(id / 2);
        assert!(l.marked(if id % 2 == 0 { u } else { l.prev[u] }));
        let mut expect = 0u8;
        for m in 0..4 {
            let q = i32_at(b, 1 + m);
            assert!(q >= 0);
            if q > 0 && (l.selected[u] || l.selected[v]) {
                expect |= 1 << m;
            }
        }
        assert_eq!(pair[id], expect);
    });
    let mut marks = 0;
    let mut passive = 0;
    let mut ext = 0;
    for k in 1..=EDGES {
        if !live[k] {
            continue;
        }
        let [u, v, h] = edge.at(k);
        for side in 0..2 {
            if h & (2 >> side) != 0 {
                marks += 1;
                continue;
            }
            let a = l.exposed(u, side);
            let b = l.exposed(v, side ^ usize::from(h / 8 < 48));
            let needed = names.enabled[a] || names.enabled[b];
            assert_eq!(pair[2 * k + side], u8::from(needed));
            passive += usize::from(!needed);
            ext += usize::from(disabled(a) || disabled(b));
        }
    }
    assert_eq!(marks, mq);
    let mut excluded = 0;
    let n = records::<8>("minhighfull.bin", |id, b| {
        if pair[id] & 1 == 0 {
            return;
        }
        let [u, _, _] = edge.at(id / 2);
        if l.marked(if id % 2 == 0 { u } else { l.prev[u] }) {
            return;
        }
        let v = i64_at(b, 0);
        assert!((0..=INF).contains(&v));
        if v == INF {
            assert!(no_high[id]);
            excluded += 1;
        }
    });
    assert_eq!(n, pair.len());
    println!(
        "Checked marked P sides {marks} triangular P with both H levels disabled {passive} touching disabled nonzero E {ext}"
    );
    println!("Enabled P with missing high minimum {excluded} all excluded by common H matching");
}
