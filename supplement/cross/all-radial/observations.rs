//! Recover observations from signed names, allowing both possible orders.
use super::*;

pub struct Catalog {
    pub enabled: Vec<bool>,
    pub visible: Vec<bool>,
    pub named: Vec<bool>,
    pub q: HashMap<Exposure, usize>,
    pub reach: HashMap<Record, usize>,
    pub code: HashMap<Exposure, i32>,
    pub increase: HashMap<(usize, [i32; 2]), i32>,
}

// Bound candidates before taking maxima. A small observed maximum alone
// would not justify using a negative sentinel to initialize an accumulator.
fn limits(p: &Prices) {
    assert_eq!(SCALE % D1, 0);
    assert_eq!(SCALE % U, 0);
    let mut b = HashMap::new();
    let mut rows = lines("duty.txt");
    assert_eq!(rows.next().unwrap().parse::<i128>().unwrap(), D1);
    for row in rows {
        let mut f = row.split_ascii_whitespace();
        if f.next() != Some("b") {
            continue;
        }
        let id = f.next().unwrap().parse::<usize>().unwrap();
        let val = f.next().unwrap().parse::<i64>().unwrap();
        assert!(b.insert(id, val).is_none() && f.next().is_none());
    }
    assert_eq!(b[&720_000_461], 0);
    let mut largest = 0;
    for row in lines("active.links") {
        let k = row
            .split_ascii_whitespace()
            .next()
            .unwrap()
            .parse::<usize>()
            .unwrap();
        assert!((730_000_000..740_000_000).contains(&k));
        let duty = b[&k];
        assert!(duty >= 0);
        largest = largest.max(duty);
    }
    // Every unscaled signed sum in the radial level code has at most
    // two levels and two conditional payments. The extra debit is zero.
    let bound = 2 * (i128::from(p.peak) + i128::from(largest));
    assert!(p.peak <= 3_069_697_215_286_560 && largest <= 1_286_821_216_778_120);
    assert!(bound <= i128::from(i64::MAX));
    // HH uses a raw i64 face numerator and two i64 cap numerators.
    // Marked corrections use at most four i32 terms. Allow all at once.
    let wide = bound * (SCALE / D1) + 3 * (1i128 << 63) * (SCALE / U) + 4 * (1i128 << 31) * SCALE;
    assert!(wide < 1i128 << 107 && wide < -VOID);
    println!("Largest conditional numerator {largest}");
    println!("Bounds before maximization in i64 and i128 units {bound} {wide}");
}

fn named(l: &Low, p: &Prices) -> (Vec<bool>, Vec<bool>) {
    let mut labels = HashSet::new();
    let mut seen = HashMap::<Presentation, usize>::new();
    let mut visible = vec![false; N];
    let mut named = vec![false; N];
    let mut ties = HashSet::new();
    let mut unequal = 0;
    for file in ["levels.txt", "literal.txt"] {
        let exact = file == "levels.txt";
        for row in lines(file) {
            let [j, i, h, k, g] = ints(&row);
            assert!(l.selected[i] && h < HIGH && k < 24 && g < 96 && j < p.j.len());
            assert!(labels.insert(j));
            if exact {
                visible[i] = true;
            }
            named[i] = true;
            let key = (h, k, i, g);
            if let Some(old) = seen.insert(key, j) {
                assert!(!exact && old >= 3_000_000 && ties.insert(key));
                unequal += usize::from(p.j[old] != p.j[j]);
            }
        }
    }
    println!(
        "Presentation names {} double literal keys {} with unequal prices {unequal}",
        labels.len(),
        ties.len()
    );
    (visible, named)
}

fn passive(l: &Low, p: &Prices) -> Vec<bool> {
    let mut enabled = l.selected.clone();
    let mut seen = HashSet::new();
    let mut other = vec![false; N];
    let mut bins = [0usize; 4];
    for row in lines("passive.txt") {
        let (v, (i, t, r)) = exposure(&row, false);
        assert!(!l.selected[i] && !l.marked(i) && !l.marked(l.prev[i]));
        assert!(v < p.other.len() && seen.insert((i, t, r)));
        bins[2 * t + usize::from(r == WILD)] += 1;
        if r == WILD {
            if t == 0 {
                assert_eq!(v, 2 * i);
                enabled[i] = true;
            } else {
                other[i] = true;
            }
        }
    }
    for i in 0..N {
        if !l.selected[i] {
            assert_eq!(enabled[i], other[i]);
            if l.marked(i) || l.marked(l.prev[i]) {
                assert!(!enabled[i]);
                assert_eq!(p.exterior(l, i), 0);
            }
        }
    }
    println!("O before specific and wildcard, after specific and wildcard {bins:?}");
    enabled
}

fn requests(
    c: &Charts,
    l: &Low,
    edge: &Edges,
    decoder: &HashMap<usize, Exposure>,
) -> HashMap<(usize, [i32; 2]), i32> {
    // extra.bin lists only strictly positive gains by row of obs.bin.
    let mut extra = HashMap::new();
    records::<8>("extra.bin", |_, r| {
        let v = i32_at(r, 1);
        assert!(v > 0 && extra.insert(u32_at(r, 0), v).is_none());
    });
    let mut keys = HashMap::new();
    let mut requests = 0;
    let mut ties = 0;
    let mut differing = 0;
    let mut awarded = 0;
    let mut increased = 0;
    let n = records::<28>("obs.bin", |r, b| {
        if u32_at(b, 0) != b'P' as usize || u32_at(b, 4) != 0 || !l.marked(u32_at(b, 2)) {
            return;
        }
        requests += 1;
        let gain = extra.remove(&r).unwrap_or(0);
        increased += usize::from(gain > 0);
        let k = u32_at(b, 1);
        let [i, j, flag] = edge.at(k);
        assert!(l.selected[i] && l.selected[j]);
        let g = flag / 8;
        let t = usize::from(i != u32_at(b, 2));
        let s = t ^ usize::from(g < 48);
        for (v, side, turn) in [(i, t, u32_at(b, 2)), (j, s, u32_at(b, 3))] {
            assert_eq!(turn, if side == 0 { v } else { l.prev[v] });
            assert!(l.marked(turn));
        }
        let targets = [(l.exposed(i, t), t), (l.exposed(j, s), s)];
        let ids = [i32_at(b, 5), i32_at(b, 6)];
        // These release requests all carry two specific, uncancelled names.
        assert!(!ids.contains(&0) && ids[0] + ids[1] != 0);
        let mut key = ids;
        key.sort_unstable();
        let val = keys.entry((2 * k + t, key)).or_insert(gain);
        *val = (*val).min(gain);
        let names = ids.map(|id| {
            let (slot, side, e) = decoder[&(id.unsigned_abs() as usize - 1)];
            assert_eq!(side, usize::from(id > 0));
            assert_ne!(e, WILD);
            ((slot, side), e)
        });
        let mut orders = 0;
        for a in 0..2 {
            if names[a].0 == targets[0] && names[1 - a].0 == targets[1] {
                orders += 1;
                let x = names[a].1;
                let y = names[1 - a].1;
                assert_eq!(x, exchange(c.act(g, y)), "chord at request {r}");
            }
        }
        assert!(orders >= 1);
        if orders == 2 {
            ties += 1;
            if names[0].1 != names[1].1 {
                differing += 1;
                assert_eq!(gain, 0, "ambiguous gain at request {r}");
            } else if gain > 0 {
                awarded += 1;
            }
        }
    });
    assert_eq!(n, 5_552_512);
    assert!(extra.is_empty());
    println!(
        "Marked HH requests {requests} repeated sorted keys {} increased rows {increased} increased keys {}",
        requests - keys.len(),
        keys.values().filter(|&&x| x > 0).count()
    );
    println!(
        "Two valid name orders {ties} differing records {differing} gains with equal records {awarded} gains with differing records 0"
    );
    keys.retain(|_, v| *v > 0);
    keys
}

pub fn check(c: &Charts, l: &Low, edge: &Edges, p: &Prices) -> Catalog {
    limits(p);
    let (visible, named) = named(l, p);
    let enabled = passive(l, p);
    let mut reach = HashMap::new();
    records::<12>("reach.bin", |id, r| {
        let w: Record =
            std::array::from_fn(|t| u16::from_le_bytes(r[2 * t..2 * t + 2].try_into().unwrap()));
        assert!(w.iter().all(|&v| v <= BL));
        assert_eq!(id == 0, w == WILD);
        assert!(reach.insert(w, id).is_none());
    });
    println!(
        "Distinct reach records including the unspecified record {}",
        reach.len()
    );

    let mut decoder = HashMap::new();
    let mut distinct = HashSet::new();
    let mut code = HashMap::new();
    let mut wild = vec![[false; 2]; N];
    for line in lines("parts.txt") {
        let (id, (i, t, r)) = exposure(&line, true);
        assert!(l.selected[i] && (4 * N..Q_BASE).contains(&id) && id < p.v.len());
        assert!(distinct.insert((i, t, r)) && decoder.insert(id, (i, t, r)).is_none());
        if r == WILD {
            wild[i][t] = true;
        } else if l.record[i][2 * t] == BL {
            let v = i32::try_from(id + 1).unwrap();
            code.insert((i, t, r), if t == 1 { v } else { -v });
        }
    }
    let v_count = distinct.len();
    drop(distinct);
    for (i, &pair) in wild.iter().enumerate() {
        assert_eq!(pair, [l.selected[i]; 2]);
    }
    let mut q = HashMap::new();
    let mut count_i = 0;
    for line in lines("updates.txt") {
        if let Some(row) = line.strip_prefix("Q ") {
            let [j, v] = ints(row);
            assert!(v < Q_BASE && j < p.j.len());
            let key = decoder[&v];
            assert_ne!(key.2, WILD);
            assert!(q.insert(key, j).is_none());
            assert!(decoder.insert(Q_BASE + j, key).is_none());
            let v = i32::try_from(Q_BASE + j + 1).unwrap();
            assert!(code.insert(key, if key.1 == 1 { v } else { -v }).is_some());
        } else {
            let row = line.strip_prefix("I ").unwrap();
            let (j, (i, _, r)) = exposure(row, true);
            assert!(l.selected[i] && j < p.j.len());
            assert_ne!(r, WILD);
            count_i += 1;
        }
    }
    let mut synthetic = 0;
    for row in lines("synthetic.txt") {
        let (j, (i, _, r)) = exposure(&row, false);
        assert!(l.selected[i] && j < p.j.len());
        assert_ne!(r, WILD);
        synthetic += 1;
    }
    println!(
        "Distinct V addresses {v_count} specific Q {} I {count_i} synthetic {synthetic}",
        q.len()
    );
    let increase = requests(c, l, edge, &decoder);
    Catalog {
        enabled,
        visible,
        named,
        q,
        reach,
        code,
        increase,
    }
}
