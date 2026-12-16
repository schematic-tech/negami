//! Compute every signed level bound in radial.iq. The gains validator
//! separately verifies the input slack and donor columns used here.
use super::*;
use observations::Catalog;
use readings::Book;
use windows::Windows;

type Singletons = HashMap<[usize; 3], i128>;
type Mixed = HashMap<usize, Vec<(Record, i64)>>;

fn scalar(l: &Low, p: &Prices, u: usize, t: usize) -> i64 {
    let x = p.exterior(l, u);
    if t == 1 { x } else { -x }
}

fn singletons(l: &Low, p: &Prices, names: &Catalog, book: &Book) -> Singletons {
    let mut mark = vec![None; N];
    let corrections = fs::read("q145.bin").unwrap();
    let mut retained = 0;
    let n = records::<32>("q1exact.bin", |k, b| {
        let i = u32_at(b, 0);
        let j = l.next[i];
        assert!(l.marked(i));
        if !l.selected[i] {
            return;
        }
        let r = raw_record(&b[4..]);
        let s = raw_record(&b[16..]);
        let (Some(x), Some(y)) = (book.side[i][1].get(r), book.side[j][0].get(s)) else {
            return;
        };
        let g = i32_at(b, 7);
        let delta = i32_at(&corrections, k);
        assert!(g >= 0 && delta >= 0);
        let value =
            i128::from(x.ordinary + y.ordinary) * FEE - (i128::from(g) + i128::from(delta)) * SCALE;
        update(&mut mark[i], value);
        retained += 1;
    });
    assert_eq!(n * 4, corrections.len());
    println!("Marked singleton HH records {n} selected with both high lists present {retained}");

    let mut rows = Singletons::new();
    let mut unpriced = 0;
    for i in 0..N {
        let j = l.next[i];
        let x = scalar(l, p, i, 1);
        let y = scalar(l, p, j, 0);
        if l.marked(i) {
            if l.selected[i] {
                rows.insert([i, 0, 0], mark[i].unwrap_or(VOID));
            } else {
                assert_eq!((x, y), (0, 0));
                unpriced += 1;
            }
        }
        if !names.enabled[i] && !names.enabled[j] && x == 0 && y == 0 {
            unpriced += 3;
            continue;
        }
        rows.insert([i, 3, 0], i128::from(x + y) * FEE);
        for (mask, u, t, exterior) in [(1, j, 0, x), (2, i, 1, y)] {
            let side = &book.side[u][t];
            if !names.enabled[u] {
                rows.insert([i, mask, 0], i128::from(exterior) * FEE);
                continue;
            }
            if side.groups.is_empty() {
                rows.insert([i, mask, 0], VOID);
                continue;
            }
            for group in &side.groups {
                let obs = if !l.marked(i) && names.visible[u] {
                    names.reach[&exchange(group.record)]
                } else {
                    0
                };
                let best = if l.marked(i) {
                    group.ordinary
                } else {
                    // B720[461] is independently checked to be zero.
                    side.read(group)
                        .iter()
                        .map(|s| s.value - book.grant(b'I', 2 * u + t, s.name))
                        .max()
                        .unwrap()
                };
                let amount = i128::from(best + exterior) * FEE;
                rows.entry([i, mask, obs])
                    .and_modify(|x| *x = (*x).max(amount))
                    .or_insert(amount);
            }
        }
    }
    println!(
        "Singleton IQ keys {} zero-level fallback masks {unpriced}",
        rows.len()
    );
    rows
}

fn mixed() -> Mixed {
    let mut codes = HashSet::new();
    for l in lines("mq.select") {
        assert!(codes.insert(ints::<1>(&l)[0]));
    }
    let mut map = Mixed::new();
    let mut seen = HashSet::new();
    for l in lines("mqprice") {
        let f = ints::<8>(&l);
        let rec = std::array::from_fn(|j| u16::try_from(f[j + 1]).unwrap());
        assert!(codes.contains(&f[0]) && seen.insert((f[0], rec)));
        map.entry(f[0])
            .or_default()
            .push((rec, i64::try_from(f[7]).unwrap()));
    }
    assert_eq!(codes.len(), map.len());
    map
}
struct Query<'a> {
    c: &'a Charts,
    l: &'a Low,
    e: &'a Edges,
    p: &'a Prices,
    names: &'a Catalog,
    fit: &'a Windows,
    book: &'a Book,
    mixed: &'a Mixed,
}
impl Query<'_> {
    fn pair(&self, id: usize, mask: usize, gain: i64, bonus: i64, counts: &mut [usize; 7]) -> i128 {
        let [a, b, h] = self.e.at(id / 2);
        let g = h / 8;
        let t = id % 2;
        let s = t ^ usize::from(g < 48);
        let i = self.l.exposed(a, t);
        let j = self.l.exposed(b, s);
        let (left, right) = (&self.book.side[i][t], &self.book.side[j][s]);
        let ordinary = |u: usize, r: usize| {
            if self.names.enabled[u] {
                self.book.side[u][r].ordinary
            } else {
                Some(0)
            }
        };
        let total = |value: i64, q: i64| i128::from(value) * FEE - i128::from(q + bonus) * SCALE;
        if mask != 0 {
            if mask == 3 {
                let x = exchange(self.l.record[i]);
                let y = self.c.act(g, exchange(self.l.record[j]));
                let (l, r) = if t == 0 { (x, y) } else { (y, x) };
                if !self.fit.pair_exteriors(l, self.c.mirror(r)) {
                    counts[0] += 1;
                    return VOID;
                }
            }
            let u = if mask & 1 != 0 {
                Some(scalar(self.l, self.p, i, t))
            } else {
                ordinary(i, t)
            };
            let v = if mask & 2 != 0 {
                Some(scalar(self.l, self.p, j, s))
            } else {
                ordinary(j, s)
            };
            return match (u, v) {
                (Some(x), Some(y)) => total(x + y, gain),
                _ => VOID,
            };
        }
        if !self.l.selected[i] || !self.l.selected[j] {
            assert_ne!(self.l.selected[i], self.l.selected[j]);
            let active = if self.l.selected[i] { left } else { right };
            if let Some(rows) = self.mixed.get(&id) {
                assert_eq!(rows.iter().map(|e| e.1).min(), Some(gain));
                counts[1] += 1;
                let mut best = None;
                for &(rec, q) in rows {
                    counts[2] += 1;
                    if let Some(group) = active.get(rec) {
                        update(&mut best, total(group.paired, q));
                    }
                }
                return best.unwrap_or(VOID);
            }
            return active.paired.map_or(VOID, |x| total(x, gain));
        }
        // Iterate the second endpoint. Its observation determines
        // the first by exchange after transport into the first frame.
        let mut best = None;
        for b in right.groups.iter() {
            let r = exchange(self.c.act(g, b.record));
            let Some(a) = left.get(r) else { continue };
            let x = self.names.code[&(i, t, r)];
            let y = self.names.code[&(j, s, b.record)];
            let key = if x + y == 0 {
                [0, 0]
            } else {
                [x.min(y), x.max(y)]
            };
            let add = i64::from(self.names.increase.get(&(id, key)).copied().unwrap_or(0));
            counts[3] += 1;
            counts[4] += usize::from(add > 0);
            counts[5] += usize::from(i == j && t == s);
            counts[6] += usize::from(i == j && t == s && add > 0);
            update(&mut best, total(a.paired + b.paired, gain + add));
        }
        best.unwrap_or(VOID)
    }
}

pub fn check(
    c: &Charts,
    l: &Low,
    e: &Edges,
    p: &Prices,
    names: &Catalog,
    fit: &Windows,
    book: &Book,
) {
    let mut single = singletons(l, p, names, book);
    let data = fs::read("radial.iq").unwrap();
    let mut first = 0;
    for row in data.chunks_exact(32) {
        let ([k, i, m, r], v) = binary_row(row);
        if k != usize::from(b'I') {
            break;
        }
        let want = single.remove(&[i, m, r]).unwrap();
        assert_eq!(v, want, "IQ singleton {i} {m} {r}");
        first += 32;
    }
    assert!(single.is_empty());
    drop(single);
    let data = &data[first..];
    let chords = mixed();
    let task = Query {
        c,
        l,
        e,
        p,
        names,
        fit,
        book,
        mixed: &chords,
    };
    let base = fs::read("q2expanded.bin").unwrap();
    let incr = fs::read("q139.bin").unwrap();
    let n = base.len() / 20;
    assert_eq!(n * 16, incr.len());
    let mut start = Vec::with_capacity(n);
    let mut fallback = 0;
    let mut offset = 0usize;
    for row in base.chunks_exact(20) {
        let [u, v, _] = e.at(u32_at(row, 0) / 2);
        let masks = (1..=4).filter(|&k| u32_at(row, k) != 0).count();
        if l.selected[u] || l.selected[v] {
            start.push(offset);
            offset += masks;
        } else {
            start.push(usize::MAX);
            fallback += masks;
        }
    }
    assert_eq!(offset * 32, data.len());
    let stats = jobs(n, 2048, |range| {
        let mut count = [0usize; 7];
        let mut finite = [0usize; 4];
        for k in range {
            let mut u = start[k];
            let b = &base[k * 20..];
            let d = &incr[k * 16..];
            let id = u32_at(b, 0);
            assert_eq!(id, u32_at(d, 0));
            for mask in 0..4 {
                let q = i64::from(i32_at(b, 1 + mask));
                let inc = if mask == 3 {
                    0
                } else {
                    i64::from(i32_at(d, 1 + mask))
                };
                assert!(q >= 0 && inc >= 0);
                if q == 0 {
                    continue;
                }
                if u == usize::MAX {
                    continue;
                }
                let (key, v) = binary_row(&data[u * 32..]);
                assert_eq!(key, [usize::from(b'P'), id / 2, id % 2, mask]);
                u += 1;
                let want = task.pair(id, mask, q, inc, &mut count);
                assert_eq!(v, want, "IQ marked pair {id} mask {mask}");
                finite[mask] += usize::from(v != VOID);
            }
        }
        (count, finite)
    });
    let mut counts = [0usize; 7];
    let mut finite = [0usize; 4];
    for (u, v) in stats {
        for i in 0..7 {
            counts[i] += u[i];
        }
        for i in 0..4 {
            finite[i] += v[i];
        }
    }
    assert_eq!(counts[1], chords.len());
    println!(
        "Exact IQ marked pair rows {offset} finite by mask {finite:?} O,O zero-level rows {fallback}"
    );
    println!(
        "Excluded EE {} mixed conditional sides {} records {}",
        counts[0], counts[1], counts[2]
    );
    println!(
        "HH chord pairs {} increased {} equal slot and sign {} increased {}",
        counts[3], counts[4], counts[5], counts[6]
    );
}
