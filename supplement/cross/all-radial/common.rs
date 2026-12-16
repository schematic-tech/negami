//! Match by native high turn first, including both directions of traversal
//! when a fixed raw contact permits them. No high lookup probes the
//! generator's tables.
use super::*;
use readings::{Book, Sight};

fn pair(
    c: &Charts,
    l: &Low,
    e: &Edges,
    k: usize,
    b: usize,
) -> ([usize; 2], [usize; 2], usize, Option<usize>) {
    let [i, j, h] = e.at(k);
    let g = h / 8;
    let t = b ^ usize::from(g < 48);
    let at = [l.exposed(i, b), l.exposed(j, t)];
    let fixed = i == j && c.inv[g] == g && g < 48;
    let claim = 2 * k + if fixed { 0 } else { b };
    (at, [b, t], g, Some(claim))
}
fn arm(c: &Charts, l: &Low, e: &Edges, p: usize, left: bool) -> (usize, usize, usize) {
    let [i, j, h] = e.at(p / 2);
    let (v, g) = if p % 2 == 0 {
        (j, h / 8)
    } else {
        (i, c.inv[h / 8])
    };
    let t = usize::from(left == (g < 48));
    (l.exposed(v, t), t, g)
}
fn wall(
    c: &Charts,
    l: &Low,
    e: &Edges,
    p: usize,
    q: usize,
) -> ([usize; 2], [usize; 2], usize, Option<usize>) {
    let (u, t, a) = arm(c, l, e, p, true);
    let (v, s, b) = arm(c, l, e, q, false);
    ([u, v], [t, s], c.product[c.inv[a]][b], None)
}

struct Test<'a> {
    c: &'a Charts,
    l: &'a Low,
    book: &'a Book,
}
impl Test<'_> {
    fn maximum(
        &self,
        [u, v]: [usize; 2],
        [t, s]: [usize; 2],
        g: usize,
        claim: Option<usize>,
    ) -> (Option<i64>, usize) {
        assert_eq!(s, t ^ usize::from(g < 48));
        let a = &self.book.side[u][t];
        let b = &self.book.side[v][s];
        let x = self.c.act(g, exchange(self.l.record[v]));
        let y = self.c.act(self.c.inv[g], exchange(self.l.record[u]));
        let (Some(ax), Some(by)) = (a.get(x), b.get(y)) else {
            return (None, 0);
        };
        let mut left = a.read(ax);
        let mut right = b.read(by);
        let mut count = 0;
        let mut best = None;
        let mut join = |a: Sight, b: Sight| {
            if self.c.product[g][b.chart()] != a.chart() {
                return;
            }
            count += 1;
            let pay = claim.map_or(0, |id| {
                self.book
                    .grant(b'P', id, a.name)
                    .max(self.book.grant(b'P', id, b.name))
            });
            update(&mut best, a.value + b.value - pay);
        };
        // Each list is sorted by native high turn and chart. Intersect
        // runs of equal turn and test all chart ties in a matching run.
        while !left.is_empty() && !right.is_empty() {
            let i = left[0].position();
            let j = right[0].position();
            if i < j {
                if left.len() > 32 * right.len() {
                    left = &left[left.partition_point(|s| s.position() < j)..];
                } else {
                    left = &left[1..];
                }
            } else if i > j {
                if right.len() > 32 * left.len() {
                    right = &right[right.partition_point(|s| s.position() < i)..];
                } else {
                    right = &right[1..];
                }
            } else {
                let mut nl = 1;
                while nl < left.len() && left[nl].position() == i {
                    nl += 1;
                }
                let mut nr = 1;
                while nr < right.len() && right[nr].position() == j {
                    nr += 1;
                }
                for &a in &left[..nl] {
                    for &b in &right[..nr] {
                        join(a, b);
                    }
                }
                left = &left[nl..];
                right = &right[nr..];
            }
        }
        assert!(best.is_none_or(|v| v <= ax.ordinary + by.ordinary));
        (best, count)
    }
}

pub fn check(c: &Charts, l: &Low, e: &Edges, book: &Book, names: &observations::Catalog) {
    let test = Test { c, l, book };
    let prices = fs::read("radial.pwb").unwrap();
    let h = fs::read("minhighfull.bin").unwrap();
    let n = prices.len() / 32;
    let raw = jobs(n, 4096, |range| {
        let mut stats = [[0usize; 3]; 2];
        for ix in range {
            let ([letter, k, p, q], actual) = binary_row(&prices[ix * 32..]);
            let w = letter == b'W' as usize;
            let (at, sides, g, claim) = if w {
                wall(c, l, e, p, q)
            } else {
                assert!(letter == b'P' as usize && q == 0);
                pair(c, l, e, k, p)
            };
            let (best, count) = test.maximum(at, sides, g, claim);
            let pos = usize::from(w);
            stats[pos][0] += 1;
            stats[pos][1] += usize::from(best.is_some());
            stats[pos][2] += count;
            if !w {
                assert_eq!(
                    best.is_none(),
                    i64_at(&h, 2 * k + p) == INF,
                    "raw side {}",
                    2 * k + p
                );
            }
            let value = best.map_or(VOID, |x| i128::from(x) * FEE);
            assert_eq!(actual, value, "common H at {letter} {k} {p} {q}");
        }
        stats
    });
    let mut tally = [[0usize; 3]; 2];
    for row in raw {
        for i in 0..2 {
            for j in 0..3 {
                tally[i][j] += row[i][j];
            }
        }
    }
    println!(
        "Exact common H rows, finite rows, matched readings P {:?} W {:?}",
        tally[0], tally[1]
    );
    drop(prices);
    // Disabled P sides have no radial row. Their direct zero, including
    // the case of an empty maximum, can be checked at the same joins.
    let sides = fs::read("wide.sides").unwrap();
    let inactive = jobs(EDGES, 8192, |range| {
        let mut res = [0usize; 3];
        for z in range {
            let k = z + 1;
            if i64_at(&sides, 2 * k) == i64::MAX {
                continue;
            }
            let [i, j, flag] = e.at(k);
            if l.selected[i] || l.selected[j] {
                continue;
            }
            for b in 0..2 {
                if flag & (2 >> b) != 0 {
                    continue;
                }
                let (at, sides, g, claim) = pair(c, l, e, k, b);
                if at.iter().any(|&u| names.enabled[u]) {
                    continue;
                }
                let (best, count) = test.maximum(at, sides, g, claim);
                let expected = if i64_at(&h, 2 * k + b) == INF {
                    None
                } else {
                    Some(0)
                };
                assert_eq!(best, expected, "omitted common H {k} {b}");
                res[0] += 1;
                res[1] += usize::from(best.is_some());
                res[2] += count;
            }
        }
        res
    });
    let mut cnt = [0usize; 3];
    for u in inactive {
        for j in 0..3 {
            cnt[j] += u[j];
        }
    }
    println!("Disabled P rows, finite, matching native readings {cnt:?}");
}

#[derive(Clone, Copy)]
struct Arm {
    to_high: Record,
    code: u32,
    slot: u32,
    chart: u8,
    side: u8,
    selected: bool,
    scalar: i64,
}

// The W products with an O do not have stored joint prices. Check the
// two authorized individual bounds against all native common readings.
// Group equal transported fourth records for the window test only.
pub fn unlisted(
    c: &Charts,
    l: &Low,
    e: &Edges,
    p: &Prices,
    book: &Book,
    fit: &windows::Windows,
    h: &readings::High,
) {
    for (k, &u) in h.record.iter().enumerate() {
        if u[2] != BL {
            continue;
        }
        let v = h.record[h.next[k]];
        for g in 0..96 {
            let mut ordered = [c.act(g, u), c.act(g, v)];
            if g >= 48 {
                ordered.reverse();
            }
            assert!(fit.fourth_turn(ordered[0], ordered[1]));
        }
    }
    let mut outside = HashSet::new();
    records::<28>("obs.bin", |_, r| {
        if u32_at(r, 0) == usize::from(b'W') && u32_at(r, 4) == 1 {
            outside.insert([
                u32_at(r, 1) as u32,
                u32_at(r, 2) as u32,
                u32_at(r, 3) as u32,
            ]);
        }
    });
    let test = Test { c, l, book };
    let mut list = vec![[Vec::new(), Vec::new()]; N];
    let mut n = 0usize;
    records::<16>("wide.sides", |k, row| {
        if k == 0 || i64_at(row, 0) == i64::MAX {
            return;
        }
        let [u, v, flag] = e.at(k);
        let g = flag / 8;
        for r in 0..2 {
            if r == 1 && u == v && g == c.inv[g] {
                continue;
            }
            let (middle, outer, f) = if r == 0 { (u, v, g) } else { (v, u, c.inv[g]) };
            for side in 0..2 {
                let i = if side == 0 { middle } else { l.prev[middle] };
                if !l.marked(i) {
                    continue;
                }
                let t = usize::from((side == 0) == (f < 48));
                let x = l.exposed(outer, t);
                assert_eq!(l.record[x][2 * t], BL);
                let to_high = exchange(c.act(f, l.record[x]));
                let signed = if t == 1 { 1 } else { -1 };
                let scalar = signed * p.exterior(l, x);
                if !l.selected[x] {
                    assert_eq!(scalar, 0);
                }
                list[i][side].push(Arm {
                    to_high,
                    code: (2 * k + r) as u32,
                    slot: x as u32,
                    chart: f as u8,
                    side: t as u8,
                    selected: l.selected[x],
                    scalar,
                });
                n += 1;
            }
        }
    });
    for row in &mut list {
        for side in row {
            side.sort_unstable_by_key(|a| a.to_high);
        }
    }
    let indices = (0..N).filter(|&i| l.marked(i)).collect::<Vec<_>>();
    let stats = jobs(indices.len(), 4, |batch| {
        let mut count = [0u64; 9];
        let mut top = 0u64;
        for z in batch {
            let i = indices[z];
            let [left, right] = &list[i];
            count[0] += (left.len() * right.len()) as u64;
            for first in left.chunk_by(|a, b| a.to_high == b.to_high) {
                for second in right.chunk_by(|a, b| a.to_high == b.to_high) {
                    if !fit.fourth_turn(second[0].to_high, first[0].to_high) {
                        continue;
                    }
                    for a in first {
                        for b in second {
                            top = top.max((a.scalar + b.scalar).unsigned_abs());
                            if l.selected[i] && a.selected && b.selected {
                                assert!(outside.contains(&[i as u32, a.code, b.code]));
                                count[1] += 1;
                                continue;
                            }
                            count[2] += 1;
                            let (u, v) = (a.slot as usize, b.slot as usize);
                            let (t, s) = (a.side as usize, b.side as usize);
                            let f = c.product[c.inv[a.chart as usize]][b.chart as usize];
                            let (actual, matches) = test.maximum([u, v], [t, s], f, None);
                            let mut project = |x: Arm, y: Arm| {
                                if !x.selected {
                                    return Some(0);
                                }
                                let at = &book.side[x.slot as usize][x.side as usize];
                                let obs = c.act(c.inv[x.chart as usize], y.to_high);
                                if let Some(g) = at.get(obs) {
                                    Some(g.ordinary)
                                } else {
                                    count[3] += 1;
                                    at.ordinary
                                }
                            };
                            let upper = project(*a, *b).zip(project(*b, *a)).map(|(x, y)| x + y);
                            if upper.is_none() {
                                count[4] += 1;
                            }
                            if let Some(value) = actual {
                                let sup = upper.expect("missing price for physical W");
                                assert!(value <= sup);
                                count[5] += 1;
                                count[6] += matches as u64;
                                count[7] += u64::from(value < sup);
                            }
                            if !a.selected && !b.selected {
                                count[8] += 1;
                            }
                        }
                    }
                }
            }
        }
        (count, top)
    });
    let mut totals = [0u64; 9];
    let mut peak = 0;
    for (counts, top) in stats {
        for j in 0..9 {
            totals[j] += counts[j];
        }
        peak = peak.max(top);
    }
    assert_eq!(totals[1], outside.len() as u64);
    println!(
        "All W arms {n} products {} selected exterior {} other exterior {} largest absolute scalar sum {peak}",
        totals[0], totals[1], totals[2]
    );
    println!(
        "Other W fallback uses {} absent bounds {} compatible H products {} readings {} strict bounds {} both ends O {}",
        totals[3], totals[4], totals[5], totals[6], totals[7], totals[8]
    );
}
