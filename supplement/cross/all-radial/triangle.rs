//! Triangular singleton bounds in one low frame. Reconstruct the signed
//! maximum directly, including the passive bound if both
//! H levels are disabled.
use super::*;
use ledger::{Sides, T};
use observations::Catalog;
use readings::{Book, High, Sight};
use windows::Windows;

struct Test<'a> {
    charts: &'a Charts,
    low: &'a Low,
    high: &'a High,
    fit: &'a Windows,
    book: &'a Book,
    sides: Sides,
    low_alpha: Vec<i64>,
    high_alpha: Vec<i64>,
}
#[derive(Clone, Copy)]
struct Choice {
    flank: Record,
    tag: i32,
    amount: i128,
    full: u64,
    readings: u64,
}
#[derive(Clone, Copy, Default)]
struct Counts {
    turns: u64,
    found: u64,
    raw: u64,
    combinations: u64,
    grouped: u64,
    compressed: u64,
    admitted: u64,
    surviving: u64,
}
impl Counts {
    fn add(&mut self, x: Self) {
        self.turns += x.turns;
        self.found += x.found;
        self.raw += x.raw;
        self.combinations += x.combinations;
        self.grouped += x.grouped;
        self.compressed += x.compressed;
        self.admitted += x.admitted;
        self.surviving += x.surviving;
    }
    fn report(&self, name: &str) {
        println!(
            "HH {name} turns {} finite {} literal high ends {}",
            self.turns, self.found, self.raw
        );
        println!(
            "HH {name} joins literal {} grouped {} compressed {} admitted groups {} surviving literal joins {}",
            self.combinations, self.grouped, self.compressed, self.admitted, self.surviving
        );
    }
}
impl Test<'_> {
    // For an observed high turn retain its two exterior flanks, its tag
    // and the best price attainable with those data.
    fn choices(&self, i: usize, first: bool, w: Record, sights: &[Sight]) -> Vec<Choice> {
        let c = self.charts;
        let h = self.high;
        let l = self.low;
        let j = l.next[i];
        let u = exchange(l.record[i]);
        let v = l.record[j];
        let cap = 103 + (l.x[i].max(0) + 1) / 2;
        let id = if first { 2 * i + 1 } else { 2 * j };
        let mut rows = Vec::with_capacity(sights.len());
        for &p in sights {
            let pos = p.position();
            let g = p.chart();
            let mut flanks = [h.record[h.prev[pos]], h.record[h.next[h.next[pos]]]];
            let mut middle = [h.record[pos], h.record[h.next[pos]]];
            if g >= 48 {
                flanks.reverse();
                middle.reverse();
            }
            let [left, right] = flanks.map(|r| c.act(g, r));
            let [a, b] = middle.map(|r| c.act(g, r));
            assert_eq!([exchange(a), b], if first { [w, u] } else { [v, w] });
            let grant = self.book.grant(b'I', id, p.name);
            let amount = i128::from(p.value - grant) * FEE
                + 12 * i128::from(self.high_alpha[pos]) * LEDGER
                - i128::from(cap.min(h.cap[pos])) * SCALE;
            rows.push(((left, right, h.tag[pos]), amount));
        }
        rows.sort_unstable_by_key(|row| row.0);
        let mut partial = vec![];
        for same in rows.chunk_by(|a, b| a.0 == b.0) {
            let (left, right, tag) = same[0].0;
            let best = same.iter().map(|x| x.1).max().unwrap();
            // These radial edges have already passed both windows on
            // construction of the individual presentation lists.
            let twice = if first {
                self.sides
                    .twice(c, [u, v, w, l.record[l.prev[i]], right], l.tag[i], tag)
            } else {
                self.sides
                    .twice(c, [v, w, u, left, l.record[l.next[j]]], tag, l.tag[i])
            };
            let flank = if first { left } else { right };
            partial.push(Choice {
                flank,
                tag,
                amount: best + 6 * i128::from(twice) * LEDGER,
                full: 1,
                readings: same.len() as u64,
            });
        }
        // The only remaining join is on the high-high contact. After
        // accounting for the radial payments the other flank is irrelevant.
        partial.sort_unstable_by_key(|x| (x.flank, x.tag));
        let mut out = 0;
        for pos in 0..partial.len() {
            let row = partial[pos];
            if out > 0 && partial[out - 1].flank == row.flank && partial[out - 1].tag == row.tag {
                let dst = &mut partial[out - 1];
                dst.readings += row.readings;
                dst.full += 1;
                dst.amount = dst.amount.max(row.amount);
            } else {
                partial[out] = row;
                out += 1;
            }
        }
        partial.truncate(out);
        partial
    }

    fn value(&self, i: usize, cnt: &mut Counts) -> Option<i128> {
        let l = self.low;
        let j = l.next[i];
        let (u, v) = (exchange(l.record[i]), l.record[j]);
        let x = &self.book.side[i][1];
        let y = &self.book.side[j][0];
        cnt.turns += 1;
        cnt.raw += (x.len() + y.len()) as u64;
        let start = i128::from(l.x[i]) * SCALE + 12 * i128::from(self.low_alpha[i] - T) * LEDGER;
        let mut best = None;
        for a in &x.groups {
            let w = exchange(a.record);
            let Some(b) = y.get(w) else { continue };
            assert!(self.fit.face(u, v, w));
            let first = self.choices(i, true, w, x.read(a));
            let second = self.choices(i, false, w, y.read(b));
            for q in &first {
                for r in &second {
                    cnt.compressed += 1;
                    cnt.grouped += q.full * r.full;
                    cnt.combinations += q.readings * r.readings;
                    if !self.fit.face(exchange(w), r.flank, exchange(q.flank)) {
                        continue;
                    }
                    cnt.admitted += q.full * r.full;
                    cnt.surviving += q.readings * r.readings;
                    let twice =
                        self.sides
                            .twice(self.charts, [w, u, v, q.flank, r.flank], q.tag, r.tag);
                    let total = start + q.amount + r.amount + 6 * i128::from(twice) * LEDGER;
                    update(&mut best, total);
                }
            }
        }
        cnt.found += u64::from(best.is_some());
        best
    }
}
pub fn check(c: &Charts, l: &Low, h: &High, fit: &Windows, book: &Book, names: &Catalog) {
    let (sides, low_alpha, high_alpha) = ledger::read(c, l, h, fit);
    let test = Test {
        charts: c,
        low: l,
        high: h,
        fit,
        book,
        sides,
        low_alpha,
        high_alpha,
    };
    let mut stored = vec![None; N];
    records::<32>("radial.hh", |_, row| {
        let ([letter, i, m, r], v) = binary_row(row);
        assert_eq!((letter, m, r), (usize::from(b'I'), 0, 0));
        assert!(stored[i].replace(v).is_none());
    });
    let old = fs::read("valHHfull.bin").unwrap();
    assert_eq!(old.len(), 8 * N);
    let parts = jobs(N, 128, |range| {
        let mut trace = [Counts::default(); 2];
        for i in range {
            if l.marked(i) {
                assert!(stored[i].is_none());
                continue;
            }
            let enabled = names.enabled[i] || names.enabled[l.next[i]];
            let best = test.value(i, &mut trace[usize::from(enabled)]);
            let v = i128::from(i64_at(&old, i));
            assert_eq!(
                best.is_none(),
                v == i128::from(INF) - U * i128::from(l.x[i]),
                "HH exclusion at turn {i}"
            );
            if enabled {
                assert_eq!(
                    stored[i],
                    Some(best.unwrap_or(VOID)),
                    "enabled HH at turn {i}"
                );
            } else {
                assert!(stored[i].is_none() && !l.selected[i]);
                if let Some(value) = best {
                    assert_eq!(value, -v * LEDGER, "passive HH at turn {i}");
                    let fallback = (103 + i128::from((-l.x[i]).max(0))) * SCALE;
                    assert!(value <= -fallback);
                } else {
                    assert_eq!(
                        v,
                        i128::from(INF) - U * i128::from(l.x[i]),
                        "empty passive turn {i}"
                    );
                }
            }
        }
        trace
    });
    let mut out = [Counts::default(); 2];
    for part in parts {
        for t in 0..2 {
            out[t].add(part[t]);
        }
    }
    out[0].report("passive");
    out[1].report("enabled");
}
