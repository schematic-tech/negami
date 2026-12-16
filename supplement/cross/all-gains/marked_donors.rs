// Reassemble the marked donor corrections from the two column files.
// Availability of those columns follows from the donor verification.
const NMARK: usize = 6908629;
const NOBS: usize = 29290023;
const OPP: V = 2060000;
const QG: V = 547;
fn rounded(x: V) -> V {
    QG + (x.max(0) + 1) / 2
}
#[derive(Debug, Copy, Clone)]
struct PairSide {
    k: usize,
    bit: usize,
    turns: [usize; 2],
    radial: [usize; 2],
    g: usize,
    hot: [usize; 2],
    y: V,
    fixed: bool,
}
impl PairSide {
    fn new(l: &Low, raw: usize) -> Self {
        let k = raw / 2;
        let bit = raw % 2;
        let [i, j, h] = l.raw(k);
        let g = h / 8;
        let b = [bit, bit ^ usize::from(g < 48)];
        let ends = [i, j];
        let turns = arr(|t| l.at_turn(ends[t], b[t]));
        let radial = arr(|t| 2 * l.exposed(ends[t], b[t]) + b[t]);
        let hot = turns.map(|id| usize::from(l.tag(id) >= 0));
        let y = l.turn[turns[0]] + l.turn[turns[1]] + l.xd(k, bit);
        assert!(turns.iter().all(|&t| l.marked(t)) && y <= 18199429);
        Self {
            k,
            bit,
            turns,
            radial,
            g,
            hot,
            y,
            fixed: h & 4 != 0,
        }
    }
    // The two known non-low-facing records are the exchanged exposures
    // with the second chart transported into the first frame.
    fn query(self, o: &Geo, l: &Low) -> Request {
        let [i, _, _] = l.raw(self.k);
        let [p, r] = self.radial;
        let left = l.e(p / 2);
        let right = o.act(self.g, l.e(r / 2));
        let mut bits = self.hot;
        let frame = if self.bit == 0 {
            [x(l.e(i)), left, x(right)]
        } else {
            bits.reverse();
            [l.e(i), right, x(left)]
        };
        Request { frame, bits }
    }
}
struct MarkedDonors {
    single: Vec<V>,
    q2: Vec<u8>,
}
impl MarkedDonors {
    fn new(s: &Search, index: &Marks) -> Self {
        let l = s.low;
        let d = s.d;
        let he = binary(d, "q139.he", 8 * LOW);
        let hh = binary(d, "q139.hh", 8 * NMARK);
        let change = binary(d, "q139.bin", 16 * NMARK);
        let q2 = binary(d, "q2expanded.bin", 20 * NMARK);
        let mut basic = vec![0; 2 * LOW];
        let mut pair = vec![false; 2 * LOW];
        for i in 0..LOW {
            if l.marked(i) {
                for id in [2 * i + 1, 2 * l.next(i)] {
                    basic[id] = (rounded(l.turn[i]) - OPP).max(0);
                }
            }
        }
        let mut need = basic.clone();
        let mut size = 0;
        for k in 1..=RAW {
            if !l.valid(k) {
                continue;
            }
            let [_, _, f] = l.raw(k);
            for bit in 0..2 {
                if f & (2 >> bit) == 0 {
                    continue;
                }
                let code = 2 * k + bit;
                assert_eq!(u32_at(&q2, 5 * size), code);
                let t = PairSide::new(l, code);
                for i in t.radial {
                    need[i] = need[i].max(rounded(t.y).min(9100000));
                    pair[i] = true;
                }
                size += 1;
            }
        }
        assert_eq!(size, NMARK);
        let mixed = |k: usize| need[k].min(i32_at(&he, k));
        let hazard = l
            .slots
            .iter()
            .map(|s| index.hazard.contains(&s.key))
            .collect::<Vec<_>>();
        assert_eq!(hazard.iter().filter(|&&a| a).count(), 28121);
        let mut counts = [0usize; 4];
        for i in 0..NMARK {
            let code = u32_at(&q2, 5 * i);
            let a = PairSide::new(l, code);
            let p = a.radial;
            let mut v = [i32_at(&hh, 2 * i), i32_at(&hh, 2 * i + 1)];
            if p[0] == p[1] {
                counts[0] += 1;
                let shared = v[0].min(v[1]);
                counts[1] += usize::from(
                    v[0].min(need[p[0]]) + v[1].min(need[p[0]]) > 2 * shared.min(need[p[0]]),
                );
                v = [shared; 2];
            }
            let mut improved = false;
            for (z, &j) in v.iter_mut().zip(&p) {
                *z = (*z).min(need[j]);
                if a.fixed {
                    let safe = if hazard[j / 2] { basic[j] } else { need[j] };
                    improved |= safe > *z;
                    *z = (*z).max(safe);
                }
                assert!(*z >= rounded(a.y).min(9100000));
            }
            counts[2] += usize::from(improved);
            counts[3] += usize::from(a.fixed);
            let expected = [v[0] + v[1] - QG - a.y.max(0), mixed(p[1]), mixed(p[0])];
            assert_eq!(u32_at(&change, 4 * i), code);
            for j in 0..3 {
                assert!(expected[j] >= 0);
                assert_eq!(i32_at(&change, 4 * i + j + 1), expected[j], "q139 {code}");
            }
        }
        let mut single = vec![0; 2 * LOW];
        for i in 0..LOW {
            let z = rounded(l.turn[i]);
            for j in [2 * i + 1, 2 * l.next(i)] {
                single[j] = if pair[j] { z.max(OPP + mixed(j)) } else { z };
            }
        }
        println!(
            "q139 compared {size}, coincident, pooled reductions, strengthened, fixed {counts:?}"
        );
        Self { q2, single }
    }
}
