// A single long-side amount a_s covers both default and correction costs.
// Stored values here are twice the common scale to represent half-splits.
use super::*;
pub fn verify(d: &Data) {
    let mut a = vec![None; 2 * N];
    for (i, slot) in d.low.iter().enumerate() {
        if !slot.marked() {
            continue;
        }
        for s in [End { slot: i, after: true }, End { slot: slot.next, after: false }] {
            let ext = d.signed_e(s) + d.book.angle(s, [0; 3]) - d.direct(s, true);
            let high = d.low[s.slot].high[s.after as usize].map(|x| x - d.direct(s, false));
            let bound = 2 * high.map_or(ext, |h| h.max(ext));
            assert_eq!(a[s.side()].replace(bound), None);
        }
    }
    for (k, e) in d.edges.iter().enumerate().skip(1) {
        if !e.eligible {
            continue;
        }
        for after in [true, false] {
            let s = End { slot: e.u as usize, after };
            let t = End { slot: e.v as usize, after: after ^ e.direct() };
            if !d.low[s.turn(&d.low)].marked() {
                continue;
            }
            let fee = s.sign() * (e.old as i128 * PPB + d.p[k]);
            // Add q_s-q_t at one end, q_t-q_s at the other. They cancel
            // identically even if a repeated slot forces both addresses equal.
            for (u, v) in [(s, t), (t, s)] {
                let item = a[u.side()].as_mut().unwrap();
                *item = (*item).max(fee + d.q(u) - d.q(v));
            }
        }
    }
    let mut peak = (i128::MIN, 0usize);
    for (i, l) in d.low.iter().enumerate() {
        if !l.marked() {
            continue;
        }
        let twice = 2 * (PPB * l.x + l.y) + a[2 * i + 1].unwrap() + a[2 * l.next].unwrap();
        peak = peak.max((twice, i));
    }
    let slope = (peak.0 + 2 * PPB - 1).div_euclid(2 * PPB);
    assert!(0 < slope && slope < 86_057_632);
    println!("Joint long bound {}/{} at turn {} ceiling {slope} ppb", peak.0, 2 * PPB, peak.1);
}
