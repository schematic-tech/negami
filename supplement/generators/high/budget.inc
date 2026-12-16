type J = i128;
const BIG: J = 1 << 100;
const LIMIT: I = 32000010;
struct Prices {
    den: J,
    b: HashMap<u32, J>,
}
impl Prices {
    fn read(path: &str) -> Self {
        let mut it = BufReader::new(File::open(path).unwrap())
            .lines()
            .map(Result::unwrap);
        let den = it.next().unwrap().parse::<J>().unwrap();
        let mut b = HashMap::new();
        for l in it {
            let (id, v) = l.split_once(' ').unwrap();
            assert!(b.insert(id.parse().unwrap(), v.parse().unwrap()).is_none());
        }
        Self { den, b }
    }
    fn high(&self, i: u32) -> J {
        self.b.get(&i).copied().unwrap_or(0)
    }
    fn validate(&self, a: &Atlas, p: &Plan) {
        let mut set = std::collections::HashSet::new();
        for (&key, &id) in &p.u {
            let [i, j, g, b] = key;
            let sig = if g < 48 { 1 - b } else { b };
            let rev = [j, i, a.ch.inv[g as usize] as u32, sig];
            assert_eq!(p.u[&rev], id);
            set.insert(id);
        }
        for row in [&self.b] {
            for &k in row.keys() {
                let j = if k < NS {
                    k
                } else if (210000000..220000000).contains(&k) {
                    let v = (k - 210000000) / 2;
                    let t = if k % 2 == 0 {
                        a.slots[v as usize].prev
                    } else {
                        v
                    };
                    assert!(a.slots[t as usize].e[2] != BL);
                    v
                } else if k < 400000000 {
                    assert!(set.contains(&k), "bad issued {k}");
                    continue;
                } else {
                    continue;
                };
                assert!(a.slots_on[j as usize]);
            }
        }
        let mut side = vec![0; 2 * NS as usize];
        for (j, v) in side.iter_mut().enumerate() {
            *v = 0.max(2 * self.high(210000000 + j as u32));
        }
        for (&[i, _, _, b], &id) in &p.u {
            let s = a.slots[i as usize];
            let k = if b == 1 { 2 * s.next } else { 2 * s.prev + 1 } as usize;
            side[k] = side[k].max(self.high(id));
        }
        let mut mx = (0, 0);
        for (j, d) in side.chunks_exact(2).enumerate() {
            let s = 2 * self.high(j as u32) + d[0] + d[1];
            mx = mx.max((s, j));
        }
        println!(
            "high doubled slot maximum {mx:?} cap {}",
            2 * J::from(LIMIT) * self.den
        );
        assert!(mx.0 <= 2 * J::from(LIMIT) * self.den);
    }
}

use std::sync::atomic::{AtomicI32, AtomicUsize, Ordering::Relaxed};
const Z0: usize = 58_000_000;
const SZ: usize = Z0 + 2 * NS as usize;
const CAP: I = 8500000;
const NONE: usize = usize::MAX;
// Fix one state at the least populated slot. Forward and backward
// maxima give the worst bill containing each individual transition.
// Split its remaining budget among all turns that can issue a grant.
fn reserve(ts: &[Stage], c: &Test, p: &Prices, table: &[AtomicI32], restore: &[bool]) -> (J, u64) {
    let n = ts.len();
    let nt = ts.iter().filter(|s| !s.issue.is_empty()).count() as J;
    let root = (0..n).min_by_key(|&i| ts[i].l.len()).unwrap();
    let mut best = -BIG;
    let mut count = 0;
    let width = ts[root].l.len();
    let tax = ts
        .iter()
        .enumerate()
        .map(|(i, t)| {
            t.owned
                .iter()
                .enumerate()
                .map(|(j, &m)| {
                    if j == 0 {
                        p.den
                            * J::from(CREDIT)
                            * (J::from(c.pays[i]) - J::from(RECIPIENTS.contains(&(c.id, i))))
                    } else {
                        p.den * J::from(TARGET) + if m == 0 { 0 } else { p.high(m - 1) }
                    }
                })
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let fares = ts
        .iter()
        .map(|t| {
            let mut v = vec![];
            for &(i, j, k) in &t.s {
                v.push(p.den * J::from(k) + t.extra.get(&(i, j)).map_or(0, |&q| p.high(q)));
            }
            for &(i, j, k, u) in &t.over {
                let dq = t.trade.get(&(i, j)).map_or(0, |&q| {
                    p.high(q & 0x7fffffff) * if q >= 1u32 << 31 { -1 } else { 1 }
                });
                v.push(p.high(u) + dq + p.den * J::from(k));
            }
            v
        })
        .collect::<Vec<_>>();
    let mut charge = vec![];
    for t in ts {
        charge.push(vec![-BIG; t.issue.len()]);
    }
    let budget = (c.budget - J::from(TARGET) as I * U) as J * p.den;
    for initial in 0..width {
        let mut pre = vec![vec![-BIG; width]];
        pre[0][initial] = 0;
        for h in 0..n {
            let i = (root + h) % n;
            let t = &ts[i];
            let dp = &pre[h];
            let mut next = vec![-BIG; t.r.len()];
            if t.mark {
                let m = (1..dp.len())
                    .map(|j| dp[j] + tax[i][j] + J::from(t.l[j] + 547) * p.den)
                    .max()
                    .unwrap_or(-BIG);
                for (j, y) in next.iter_mut().enumerate().skip(1) {
                    *y = m + p.den * J::from(t.r[j]);
                }
            }
            for (k, (l, r, _)) in
                t.s.iter()
                    .copied()
                    .chain(t.over.iter().map(|v| (v.0, v.1, v.2)))
                    .enumerate()
            {
                let z = dp[l] + tax[i][l] + fares[i][k];
                next[r] = next[r].max(z);
            }
            pre.push(next);
        }
        best = best.max(pre[n][initial]);
        let mut rev = vec![-BIG; width];
        rev[initial] = 0;
        for h in (0..n).rev() {
            let i = (root + h) % n;
            let t = &ts[i];
            let mut prev = vec![-BIG; t.l.len()];
            if t.mark {
                let m = (1..rev.len())
                    .map(|j| rev[j] + J::from(t.r[j] + 547) * p.den)
                    .max()
                    .unwrap_or(-BIG);
                for (j, y) in prev.iter_mut().enumerate().skip(1) {
                    *y = m + p.den * J::from(t.l[j]) + tax[i][j];
                }
            }
            for (k, (l, r, _)) in
                t.s.iter()
                    .copied()
                    .chain(t.over.iter().map(|v| (v.0, v.1, v.2)))
                    .enumerate()
            {
                let z = rev[r] + fares[i][k] + tax[i][l];
                prev[l] = prev[l].max(z);
                if !t.issue.is_empty() && t.issue[k] != NONE {
                    let joint = pre[h][l] + z;
                    charge[i][k] = charge[i][k].max(joint);
                }
            }
            rev = prev;
        }
        if pre[n][initial] > -BIG / 2 {
            assert_eq!(pre[n][initial], rev[initial]);
        }
    }
    let margin = budget - best * J::from(U);
    assert!(margin >= 0, "{} {margin}", c.id);
    if nt == 0 || margin >= J::from(CAP) * nt * p.den * J::from(U) {
        return (margin, 0);
    }
    for (i, t) in ts.iter().enumerate() {
        for (k, &id) in t.issue.iter().enumerate() {
            let score = charge[i][k];
            if id == NONE || !restore[id] || score < -BIG / 2 {
                continue;
            }
            assert!(score <= best);
            let value = ((budget - J::from(U) * score) / (nt * p.den * J::from(U)))
                .min(J::from(CAP)) as i32;
            table[id].fetch_min(value, Relaxed);
            count += 1;
        }
    }
    (margin, count)
}
