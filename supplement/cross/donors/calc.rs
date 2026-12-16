use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
const G: I = 2200000;
const BON: I = 1300000;
const INF: i128 = i128::MIN;
const METRICS: [&str; 20] = [
    "P triangles admitted",
    "P triangles with specified prices",
    "matched conditional table entries",
    "positive conditional claims",
    "matched trade entries",
    "strictly negative trade entries",
    "W common middle joins",
    "specified W joins",
    "W joins with negative duty",
    "unspecified selected W joins checked against wall.rules",
    "distinguished marked spokes with an extension",
    "ordinary marked spokes tested for a lower amount after no match",
    "P triangles with negative base payment",
    "P triangles at the lower truncation",
    "P triangles reusing a low radial slot number",
    "H199323 turn 4 reduction conditions",
    "H199323 same-row opposite matches",
    "other high turns with possible increase",
    "declarations checked by literal cyclic enumeration",
    "specified W joins paying less than A0 before maximization",
];
struct Step {
    direct: Vec<I>,
    qq: Vec<I>,
    // [current, following, scheduled payment at current turn]
    arcs: Vec<(usize, usize, I)>,
    // extra possible joint choice separable in the two low slots
    combined: Option<[Vec<I>; 2]>,
}
fn reverse(st: &[Step]) -> (i128, usize) {
    let root = (0..st.len()).min_by_key(|&j| st[j].direct.len()).unwrap();
    reverse_at(st, root)
}
fn reverse_at(st: &[Step], root: usize) -> (i128, usize) {
    let n = st.len();
    // At state y store whether its *following* slot is non-low. Choosing
    // the preceding slot x now determines the compensation due at y.
    // If a fixed start has zero compensation the initial bit is immaterial.
    let w = st[root].direct.len();
    let mut result = INF;
    for init in 0..w {
        let start_comp = st[root].qq[init] > 0;
        for follows in 0..=usize::from(start_comp) {
            let mut next = vec![[INF; 2]; w];
            next[init][follows] = 0;
            for z in 0..n {
                let j = (root + n - 1 - z) % n;
                let s = &st[j];
                let t = &st[(j + 1) % n];
                let mut ans = vec![[INF; 2]; s.direct.len()];
                if let Some([l, r]) = &s.combined {
                    let mut high = INF;
                    for (i, &a) in r.iter().enumerate() {
                        let v = next[i + 1][0].max(next[i + 1][1]);
                        if v != INF {
                            high = high.max(v + a as i128);
                        }
                    }
                    if high != INF {
                        for (i, &a) in l.iter().enumerate() {
                            ans[i + 1][0] = high + a as i128;
                        }
                    }
                }
                for &(x, y, fee) in &s.arcs {
                    let [a, b] = next[y];
                    let k = a.max(if x == 0 && b != INF {
                        b + t.qq[y] as i128
                    } else {
                        b
                    });
                    if k != INF {
                        let v = &mut ans[x][usize::from(y == 0)];
                        *v = (*v).max(k + fee as i128);
                    }
                }
                for (states, &direct) in ans.iter_mut().zip(&s.direct) {
                    for z in states {
                        if *z != INF {
                            *z += direct as i128;
                            assert!(z.abs() < (1i128 << 96));
                        }
                    }
                }
                next = ans;
            }
            result = result.max(next[init][follows]);
            if !start_comp {
                result = result.max(next[init][1]);
            }
        }
    }
    assert_ne!(result, INF);
    (result, w)
}
fn brute(st: &[Step]) -> Option<i128> {
    let n = st.len();
    let size = st
        .iter()
        .fold(1usize, |prod, t| prod.saturating_mul(t.direct.len()));
    if size > 512 {
        return None;
    }
    let mut full = vec![];
    for j in 0..n {
        let left = st[j].direct.len();
        let right = st[(j + 1) % n].direct.len();
        let mut costs = vec![vec![I::MIN; right]; left];
        if let Some([a, b]) = &st[j].combined {
            for (i, &x) in a.iter().enumerate() {
                for (k, &y) in b.iter().enumerate() {
                    costs[i + 1][k + 1] = x + y;
                }
            }
        }
        for &(x, y, v) in &st[j].arcs {
            costs[x][y] = costs[x][y].max(v);
        }
        full.push(costs);
    }
    let mut max = INF;
    let mut word = vec![0usize; n];
    'words: for mut code in 0..size {
        for i in 0..n {
            word[i] = code % st[i].direct.len();
            code /= st[i].direct.len();
        }
        let mut sum = 0i128;
        for i in 0..n {
            let x = word[i];
            let y = word[(i + 1) % n];
            let z = word[(i + n - 1) % n];
            if full[i][x][y] == I::MIN {
                continue 'words;
            }
            sum += i128::from(full[i][x][y]) + i128::from(st[i].direct[x]);
            if z == 0 && y == 0 {
                sum += i128::from(st[i].qq[x]);
            }
        }
        max = max.max(sum);
    }
    Some(max)
}
// Test the start/finish bit even when the minimum-width layer is elsewhere.
// For every positive entry, retain that state, and at most one low choice
// at each other slot. Enumerate the restricted words and also rerun the
// reverse recurrence starting exactly on the compensation-bearing layer.
fn test_compensations(st: &[Step]) -> usize {
    let n = st.len();
    let mut tested = 0;
    for (pivot, slot) in st.iter().enumerate() {
        for (chosen, &pay) in slot.qq.iter().enumerate() {
            if pay == 0 {
                continue;
            }
            assert!(chosen > 0);
            let picks = st
                .iter()
                .enumerate()
                .map(|(i, s)| {
                    let m = s.direct.len() - 1;
                    if i == pivot {
                        chosen
                    } else if m == 0 {
                        0
                    } else {
                        1 + (i + chosen) % m
                    }
                })
                .collect::<Vec<_>>();
            let reduced = st
                .iter()
                .enumerate()
                .map(|(i, s)| {
                    let l = picks[i];
                    let r = picks[(i + 1) % n];
                    let select = |v: &[I]| if l == 0 { vec![v[0]] } else { vec![v[0], v[l]] };
                    let arcs = s
                        .arcs
                        .iter()
                        .filter_map(|&(a, b, x)| {
                            ((a == 0 || a == l) && (b == 0 || b == r)).then_some((
                                usize::from(a > 0),
                                usize::from(b > 0),
                                x,
                            ))
                        })
                        .collect();
                    let combined = if l == 0 || r == 0 {
                        None
                    } else {
                        s.combined
                            .as_ref()
                            .map(|[a, b]| [vec![a[l - 1]], vec![b[r - 1]]])
                    };
                    Step {
                        direct: select(&s.direct),
                        qq: select(&s.qq),
                        arcs,
                        combined,
                    }
                })
                .collect::<Vec<_>>();
            assert_eq!(reduced[pivot].qq[1], pay);
            assert_eq!(reverse_at(&reduced, pivot).0, brute(&reduced).unwrap());
            tested += 1;
        }
    }
    tested
}
#[derive(Clone, Copy)]
struct View {
    u: usize,
    g: usize,
    s: usize,
    x: I,
    t: I,
    gr: I,
    names: Names,
}
impl View {
    fn new(d: &Data, cond: &Conditions, h: usize, j: usize, r: Spoke, right: bool) -> Self {
        let (u, g) = (r.u as usize, r.g as usize);
        let aft = right ^ (g >= 48);
        let s = 2 * u + usize::from(aft);
        let x = d.l[Data::corner(&d.l, s)].x;
        let t = if aft { r.a } else { r.b };
        let names = cond.names(d, h, j, u, g);
        Self {
            u,
            g,
            s,
            x,
            t,
            gr: r.grant,
            names,
        }
    }
    fn exit(&self, d: &Data) -> Rec {
        let l = d.l[self.u];
        let index = if self.s % 2 == 0 { l.pre } else { l.nex };
        d.c.act(d.c.inv[self.g], exchange(d.l[index].r))
    }
    fn cost(&self) -> I {
        self.gr - 2 * self.t
    }
}
#[derive(Clone, Copy)]
struct Tail {
    slot: usize,
    k: u32,
    e: P4,
    prev: u32,
}
struct Worker {
    bank: Vec<u32>,                       // by low slot/turn then chart
    cache: HashMap<(usize, u32), (I, I)>, // maxima by side and neighbour
    counts: [u64; METRICS.len()],
}
struct Audit<'a> {
    d: &'a Data,
    m: &'a MarkSet,
    p: &'a Claims,
    cond: &'a Conditions,
    spokes: &'a [Vec<Spoke>],
    maxd: Vec<I>,
    he: Vec<I>,
    shift_last: HashSet<Rec>,
}
impl Audit<'_> {
    // Check the actual e_s, M_s and every admissible h_s against the expense
    // tested at this spoke. A cached pair retains both maxima independently.
    // The same set of opposite high turns works in the low frame for all
    // high rows with the same observed guard record.
    fn cap(&self, worker: &mut Worker, v: View, hslot: Slot, price: I, sharp: bool) -> I {
        let s = v.s;
        let min = Q + jl(v.x);
        if self.p.q[s].is_empty() {
            assert_eq!(self.p.mi[s], min);
            return min;
        }
        let need = self.he[s];
        let upper = (price + K).min(min.max(K + self.maxd[s]));
        let required = self.p.mi[s];
        assert_eq!(required, min.max(K + self.p.es[s]));
        if !sharp && need >= CAP {
            assert!(required.max(K + self.p.ms[s]) <= upper);
            return upper;
        }
        let guard = self.m.id(self.d.c.act(v.g, exchange(hslot.r)));
        let (passed, claimed) = *worker.cache.entry((s, guard)).or_insert_with(|| {
            let mut best = 0;
            let mut used = 0;
            if guard != u32::MAX {
                for e in &self.p.q[s] {
                    if e.outward != u32::MAX
                        && (self.m.known(e.outward, guard) || self.m.known(guard, e.outward))
                    {
                        best = best.max(Q + jl(e.y as I));
                        used = used.max(e.hh as I);
                    }
                }
            }
            (best, used)
        });
        let actual = required.max(K + claimed);
        let tested = if sharp {
            worker.counts[10] += 1;
            min.max(K + passed).min(price + K)
        } else if passed == 0 {
            worker.counts[11] += 1;
            upper.min(min.max(K + need))
        } else {
            upper
        };
        if actual > tested {
            panic!(
                "overspend s={s} guard={guard} high {} sharp {sharp} HH {claimed} demand {actual} paid {tested}",
                hslot.who
            );
        }
        tested
    }
    fn bump(
        &self,
        w: &mut Worker,
        h: usize,
        k: usize,
        u: usize,
        g: usize,
        v: usize,
        f: usize,
        required: I,
    ) -> I {
        let paid = if self.cond.turns.contains(&(h, k)) {
            if let Some(&p) = self.d.arm.get(&[h, k, u, g, v, f]) {
                w.counts[2] += 1;
                p
            } else {
                0
            }
        } else {
            0
        };
        assert!(
            paid >= required,
            "missing conditional H{h} turn{k} {u},{g} {v},{f} due {required} paid {paid}"
        );
        if required > 0 {
            w.counts[3] += 1;
        }
        paid
    }
    fn single(&self, w: &mut Worker, h: usize, k: usize, price: I, side: usize, v: View) -> I {
        let d = self.d;
        let c = d.l[v.u];
        let mut sum = (T + jl(v.x)).min(price) * D;
        let extra = if d.req_i.contains(&v.s) {
            d.duty(600000000 + v.s)
        } else if c.core {
            d.duty(210000000 + v.s)
        } else {
            0
        };
        let array = if !c.core && (c.sel || d.req_i.contains(&v.s)) {
            d.om(58000000 + v.s) * D
        } else {
            0
        };
        if !c.sel {
            assert!(extra + array >= 0);
        }
        sum += extra + array;
        if self.cond.trade.contains(&(h, k)) {
            if let Some(&y) = d.trade.get(&[h, k, side, v.u, d.c.inv[v.g]]) {
                assert!(d.req_i.contains(&v.s));
                sum += y;
                w.counts[4] += 1;
                w.counts[5] += u64::from(y < 0);
            }
        }
        let due = self.cond.due(v.names, false, v.s);
        let [u, g, t, f] = if side == 0 {
            [v.u, v.g, L, 0]
        } else {
            [L, 0, v.u, v.g]
        };
        sum + self.bump(w, h, k, u, g, t, f, due)
    }
    fn triangle(
        &self,
        w: &mut Worker,
        h: usize,
        k: usize,
        price: I,
        l: &[View],
        r: &[View],
        s: &mut Step,
    ) {
        let d = self.d;
        if l.is_empty() || r.is_empty() {
            return;
        }
        // From an oriented exposure s at the first low, match the exposure at the
        // second low in the chart composed through the internal low-low side.
        for (b, z) in r.iter().enumerate() {
            let key = 96 * z.u + z.g;
            assert_eq!(w.bank[key], 0);
            w.bank[key] = (b + 1) as u32;
        }
        for (a, x) in l.iter().enumerate() {
            for e in &self.p.p[x.s] {
                let g = d.c.mul[e.left_to_right as usize][x.g];
                let b = w.bank[96 * (e.other_s as usize / 2) + g];
                if b == 0 {
                    continue;
                }
                let y = r[b as usize - 1];
                assert_eq!((y.s, y.g), (e.other_s as usize, g));
                let rho = -(x.t + y.t + e.low_side);
                assert!(rho >= 0);
                let key = e.rawside as usize;
                let low = e.y as I;
                let def = e.y0 as I;
                let min = i64at(&d.minp, key);
                assert!(
                    min <= rho,
                    "min greater than actual, raw {key} H{h}:{k}, min {min} actual {rho}"
                );
                let raw = T + low;
                assert!(
                    price * U + rho >= raw * U,
                    "high cap fails on {key} H{h}:{k}"
                );
                let cost = if e.floor != i32::MIN {
                    w.counts[1] += 1;
                    raw.max(e.floor as I) - rho / U
                } else {
                    price.min(raw - rho / U).max(-30000000)
                };
                let need = (T + low - def)
                    .checked_mul(U)
                    .unwrap()
                    .max(min - (30000000 + def) * U);
                assert!(cost * U + rho - def * U >= need);
                let due = self
                    .cond
                    .due(x.names, true, key)
                    .max(self.cond.due(y.names, true, key));
                let add = self.bump(w, h, k, x.u, x.g, y.u, y.g, due);
                let amount = cost * D + e.grant + add;
                s.arcs.push((a + 1, b as usize, amount));
                w.counts[0] += 1;
                w.counts[12] += u64::from(cost < 0);
                w.counts[13] += u64::from(cost == -30000000);
                w.counts[14] += u64::from(x.u == y.u);
            }
        }
        for y in r {
            w.bank[96 * y.u + y.g] = 0;
        }
    }
    fn square(
        &self,
        w: &mut Worker,
        h: usize,
        k: usize,
        price: I,
        l: &[View],
        r: &[View],
        s: &mut Step,
    ) {
        if l.is_empty() || r.is_empty() {
            return;
        }
        let d = self.d;
        let m = self.m;
        // When the high order is left then right, the opposite high must
        // see the exchanged records from right then left. A turn on the same
        // special row blocks a reduction, even if another row also matches.
        if h == H0 {
            for (i, x) in l.iter().enumerate() {
                let l_rec = x.exit(d);
                for (j, y) in r.iter().enumerate() {
                    let pair = [y.exit(d), l_rec];
                    let [a, b] = pair.map(|v| m.id(v));
                    let mut needed = Q;
                    if m.known(a, b) {
                        let reduction = k == 4 && !m.home.contains(&pair);
                        needed += (jl(x.x) + jl(y.x) - if reduction { BON } else { 0 }).max(0);
                        w.counts[15] += u64::from(reduction);
                        w.counts[16] += u64::from(m.home.contains(&pair));
                    }
                    assert!(needed <= price);
                    s.arcs.push((i + 1, j + 1, needed * D));
                }
            }
        } else {
            let left = l.iter().map(|v| (Q + jl(v.x)) * D).collect::<Vec<_>>();
            let right = r.iter().map(|v| jl(v.x) * D).collect::<Vec<_>>();
            for (i, x) in l.iter().enumerate() {
                let lr = x.exit(d);
                if !self.shift_last.contains(&lr) {
                    continue;
                }
                for (j, y) in r.iter().enumerate() {
                    if !m.shift.contains(&[y.exit(d), lr]) {
                        continue;
                    }
                    let needed = left[i] + right[j] + BON * D;
                    assert!(needed <= price * D);
                    s.arcs.push((i + 1, j + 1, needed));
                    w.counts[17] += 1;
                }
            }
            s.combined = Some([left, right]);
        }
        // Index right extensions by the literal turn and common H->middle chart.
        let mut tail = vec![];
        for (j, y) in r.iter().enumerate() {
            for &e in &self.p.q[y.s] {
                let g = d.c.mul[e.g as usize][y.g];
                let slot = e.other_i as usize * 96 + g;
                let prev = w.bank[slot];
                tail.push(Tail {
                    slot,
                    k: j as u32,
                    e,
                    prev,
                });
                w.bank[slot] = tail.len() as u32;
            }
        }
        let mut next = vec![I::MIN; r.len()];
        let mut used = vec![];
        for (i, x) in l.iter().enumerate() {
            for f in &self.p.q[x.s] {
                let g = d.c.mul[f.g as usize][x.g];
                let mid = f.other_i as usize;
                let key = mid * 96 + g;
                let mut ptr = w.bank[key];
                while ptr > 0 {
                    let t = tail[ptr as usize - 1];
                    ptr = t.prev;
                    let y = r[t.k as usize];
                    let e = t.e;
                    assert_eq!(f.other_i, e.other_i);
                    assert_eq!((f.other_s ^ e.other_s) & 1, 1);
                    // At the middle turn the internal edge is first if the outside
                    // exposure defined there would have been before its slot.
                    let [p, q] = if f.other_s % 2 == 0 {
                        [f.other_code, e.other_code]
                    } else {
                        [e.other_code, f.other_code]
                    };
                    let triple = [f.other_i, p, q];
                    let all_s = d.l[x.u].sel && d.l[y.u].sel && d.l[mid].sel;
                    let sum = x.cost() + y.cost() + f.r + e.r;
                    assert!(sum >= 0);
                    let total = f.y as I + e.y as I - d.l[mid].x;
                    let raw = Q + total - sum / (2 * U);
                    assert!(price >= raw, "W cap {triple:?}, {raw} vs {price}");
                    let a0 = K + raw.min(price);
                    let c = if h == H0 { 0 } else { jl(x.x) + jl(y.x) };
                    let amount = if let Some(&(saving, extra)) = d.req_w.get(&triple) {
                        w.counts[7] += 1;
                        w.counts[8] += u64::from(extra < 0);
                        let aw = (K + raw + saving) * D + extra;
                        w.counts[19] += u64::from(aw < a0 * D);
                        aw.max(a0 * D)
                    } else {
                        let actual = a0.max(Q + c);
                        if all_s {
                            let delta = d.wall[&triple];
                            assert!(delta >= 0);
                            assert!(
                                sum + 2 * U * (actual - total - K - Q) >= 2 * U * delta,
                                "W underpaid {triple:?}"
                            );
                            w.counts[9] += 1;
                        }
                        actual * D
                    };
                    w.counts[6] += 1;
                    let j = t.k as usize;
                    let regular = if h == H0 { Q * D } else { (Q + c) * D };
                    if amount > regular && next[j] < amount {
                        if next[j] == I::MIN {
                            used.push(j);
                        }
                        next[j] = amount;
                    }
                }
            }
            for j in used.drain(..) {
                s.arcs.push((i + 1, j + 1, next[j]));
                next[j] = I::MIN;
            }
        }
        for t in tail {
            w.bank[t.slot] = 0;
        }
    }
    fn evaluate(&self, w: &mut Worker, h: usize) -> (i128, usize, usize) {
        let d = self.d;
        let z = &d.rows[h];
        let mut steps = vec![];
        let mut qq_count = 0;
        for k in 0..z.n {
            let i = z.start + k;
            let j = d.h[i].nex;
            let marked = d.h[i].marked;
            let price = d.h[i].x;
            let make = |index: usize, right: bool| -> Vec<View> {
                self.spokes[index]
                    .iter()
                    .map(|sp| View::new(d, self.cond, h, index - z.start, *sp, right))
                    .collect()
            };
            let l = make(i, false);
            let r = make(j, true);
            let net = (self.m.payer.contains(&d.h[i].r) as I) - (GIFT.contains(&(h, k)) as I);
            let mut s = Step {
                direct: vec![net * G * D],
                qq: vec![0],
                arcs: vec![(0, 0, if marked { (K + Q) * D } else { T * D })],
                combined: None,
            };
            for x in &l {
                s.direct.push(self.p.direct[x.u]);
                let charge = if marked && d.h[d.h[i].pre].marked {
                    d.qq.get(&[h, k, x.u, x.g]).copied().unwrap_or(0)
                } else {
                    0
                };
                s.qq.push(charge);
                qq_count += usize::from(charge > 0);
            }
            for (side, states) in [&l, &r].into_iter().enumerate() {
                for (p, &x) in states.iter().enumerate() {
                    let amount = if marked {
                        self.cap(w, x, d.h[if side == 0 { j } else { i }], price, z.sharp) * D
                    } else {
                        self.single(w, h, k, price, side, x)
                    };
                    let (a, b) = if side == 0 { (p + 1, 0) } else { (0, p + 1) };
                    s.arcs.push((a, b, amount));
                }
            }
            if marked {
                self.square(w, h, k, price, &l, &r, &mut s);
            } else {
                self.triangle(w, h, k, price, &l, &r, &mut s);
            }
            steps.push(s);
        }
        let (bill, width) = reverse(&steps);
        if qq_count > 0 {
            assert_eq!(test_compensations(&steps), qq_count);
        }
        if let Some(v) = brute(&steps) {
            assert_eq!(v, bill, "H{h}");
            w.counts[18] += 1;
        }
        let balance = z.den as i128 * D as i128 - bill * U as i128;
        assert!(
            balance >= 0,
            "negative row H{h} bill {bill}, balance {balance}"
        );
        (balance, width, qq_count)
    }
}
fn calc(d: &Data, m: &MarkSet, p: &Claims, arg: &Paths) {
    let cond = Conditions::new(d);
    let spokes = spokes(d, arg);
    let reachable = conditional_domain(d, p, &spokes);
    let hearr = fs::read("q139.he").unwrap();
    let ad = Audit {
        d,
        m,
        p,
        cond: &cond,
        spokes: &spokes,
        maxd: p
            .q
            .iter()
            .map(|q| q.iter().map(|e| Q + jl(e.y as I)).max().unwrap_or(0))
            .collect(),
        he: (0..L * 2).map(|i| i32at(&hearr, i)).collect(),
        shift_last: m.shift.iter().map(|a| a[1]).collect(),
    };
    let rows = AtomicUsize::new(0);
    let threads = arg.threads;
    let mut reports = vec![];
    let mut counts = [0u64; METRICS.len()];
    std::thread::scope(|sc| {
        let mut handles = vec![];
        for _ in 0..threads {
            handles.push(sc.spawn(|| {
                let mut out = vec![];
                let mut w = Worker {
                    bank: vec![0; L * 96],
                    cache: HashMap::new(),
                    counts: [0; METRICS.len()],
                };
                loop {
                    let next = rows.fetch_add(1, Relaxed);
                    if next >= NH {
                        break;
                    }
                    let h = next;
                    let (slack, width, qq) = ad.evaluate(&mut w, h);
                    out.push((slack, h, width, qq));
                }
                (out, w.counts)
            }));
        }
        for h in handles {
            let (local, c) = h.join().unwrap();
            reports.extend(local);
            for i in 0..METRICS.len() {
                counts[i] += c[i];
            }
        }
    });
    assert_eq!(reports.len(), NH);
    reports.sort_unstable_by_key(|x| x.1);
    let mut out = BufWriter::new(fs::File::create(format!("{}/high.tsv", arg.work)).unwrap());
    writeln!(out, "row\twidth\tqq\tbalance_numerator").unwrap();
    for (idx, &(balance, h, width, qq)) in reports.iter().enumerate() {
        assert_eq!(idx, h);
        writeln!(out, "{h}\t{width}\t{qq}\t{balance}").unwrap();
    }
    out.flush().unwrap();
    reports.sort_unstable();
    let qq = reports.iter().map(|x| x.3).sum::<usize>();
    assert_eq!(qq, d.qq.len());
    assert_eq!(counts[2], reachable as u64);
    let width = reports.iter().map(|x| x.2).max().unwrap();
    assert_eq!(width, 171);
    for (label, n) in METRICS.iter().zip(counts) {
        println!("{label} {n}");
    }
    println!("High declarations {NH}, compensations {qq}, widest start {width}");
    println!("Reduced cyclic word tests starting at a compensation {qq}");
    println!(
        "Negative balances {}, below one ppb {}",
        reports.partition_point(|x| x.0 < 0),
        reports.partition_point(|x| x.0 < i128::from(U) * i128::from(D))
    );
    for &(balance, h, width, qq) in &reports[..12] {
        println!("H {h} balance {balance} width {width} qq {qq}");
    }
    assert_eq!(reports[0], (34_077_196_800_000, 32485, 3, 0));
}
