// Reconstruct every class index directly from the low list. Prices p, y,
// level and duty values are scaled here to UNIT = Lambda.
const F: usize = 654907;
fn rates(file: &str, den: Z) -> Map<(u8, usize), Z> {
    let z = txt(file);
    let mut it = z.lines();
    assert_eq!(it.next().unwrap().parse::<Z>().unwrap(), den);
    assert_eq!(UNIT % den, 0);
    let mut r = Map::new();
    for l in it {
        let mut fields = l.split_ascii_whitespace();
        let tag = fields.next().unwrap().as_bytes()[0];
        let i = fields.next().unwrap().parse::<usize>().unwrap();
        let v = fields.next().unwrap().parse::<Z>().unwrap();
        assert!(fields.next().is_none());
        assert!(r.insert((tag, i), v * (UNIT / den)).is_none());
    }
    r
}
#[derive(Default)]
struct Margins {
    val: Map<&'static str, (usize, usize, Z, usize, usize)>,
}
impl Margins {
    fn update(&mut self, key: &'static str, i: usize, j: usize, v: Z) {
        let r = self.val.entry(key).or_insert((0, 0, Z::MAX, 0, 0));
        r.0 += 1;
        r.1 += usize::from(v < 0);
        if v < r.2 {
            r.2 = v;
            r.3 = i;
            r.4 = j;
        }
    }
    fn report(&self) {
        let mut keys: Vec<_> = self.val.keys().collect();
        keys.sort();
        for k in keys {
            let (n, b, v, i, j) = self.val[k];
            println!("{k} n={n} negative={b} min={v} at={i},{j}");
            assert_eq!(b, 0, "{k} fails at {i},{j}");
        }
    }
}
fn check_long(d: &Globe) {
    let readset = |file: &str| {
        txt(file)
            .lines()
            .map(|s| s.trim().parse::<usize>().unwrap())
            .collect::<Set<_>>()
    };
    let select = readset("selected.txt");
    let tariff = readset("statall");
    assert_eq!((select.len(), tariff.len()), (14004, 877));
    assert!(tariff.is_subset(&select));
    let mut low = vec![];
    let mut next = vec![];
    let mut prev = vec![];
    let mut selected = vec![];
    let mut special = vec![];
    for (row, s) in txt(BFILE).lines().enumerate() {
        let e = d.ring(&nums(s)[5..]);
        let n = e.len();
        let pos = low.len();
        for j in 0..n {
            low.push(e[j]);
            next.push(pos + (j + 1) % n);
            prev.push(pos + (j + n - 1) % n);
            selected.push(select.contains(&row));
            special.push(tariff.contains(&row));
        }
    }
    assert_eq!(low.len(), F);
    let defaults = check_support(&low);
    let markings = |i: usize, t: usize| low[i][2 * t] == BL;
    let values = rates("values.txt", DEN);
    let duty = rates("duty.txt", DEN);
    let closed = rates("closed.txt", UNIT);
    let xs: Vec<Z> = txt(SLOTS).lines().map(|s| nums(s)[0] as Z).collect();
    assert_eq!(xs.len(), F);
    let v = |tag: u8, i| values.get(&(tag, i)).copied().unwrap_or(0);
    let b = |tag: u8, i| duty.get(&(tag, i)).copied().unwrap_or(0);
    let q = |i: usize, t: usize| {
        if selected[i] {
            v(b'V', 2 * F + 2 * i + t)
        } else {
            33_000_000 * UNIT
        }
    };
    // In the ordinary second rule, before costs -max(levels) and after
    // costs +min(levels). Each is bounded above by its signed wildcard.
    let mut max_h = vec![[Z::MIN; 2]; F];
    for l in txt("parts.txt").lines() {
        let a = nums(l);
        assert_eq!(a.len(), 9);
        assert!(matches!(a[2], -1 | 1));
        let i = a[1] as usize;
        let t = usize::from(a[2] == 1);
        if markings(i, t) && a[3..].iter().all(|&x| x == BL as i64) {
            let val = v(b'V', a[0] as usize);
            let r = &mut max_h[i][t];
            assert_eq!(*r, Z::MIN);
            *r = val * (a[2] as Z);
        }
    }
    let wildcard = max_h.clone();
    // For the first rule take *every* explicit J index at this low slot.
    // No compatibility, ordering or uniqueness test is needed in this bound.
    for f in ["levels.txt", "literal.txt"] {
        for l in txt(f).lines() {
            let a = nums(l);
            let i = a[1] as usize;
            let val = v(b'J', a[0] as usize);
            max_h[i][0] = max_h[i][0].max(-val);
            max_h[i][1] = max_h[i][1].max(val);
        }
    }
    let mut stat = Margins::default();
    for i in 0..F {
        if !markings(i, 1) {
            continue;
        }
        let y = closed[&(b'y', i)];
        assert!(xs[i] <= 7_499_259);
        let z = 67_000_000 * UNIT - y - q(i, 1) - q(next[i], 0);
        stat.update("turn", i, 0, 2 * z);
        for (s, t) in [(i, 1), (next[i], 0)] {
            assert!(markings(s, t));
            assert_eq!(selected[i], selected[s]);
            let hcost = if selected[s] { max_h[s][t] } else { 0 };
            let hp = 2_060_000 * UNIT
                + if special[s] {
                    b(b'b', s) + b(b'b', 710000000 + s)
                } else {
                    0
                };
            if selected[s] {
                assert!(wildcard[s][t] > Z::MIN);
            }
            stat.update("H-envelope", s, t, hp + 2 * (q(s, t) - hcost));
            let ep = 2_060_000 * UNIT
                + if special[s] {
                    b(b'e', s)
                } else {
                    1_657_500 * UNIT
                };
            let ecost = (2 * t as Z - 1)
                * if selected[s] {
                    v(b'V', F + s)
                } else {
                    assert_eq!(v(b'v', 2 * s + 1), 0);
                    0
                };
            let debit = defaults.get(&(s, t)).copied().unwrap_or(0);
            stat.update("E", s, t, ep + 2 * (q(s, t) - ecost - debit));
        }
    }
    let mut fees = Map::new();
    let mut pmax = 0;
    let mut xpeak = 0;
    for l in txt(PAIRS).lines() {
        let a = nums(l);
        let (i, j, g) = (a[0] as usize, a[1] as usize, a[2] as usize);
        let amt = a[3] as Z;
        if !markings(i, 1) && !markings(i, 0) {
            continue;
        }
        assert_eq!(d.chart(low[j], g), x(low[i]));
        assert!((i, j, g) <= (j, i, d.inv[g]));
        assert!(fees.insert((i, j, g), amt).is_none());
        pmax = pmax.max(amt.abs());
    }
    let mut by = Map::<E, Vec<usize>>::new();
    for (i, &e) in low.iter().enumerate() {
        by.entry(e).or_default().push(i)
    }
    // Taking the lesser reading and sorting by (j,g) at each ascending i
    // restores the one-based sparse price index. All raw sides are tested.
    let mut raw = 0;
    let mut nprice = 0;
    for (i, &e) in low.iter().enumerate() {
        let mut links = vec![];
        for g in 0..96 {
            let want = d.chart(x(e), d.inv[g]);
            for &j in by.get(&want).into_iter().flatten() {
                if (i, j, g) <= (j, i, d.inv[g]) {
                    links.push((j, g))
                }
            }
        }
        links.sort_unstable();
        for (j, g) in links {
            raw += 1;
            let p = closed.get(&(b'p', raw)).copied().unwrap_or(0);
            if p != 0 {
                nprice += 1;
            }
            let pd = fees.remove(&(i, j, g)).unwrap_or(0);
            if i == j && d.inv[g] == g && g < 48 {
                assert_eq!((p, pd), (0, 0));
            }
            for t in [0, 1] {
                let r = if g < 48 { 1 - t } else { t };
                assert_eq!(markings(i, t), markings(j, r));
                if !markings(i, t) {
                    continue;
                }
                let z = 2 * (q(i, t) + q(j, r) - (2 * t as Z - 1) * p);
                stat.update("LL-allraw", raw, t, z);
                let a = if t == 1 { i } else { prev[i] };
                let b = if r == 1 { j } else { prev[j] };
                xpeak = xpeak.max(xs[a]).max(xs[b]);
                stat.update(
                    "X-pair-allraw",
                    raw,
                    t,
                    18199429 - xs[a] - xs[b] - (2 * t as Z - 1) * pd,
                );
                stat.update(
                    "X-one-allraw",
                    raw,
                    t,
                    14499714 - xs[a].max(xs[b]) - (2 * t as Z - 1) * pd,
                );
            }
        }
    }
    assert!(fees.is_empty());
    assert_eq!(closed.len(), nprice + F);
    assert!(pmax + 7_499_259 <= 19_057_632);
    println!("raw={raw} nonzero p={nprice} x_peak={xpeak} pD_peak={pmax}");
    assert_eq!((raw, nprice), (28_997_078, 4_277_590));
    stat.report();
    // Keep W_k in ledger units before scaling. Its increment is constant
    // from k=6 onward. No upper bound on k is used.
    assert_eq!(
        (UNIT % U, D0 % 1000, D0 % 16, U % 12, QUAD_ALLOWANCE % 4),
        (0, 0, 0, 0, 0)
    );
    let c = 1_000_000_000 - 209_000;
    let w = |k: Z| {
        3 * (k - 4) * (D0 - 209_000 * U / 12)
            - (if k == 5 { C5 } else { (k * D0 * 9) / 16 })
            - k * (D0 * 123 / 1000 - QUAD_ALLOWANCE / 4)
    };
    let need = 67_000_000 + 19_057_632;
    assert_eq!(need, 86_057_632);
    for k in [5, 6] {
        let wk = w(k) * 12 * UNIT / U;
        println!(
            "k={k}, W*lambda={}, residual={}, delta={}",
            wk,
            wk - k * need * UNIT,
            (w(k + 1) - w(k)) * 12 * UNIT / U
        );
        assert!(wk > k * 86273270 * UNIT);
    }
    assert_eq!(12 * D0, 1_000_000_000 * U);
    assert_eq!((D0 - 209_000 * U / 12) * 12, c * U);
    let inc = (w(7) - w(6)) * 12 * UNIT / U;
    assert!(c > 0 && inc > 86_273_270 * UNIT && 86_273_270 > need);
    println!("constant increment={inc} residual={}", inc - need * UNIT);
}
// A long side pays its default regardless of any short-face replacements.
fn check_support(low: &[E]) -> Map<(usize, usize), Z> {
    let mark = |i: usize, t: usize| low[i][2 * t] == BL;
    let mut defaults = Map::new();
    for line in txt("angle.fees").lines() {
        let mut fields = line.split_ascii_whitespace();
        let [i, t, j, p, q] =
            std::array::from_fn(|_| fields.next().unwrap().parse::<usize>().unwrap());
        let value = fields.next().unwrap().parse::<Z>().unwrap();
        assert!(fields.next().is_none() && i < F && t < 2);
        if [j, p, q] == [0; 3] && mark(i, t) {
            assert!(value > 0 && defaults.insert((i, t), value).is_none());
        }
    }
    assert_eq!(defaults.len(), 2);
    let mut m = Set::new();
    for l in txt("passive.txt").lines() {
        let a = nums(l);
        let i = a[1] as usize;
        if a[3..].iter().all(|&x| x == 1296) && a[2] == 0 {
            assert!(!mark(i, 0) && !mark(i, 1));
            m.insert(i);
        }
    }
    println!("Marked defaults {} passive {}", defaults.len(), m.len());
    defaults
}
