#[derive(Clone, Copy)]
struct Slot {
    e: E,
    prev: usize,
    next: usize,
    hot: bool,
    value: I,
}
fn slots(dir: &str, d: &Data, high: bool) -> Vec<Slot> {
    let mut ps = lines(dir, if high { "donor" } else { "slots" });
    let mut extra = std::env::args()
        .nth(2)
        .filter(|_| high)
        .map(|path| lines(&path, "donor.txt"));
    let mut slots = vec![];
    let mut n = 0;
    let mut k = 0;
    for row in lines(dir, if high { "high.txt" } else { "below" }) {
        n += 1;
        let mut r = row.split_whitespace().skip(1);
        let hot = r.next().unwrap().parse::<i32>().unwrap() >= 0;
        let w = r
            .skip(3)
            .map(|v| v.parse::<u16>().unwrap())
            .collect::<Vec<_>>();
        assert!(w.len() % 2 == 0 && (8..=48).contains(&w.len()));
        let m = w.len() / 2;
        let start = slots.len();
        for i in 0..m {
            let e = d.step(&w, i);
            let z = ps
                .next()
                .unwrap()
                .split_whitespace()
                .map(|a| a.parse::<I>().unwrap())
                .collect::<Vec<_>>();
            let value = z[0];
            assert_eq!(z.len(), if high { 1 } else { 2 });
            let y = extra
                .as_mut()
                .map(|p| p.next().unwrap().parse::<I>().unwrap());
            if !high {
                assert!(z[1].abs() <= 38000000);
                if e[0] == BL || e[2] == BL {
                    assert!(z[1].abs() <= 750000);
                }
            }
            if e[2] == BL {
                k += 1;
                assert!(d.ok(x(e), d.step(&w, (i + 1) % m)));
                if let Some(a) = y {
                    assert_eq!(a, value)
                }
                if high {
                    assert!(value >= 9100000);
                }
            }
            slots.push(Slot {
                e,
                prev: start + (i + m - 1) % m,
                next: start + (i + 1) % m,
                hot,
                value,
            });
        }
    }
    assert!(ps.next().is_none());
    if let Some(mut p) = extra {
        assert!(p.next().is_none());
    }
    assert_eq!(
        (n, slots.len(), k),
        if high {
            (542030, 3463089, 241968)
        } else {
            (104290, 654907, 37489)
        }
    );
    slots
}
impl Prices {
    fn mixed(&mut self, dir: &str) {
        let d = &self.data;
        let dummy = self.ids.words.len() as u32;
        self.ids.rev.push(dummy);
        self.p1.push(0);
        self.p2.push(0);
        let id = |e| self.ids.ids.get(&e).copied().unwrap_or(dummy);
        let high = slots(dir, d, true);
        let mut best = HashMap::<[E; 2], [I; 2]>::new();
        for z in &high {
            if z.e[2] != BL {
                continue;
            }
            let [u, v] = [x(z.e), high[z.next].e];
            if z.hot {
                assert!(self.new.cost.contains_key(&[id(u), id(v)]));
            }
            // Index all matching high closures literally.
            for pair in d.images([u, v]) {
                let h = &mut best.entry(pair).or_insert([I::MAX; 2])[z.hot as usize];
                *h = (*h).min(z.value);
            }
        }
        println!(
            "high literal keys {} marked minimum {}",
            best.len(),
            high.iter()
                .filter(|s| s.e[2] == BL)
                .map(|s| s.value)
                .min()
                .unwrap()
        );
        drop(high);
        let low = slots(dir, d, false);
        let mut index = HashMap::<E, Vec<usize>>::new();
        for (k, z) in low.iter().enumerate() {
            if z.e[2] == BL || z.e[0] == BL {
                index.entry(z.e).or_default().push(k);
            }
            if z.hot && z.e[2] == BL {
                assert!(self.new.cost.contains_key(&[id(x(z.e)), id(low[z.next].e)]));
            }
        }
        let inv = |g: usize| d.inverse[g % 48] + (g / 48) * 48;
        let mut fees = HashMap::new();
        let mut long = 0;
        for row in lines(dir, "pairs") {
            let z = row
                .split_whitespace()
                .map(|v| v.parse::<I>().unwrap())
                .collect::<Vec<_>>();
            assert_eq!(z.len(), 5);
            let i = z[0] as usize;
            let j = z[1] as usize;
            let g = z[2] as usize;
            let forward = (i, j, g);
            let reverse = (j, i, inv(g));
            assert!(forward <= reverse);
            assert_eq!(x(low[i].e), d.view(low[j].e, g));
            if forward == reverse && g < 48 {
                assert_eq!(z[3], 0);
            }
            if low[i].e[0] == BL || low[i].e[2] == BL {
                long = long.max(z[3].abs());
                assert!(fees.insert(forward, z[3]).is_none());
            }
        }
        let mut mx = [LOW; 4];
        let mut count = [0u64; 5];
        for (i, z) in low.iter().enumerate() {
            if z.e[2] != BL {
                continue;
            }
            let u = x(z.e);
            let v = low[z.next].e;
            mx[0] = mx[0].max(z.value);
            let mut flanks: [HashMap<(E, bool), I>; 2] = std::array::from_fn(|_| HashMap::new());
            let mut totals = [0; 2];
            for (side, a) in [i, z.next].into_iter().enumerate() {
                let after = side == 0;
                let r = low[a];
                let dest = x(r.e);
                for g in 0..96 {
                    let want = d.view(dest, inv(g));
                    for &j in index.get(&want).into_iter().flatten() {
                        let b = low[j];
                        let flip = g >= 48;
                        assert_eq!(d.view(b.e, g), dest);
                        let (left, right) = if flip {
                            (b.next, b.prev)
                        } else {
                            (b.prev, b.next)
                        };
                        let w = x(d.view(low[left].e, g));
                        let s = d.view(low[right].e, g);
                        count[0] += 1;
                        if after && r.e[0] != BL && !d.triangle(r.e, s, x(low[r.prev].e)) {
                            continue;
                        }
                        if !after && r.e[2] != BL && !d.triangle(dest, low[r.next].e, w) {
                            continue;
                        }
                        count[1] += 1;
                        let other = low[if after == flip { j } else { b.prev }];
                        assert!(other.e[2] == BL);
                        let first = (a, j, g);
                        let second = (j, a, inv(g));
                        let p = fees.get(&first.min(second)).copied().unwrap_or(0);
                        let y = if after ^ ((first > second) && !flip) {
                            p
                        } else {
                            -p
                        };
                        let neighbor = y + other.value;
                        mx[1] = mx[1].max(neighbor);
                        mx[2] = mx[2].max(z.value + neighbor);
                        let key = (if after { w } else { s }, b.hot);
                        let l = flanks[side].entry(key).or_insert(LOW);
                        *l = (*l).max(neighbor);
                        totals[side] += 1;
                    }
                }
            }
            count[2] += totals[0] * totals[1];
            for (&(w, h), &l) in &flanks[0] {
                for (&(s, k), &r) in &flanks[1] {
                    count[3] += 1;
                    if let Some(prices) = best.get(&[s, w]) {
                        for (j, &price) in prices.iter().enumerate() {
                            if price == I::MAX {
                                continue;
                            }
                            count[4] += 1;
                            let q = self.quad([w, u, v, s].map(id), [h, z.hot, k, j == 1]);
                            assert!(q <= Q);
                            let sum = z.value + l + r - price;
                            let excess = U * sum - 12 * (Q - q);
                            mx[3] = mx[3].max(excess);
                        }
                    }
                }
            }
        }
        println!("D mixed counts {count:?} maxima {mx:?} peak |p| {long}");
        assert_eq!(mx, [7499259, 14499714, 18199429, -5318936736]);
        assert_eq!(long + mx[0], 19057632);
        assert!(mx[0] * 2 + 547 <= 2 * 9100000 && mx[2] + 547 <= 2 * 9100000);
        assert!(mx[0] + 2 * mx[1] + 547 <= 36500000);
        assert!(mx[3] <= -547 * U);
    }
}
