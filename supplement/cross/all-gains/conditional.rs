// Validate all conditional high-high pair increases, including
// ambiguous name orders and the mixed S/O cases.
impl Quad<'_> {
    fn high_only(&self, r: Request, w: R) -> V {
        let o = self.s.o;
        let Request {
            frame: [u, v, t],
            bits: [a, b],
        } = r;
        let p = self.m.options(o, [v, w]);
        let q = self.m.options(o, [w, t]);
        let terms = marked_cycle(o, self.q, [u, v, w, t]);
        let mut least = EMPTY;
        for i in 0..2 {
            for j in 0..2 {
                if p.high[i] == EMPTY || q.high[j] == EMPTY {
                    continue;
                }
                let raw = slack(&terms, [a, i, j, b]);
                assert!(raw > 0);
                least = least.min((raw / U).min(LIMIT));
            }
        }
        least
    }
    fn conditional(&self, dues: &MarkedDonors) {
        let Search { o, d, low: l, .. } = *self.s;
        let mut base = vec![0i32; 2 * (RAW + 1)];
        for e in dues.q2.chunks_exact(20) {
            base[u32_at(e, 0)] = i32_at(e, 1) as i32;
        }
        let mut names = Map::new();
        for line in lines(d, "parts.txt") {
            let a = line
                .split(|c: char| !c.is_ascii_digit() && c != '-')
                .filter(|t| !t.is_empty())
                .map(|v| v.parse::<i64>().unwrap())
                .collect::<Vec<_>>();
            assert_eq!(a.len(), 9);
            assert!(a[2] == 1 || a[2] == -1);
            let key = (
                2 * a[1] as usize + usize::from(a[2] == 1),
                arr::<_, 6, _>(|j| W::try_from(a[j + 3]).unwrap()),
            );
            assert!(names.insert(a[0] as usize, key).is_none());
        }
        for line in lines(d, "updates.txt") {
            let Some(s) = line.strip_prefix("Q ") else {
                continue;
            };
            let (j, i) = s.split_once(' ').unwrap();
            let z = names[&i.parse::<usize>().unwrap()];
            assert!(
                names
                    .insert(20_000_000 + j.parse::<usize>().unwrap(), z)
                    .is_none()
            );
        }
        let mut more = Map::new();
        for a in binary(d, "extra.bin", 8 * 1120532).chunks_exact(8) {
            let amount = i32_at(a, 1);
            assert!(amount > 0);
            assert!(more.insert(u32_at(a, 0), amount).is_none());
        }
        let mut count = [0u64; 6];
        for (j, e) in binary(d, "obs.bin", 28 * 5_552_512)
            .chunks_exact(28)
            .enumerate()
        {
            if u32_at(e, 0) != 80 || u32_at(e, 4) != 0 || !l.marked(u32_at(e, 2)) {
                continue;
            }
            let k = u32_at(e, 1);
            let raw = 2 * k + usize::from(l.raw(k)[0] != u32_at(e, 2));
            let p = PairSide::new(l, raw);
            let r = p.query(o, l);
            assert_eq!(p.turns, [u32_at(e, 2), u32_at(e, 3)]);
            let ends = [i32_at(e, 5), i32_at(e, 6)].map(|n| {
                assert_ne!(n, 0);
                let (i, record) = names[&(n.unsigned_abs() as usize - 1)];
                assert_eq!(n > 0, i % 2 == 1);
                assert_ne!(record, [BL; 6]);
                (i, record)
            });
            let mut seen = None;
            let mut ambiguous = false;
            let mut valid = 0;
            let grant = more.remove(&j).unwrap_or(0);
            let q = base[raw] as i64;
            assert!(q > 0);
            for t in 0..2 {
                let [(i, a), (z, b)] = [ends[t], ends[1 - t]];
                if [i, z] != p.radial {
                    continue;
                }
                assert_eq!(a, x(o.act(p.g, b)));
                let w = if p.bit == 0 { a } else { x(a) };
                let value = self.high_only(r, w);
                assert_ne!(value, EMPTY);
                assert!(value >= q + grant);
                if let Some((other, _)) = seen {
                    ambiguous |= other != w;
                }
                seen = Some((w, value));
                valid += 1;
            }
            let (_, value) = seen.expect("a consistent order for the request");
            if ambiguous {
                assert_eq!(grant, 0);
            } else {
                assert_eq!(value, q + grant, "conditional gain row {j}");
            }
            count[0] += 1;
            count[1] += u64::from(valid == 2);
            count[2] += u64::from(ambiguous);
            count[3] += u64::from(grant > 0);
            count[4] = count[4].max(grant as u64);
            count[5] += grant as u64;
        }
        assert!(more.is_empty());
        println!("Conditional HH requests, two orders, ambiguous, increased, peak, sum {count:?}");
        drop(names);
        let mut stored = Map::new();
        for a in rows(d, "mqprice") {
            assert_eq!(a.len(), 8);
            let p = (
                a[0] as usize,
                arr::<_, 6, _>(|j| W::try_from(a[j + 1]).unwrap()),
            );
            assert!(stored.insert(p, a[7]).is_none());
        }
        let mut types = [0usize; 4];
        for code in integers(d, "mq.select", 3587) {
            let raw = code as usize;
            let p = PairSide::new(l, raw);
            let selected = p.radial.map(|a| l.selected[a / 2]);
            assert_ne!(selected[0], selected[1]);
            let mut lo = EMPTY;
            self.completions(p.query(o, l), |w, cost| {
                if cost[0] == EMPTY {
                    return;
                }
                let first = if p.bit == 0 { w } else { x(w) };
                let second = o.act(o.inverse(p.g), x(first));
                let key = if selected[0] { first } else { second };
                assert_eq!(
                    stored.remove(&(raw, key)),
                    Some(cost[0]),
                    "mixed price {raw}"
                );
                lo = lo.min(cost[0]);
                types[p.bit + 2 * usize::from(selected[1])] += 1;
            });
            assert_eq!(lo, base[raw] as i64);
        }
        assert!(stored.is_empty());
        println!("Mixed conditional rows by selected end and side {types:?}");
    }
}
