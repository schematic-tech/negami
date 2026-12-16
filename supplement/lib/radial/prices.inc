use std::io::{BufWriter, Write};
const SCALE: i128 = 359_251_200_000;
const LOW: i64 = i64::MIN;
const VOID: i128 = -(1i128 << 120);
#[derive(Clone, Copy, Default)]
struct Price {
    h: u32,
    k: u8,
    g: u8,
    js: [u32; 2],
    ordinary: [i64; 2],
    fork: [i64; 2],
}
impl Price {
    fn signed(&self, t: usize, q: bool) -> i64 {
        let s = if t == 0 { -1 } else { 1 };
        let v = if q { self.fork[t] } else { self.ordinary[t] };
        s * v
    }
}
struct Rates {
    b: HashMap<(u8, u32, u32), i64>,
    extra: i64,
    unit: i128,
}
impl Rates {
    fn new(z: &Setup) -> Self {
        let mut prices = HashMap::new();
        let mut v = lines(".", "duty.txt");
        assert_eq!(v.next().unwrap(), z.d.to_string());
        for t in v {
            let mut p = t.split_ascii_whitespace();
            if p.next() != Some("b") {
                continue;
            }
            let k = p.next().unwrap().parse::<u32>().unwrap();
            let value = p.next().unwrap().parse::<i64>().unwrap();
            assert!(prices.insert(k, value).is_none());
        }
        let mut b = HashMap::new();
        for t in lines(".", "links.txt") {
            let mut p = t.split_ascii_whitespace();
            let key = p.next().unwrap().parse::<u32>().unwrap();
            let mode = p.next().unwrap().as_bytes()[0];
            assert!(matches!(mode, b'P' | b'I'));
            let raw = p.next().unwrap().parse::<u32>().unwrap();
            let j = p.next().unwrap().parse::<u32>().unwrap();
            let v = prices[&key];
            assert!((0..=1_286_821_216_778_120).contains(&v));
            if let Some(w) = b.insert((mode, raw, j), v) {
                assert_eq!(w, v);
            }
        }
        assert_eq!(SCALE % z.d as i128, 0);
        assert_eq!(prices[&720000461], 0);
        Self {
            b,
            extra: prices[&720000461],
            unit: SCALE / z.d as i128,
        }
    }
    fn grant(&self, mode: u8, raw: u32, p: &Price) -> i64 {
        p.js.iter()
            .filter(|&&j| j != INV)
            .filter_map(|&j| self.b.get(&(mode, raw, j)).copied())
            .max()
            .unwrap_or(0)
    }
    fn value(&self, a: i64) -> i128 {
        if a == LOW {
            VOID
        } else {
            i128::from(a) * self.unit
        }
    }
}
struct Group {
    valid: bool,
    rows: Vec<u32>,
    sup: i64,
    qsup: i64,
}
#[derive(Default)]
struct Node {
    rows: Vec<Price>,
    at: [HashMap<E, Group>; 2],
}
struct Net {
    site: Vec<Node>,
    extra: Rates,
    fit: Tables,
}
impl Setup {
    fn enabled(&self, i: usize) -> bool {
        self.data[i].wild[0] != INV
    }
    fn exterior(&self, i: usize, side: usize) -> i64 {
        let a = if self.active[i] {
            self.fee[NSLOT as usize + i]
        } else {
            self.pfee[2 * i + 1]
        };
        if side == 0 { -a } else { a }
    }
}
impl Net {
    fn prepare(z: &Setup, out: &str) -> Self {
        let fit = Tables::new(&z.chart);
        let extra = Rates::new(z);
        let mut site = (0..z.low.len())
            .map(|_| Node::default())
            .collect::<Vec<_>>();
        let mut cnt = [0usize; 8];
        let mut peak = 0i64;
        let mut qq = BufWriter::new(File::create(format!("{out}.qq")).unwrap());
        writeln!(qq, "{}", z.d).unwrap();
        z.visit(|u, h, k, g, e| {
            let i = u as usize;
            let node = &mut site[i];
            for t in 0..2 {
                let valid = node.at[t]
                    .entry(e[t])
                    .or_insert_with(|| {
                        let yes = if t == 0 {
                            fit.triple(&z.chart, z.low[i], e[t], x(z.low[z.n.prev[i]]))
                        } else {
                            fit.triple(&z.chart, x(z.low[i]), z.low[z.n.next[i]], x(e[t]))
                        };
                        Group {
                            valid: yes,
                            rows: Vec::new(),
                            sup: LOW,
                            qsup: LOW,
                        }
                    })
                    .valid;
                if !valid {
                    cnt[0] += 1;
                    return;
                }
            }
            let levels = z.levels(u, h, k, g, e);
            let d = &z.data[i];
            let old = d.exact.get(&(h, k, g)).copied();
            let hidden = d.grouped.get(&e).copied().filter(|&q| q != INV);
            let literal = d
                .supplemental
                .get(&(h, k, g))
                .map(|p| &p[..])
                .unwrap_or(&[]);
            assert!(literal.len() <= 2);
            let primary = old.or_else(|| literal.last().copied()).or(hidden);
            let alias = if literal.len() >= 2 {
                Some(literal[0])
            } else {
                None
            };
            let js = [primary.unwrap_or(INV), alias.unwrap_or(INV)];
            let lo;
            let hi;
            if !z.active[i] {
                lo = levels[0][0].val;
                hi = lo;
                cnt[1] += 1;
            } else if let Some(j) = primary {
                lo = z.jcost(j);
                hi = lo;
                cnt[2] += 1;
            } else {
                let extreme = |t: usize| {
                    levels[t]
                        .iter()
                        .enumerate()
                        .filter(|&(id, k)| id != 1 && k.total > 0)
                        .map(|(_, v)| v.val)
                        .max()
                        .unwrap()
                };
                lo = extreme(0);
                hi = -extreme(1);
                cnt[3] += 1;
                peak = peak.max(lo - hi);
                cnt[4] += usize::from(lo > hi);
                assert!(lo <= hi, "inverted ordinary bounds {u} {h} {k} {g}");
            }
            let mut fork = [lo, hi];
            for t in 0..2 {
                let v = levels[t][1];
                if v.total == 0 {
                    continue;
                }
                let proposal = if t == 0 { v.val } else { -v.val };
                fork[t] = proposal.clamp(lo, hi);
            }
            if fork[0] > fork[1] {
                let excess = fork[0] - fork[1];
                assert!(z.n.q[i] && z.n.q[z.n.prev[i]] && z.active[i]);
                cnt[5] += 1;
                writeln!(qq, "{h} {k} {u} {g} {excess}").unwrap();
            }
            let index = node.rows.len() as u32;
            let item = Price {
                h,
                k,
                g,
                js,
                ordinary: [lo, hi],
                fork,
            };
            for t in 0..2 {
                let arm = node.at[t].get_mut(&e[t]).unwrap();
                arm.rows.push(index);
                arm.sup = arm.sup.max(item.signed(t, false));
                arm.qsup = arm.qsup.max(item.signed(t, true));
            }
            node.rows.push(item);
        });
        qq.flush().unwrap();
        let mut b = BufWriter::new(File::create(format!("{out}.bands")).unwrap());
        for &u in &z.names {
            let i = u as usize;
            let g = &site[i];
            // The exact presentation lookup uses a binary search on this key.
            assert!(g.rows.windows(2).all(|w| {
                (w[0].h, w[0].k, w[0].g) < (w[1].h, w[1].k, w[1].g)
            }));
            for t in 0..2 {
                let mut valid = g.at[t]
                    .iter()
                    .filter(|(_, v)| v.sup != LOW)
                    .map(|(k, v)| (*k, v.sup))
                    .collect::<Vec<_>>();
                let m = valid.iter().map(|&(_, v)| v).max().unwrap_or(LOW);
                valid.push((BLANK, m));
                valid.sort_unstable();
                for ([a, j, c, d, e, f], n) in valid {
                    writeln!(b, "{i} {t} {a} {j} {c} {d} {e} {f} {n}").unwrap();
                    cnt[6] += 1;
                }
            }
            cnt[7] += g.rows.len();
        }
        b.flush().unwrap();
        println!("profiles {cnt:?} peak numerator {peak}");
        Self { site, extra, fit }
    }
    fn limit(&self, i: usize, t: usize) -> i64 {
        self.site[i].at[t]
            .values()
            .map(|g| g.sup)
            .max()
            .unwrap_or(LOW)
    }
    fn probe(&self, z: &Setup, i: usize, h: u32, k: u8, g: u8) -> Option<Price> {
        if !z.enabled(i) {
            let [a, b] = z.seen(h as usize, k as usize, g);
            return self
                .fit
                .rad(
                    &z.chart,
                    z.low[i],
                    z.low[z.n.prev[i]],
                    z.low[z.n.next[i]],
                    b,
                    a,
                )
                .then_some(Price {
                    h,
                    k,
                    g,
                    js: [INV; 2],
                    ..Default::default()
                });
        }
        let v = &self.site[i].rows;
        v.binary_search_by_key(&(h, k, g), |d| (d.h, d.k, d.g))
            .ok()
            .map(|j| v[j])
    }
}
struct Tape {
    f: BufWriter<File>,
    n: [usize; 128],
    hit: [usize; 128],
}
impl Tape {
    fn new(out: &str) -> Self {
        Self {
            f: BufWriter::new(File::create(out).unwrap()),
            n: [0; 128],
            hit: [0; 128],
        }
    }
    fn add(&mut self, k: u8, a: usize, b: usize, c: usize, amount: i128) {
        assert!(
            amount == VOID || amount.abs() < 1i128 << 107,
            "invalid {k} {a} {b} {c} {amount}"
        );
        for x in [k as u32, a as u32, b as u32, c as u32] {
            self.f.write_all(&x.to_le_bytes()).unwrap();
        }
        self.f.write_all(&amount.to_le_bytes()).unwrap();
        self.n[k as usize] += 1;
        self.hit[k as usize] += usize::from(amount != VOID);
    }
    fn finish(&mut self) {
        self.f.flush().unwrap();
        for j in 0..128 {
            if self.n[j] != 0 {
                println!(
                    "rows {} {} active {}",
                    j as u8 as char, self.n[j], self.hit[j]
                );
            }
        }
    }
}
