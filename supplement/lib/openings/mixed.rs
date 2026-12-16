const DEN: i128 = 28_800_000;
const D2: i128 = 2 * UNIT;
fn signed(b: bool) -> i128 {
    if b { 1 } else { -1 }
}
#[derive(Default)]
struct Measure(BTreeMap<String, (usize, usize, usize, usize, i128, Label)>);
impl Measure {
    fn check(&mut self, what: &str, key: Label, s: i128) {
        let entry = if let Some(t) = self.0.get_mut(what) {
            t
        } else {
            self.0
                .entry(what.to_string())
                .or_insert((0, 0, 0, 0, i128::MAX, [0; 5]))
        };
        entry.0 += 1;
        entry.1 += usize::from(s == 0);
        entry.2 += usize::from(s < 0);
        if s < 0 {
            entry.3 += 1;
            if entry.3 <= 5 {
                println!("FAIL {what} {key:?} num{s} ");
            }
        }
        if s < entry.4 {
            entry.4 = s;
            entry.5 = key;
        }
    }
    fn report(&self) {
        for (t, (n, eq, bad, large, s, key)) in &self.0 {
            println!("{t} n{n} eq{eq} bad{bad} large{large} min{s} {key:?}");
        }
    }
}
struct Paid {
    z: AngleFees,
    y: Vec<i128>,
    p: Vec<i128>,
    coins: Coins,
    b: HashMap<Rate, i128>,
    v: Vec<i128>,
    o: Vec<i128>,
    hot: Vec<bool>,
    direct: Vec<bool>,
    pt: HashMap<usize, i64>,
    over: HashMap<[usize; 3], (usize, i64)>,
    h: Vec<i64>,
    eh: Vec<i32>,
    ee: Vec<i32>,
    e37: Vec<i32>,
    ex: Vec<i64>,
    ei: Vec<[i32; 4]>,
    e3: Vec<i32>,
    w: HashMap<[usize; 3], i64>,
    ew: HashMap<[usize; 3], i64>,
}
impl Paid {
    fn new(d: &Data) -> Self {
        let y = read::<i128>("prices.Y");
        let p = read::<i128>("prices.P");
        assert_eq!(y.len(), FOOT);
        assert_eq!(p.len(), d.edges.len());
        let coins = Coins::init();
        let b = load("duty.txt", DEN).collect::<HashMap<_, _>>();
        let mut v = vec![0; 4 * FOOT];
        let mut o = vec![0; 2 * FOOT];
        for ((c, id), x) in load("values.txt", DEN) {
            match c {
                b'V' if id < v.len() => v[id] = x,
                b'v' if id < o.len() => o[id] = x,
                _ => {}
            }
        }
        let mut hot = vec![false; 104290];
        for t in input("statall") {
            hot[t[0] as usize] = true;
        }
        let mut direct = vec![false; FOOT];
        for t in input("active.direct") {
            direct[t[0] as usize] = true;
        }
        let mut pt = HashMap::new();
        let mut over = HashMap::new();
        for t in input("active.req") {
            let k = t[0] as usize;
            if (400_000_000..500_000_000).contains(&k) {
                let uid = k - 400_000_000;
                if let Some(old) = pt.insert(uid, t[4]) {
                    assert_eq!(old, t[4]);
                }
            }
            if (500_000_000..600_000_000).contains(&k) {
                let key = [t[5] as usize, t[6] as usize, t[7] as usize];
                if let Some(old) = over.insert(key, (k, t[4])) {
                    assert_eq!(old, (k, t[4]));
                }
            }
        }
        let hh = read::<i64>("minhighfull.bin");
        let eh = read::<i32>("oePW7.bin");
        let ee = read::<i32>("ee85.bin");
        let e37 = read::<i32>("e37single.bin");
        let mut ex = vec![0; FOOT];
        for t in input("e119exc.txt") {
            ex[t[0] as usize] = t[1];
        }
        let ei = read::<[i32; 4]>("ei3exact.bin");
        let e3 = read::<i32>("e3exact.bin");
        let mut w = HashMap::new();
        for t in input("wall.rules") {
            w.insert([t[0] as usize, t[1] as usize, t[2] as usize], t[3]);
        }
        let mut ew = HashMap::new();
        for [i, p, q, u] in read::<[i32; 4]>("e4exact.bin") {
            let k = [i as usize, p as usize, q as usize];
            if let Some(a) = ew.insert(k, u as i64) {
                assert_eq!(a, u as i64);
            }
        }
        println!(
            "Duty {} overrides T {} W {} walls H {} E {}",
            b.len(),
            pt.len(),
            over.len(),
            w.len(),
            ew.len()
        );
        for i in 0..FOOT {
            let owner = d.a.who[i];
            let selected = d.a.selected[owner];
            let mark = d.a.q[i];
            let prev = d.a.q[d.a.prev[i]];
            if !selected && (mark || prev) {
                assert_eq!((o[2 * i], o[2 * i + 1]), (0, 0));
            }
            let g = |id| b.get(&(b'b', id)).copied().unwrap_or(0);
            if direct[i] {
                assert!(hot[owner]);
            } else {
                assert_eq!(g(710000000 + i), 0);
            }
            let x = g(740000000 + i);
            if x != 0 {
                assert!(x > 0 && hot[owner] && mark != prev);
            }
            if !selected {
                assert_eq!(g(600000000 + 2 * i), 0);
                assert_eq!(g(600000001 + 2 * i), 0);
            }
        }
        Self {
            z: AngleFees::load(d),
            y,
            p,
            coins,
            b,
            v,
            o,
            hot,
            direct,
            pt,
            over,
            h: hh,
            eh,
            ee,
            e37,
            ex,
            ei,
            e3,
            w,
            ew,
        }
    }
    fn grant(&self, h: usize, key: usize) -> i128 {
        self.b
            .get(&(if h == 0 { b'b' } else { b'e' }, key))
            .copied()
            .unwrap_or(0)
    }

    fn direct(&self, d: &Data, h: usize, i: usize, tri: bool) -> i128 {
        let mut t = BILL * UNIT;
        if self.hot[d.a.who[i]] {
            t += self.grant(h, i);
        } else if h == 1 {
            t += 1657500 * UNIT;
        }
        if h == 0 {
            if self.direct[i] {
                t += self.grant(0, 710000000 + i);
            }
            if tri {
                t -= 2 * self.grant(0, 740000000 + i);
            }
        }
        t
    }
    fn exterior(&self, d: &Data, i: usize, after: bool) -> i128 {
        let z = if d.a.selected[d.a.who[i]] {
            self.v[FOOT + i]
        } else {
            self.o[2 * i + 1]
        };
        signed(after) * z
    }
    fn ipay(&self, d: &Data, s: usize, h: usize, after: bool) -> i128 {
        let k = s * 2 + usize::from(after);
        let native = d.a.who[s];
        if h == 0 && !d.a.selected[native] {
            return 0;
        }
        let b = if h == 0 && self.b.contains_key(&(b'b', 600000000 + k)) {
            600000000
        } else {
            210000000
        };
        let mut v = self.grant(h, b + k);
        if !self.hot[native] {
            v += UNIT
                * i128::from(if h == 1 {
                    self.ee[58000000 + k] + self.e37[k]
                } else {
                    self.eh[58000000 + k]
                });
        }
        v
    }
    fn upay(&self, d: &Data, h: usize, k: usize, f: usize, l: usize, af: bool, br: bool) -> i128 {
        let [i, j, _] = d.edges[k / 2];
        let u = self.hot[d.a.who[i as usize]];
        let v = self.hot[d.a.who[j as usize]];
        let mut t = self.grant(
            h,
            if h == 0 && self.pt.contains_key(&k) {
                400000000 + k
            } else {
                300000000 + k
            },
        );
        if !u || !v {
            t += i128::from(if h == 1 {
                self.ee[k] - i32::from(u != v)
            } else {
                self.eh[k]
            }) * UNIT;
        }
        if h == 1 {
            t += UNIT
                * i128::from(
                    self.e37[2 * f + usize::from(!af)] + self.e37[2 * l + usize::from(!br)],
                );
        }
        t
    }
    fn tri_tolls(&self, d: &Data, ch: &Ch, key: Label, place: &Place, h: usize) -> i128 {
        let s = d.a.selected[d.a.who[place.u]];
        let t = d.a.selected[d.a.who[place.v]];
        if s && t {
            return self.coins.cost(d, ch, key);
        }
        if !s && !t {
            return 0;
        }
        let (i, after) = if s {
            (place.u, place.after)
        } else {
            (place.v, place.second)
        };
        let turn = if after { i } else { d.a.prev[i] };
        let mut val = self.coins.zfee(i, after, ilabel(d, turn, h * 3));
        if h == 1 {
            val += self.coins.xfee(i, after, NONE);
        }
        val
    }
    fn pair(
        &self,
        d: &Data,
        ch: &Ch,
        k: usize,
        bit: usize,
        mask: usize,
        angle: Option<i128>,
    ) -> i128 {
        let [s, t, g] = d.edges[k].map(|z| z as usize);
        let a = &d.a;
        let af = bit == 0;
        let br = af == (g >= 384);
        let i = if af { s } else { a.prev[s] };
        let j = if br { t } else { a.prev[t] };
        let key = [80, k, i, j, mask];
        let plan = place(d, key);
        let (f, l) = (plan.u, plan.v);
        let h = mask & 1;
        let e = mask >> 1;
        let order = signed(af);
        let x = i128::from(d.x[i] + d.x[j]);
        let raw = x + order * i128::from(d.price[k]);
        let z = angle.unwrap_or_else(|| {
            assert_eq!(mask, 3);
            2 * (self.exterior(d, f, !af) + self.exterior(d, l, !br))
        });
        let mut total = self.direct(d, h, f, !a.q[i]) + self.direct(d, e, l, !a.q[i])
            - 2 * (self.y[i] + self.y[j] + order * self.p[k])
            - z
            - self.z.for_key(d, key);
        if a.q[i] {
            let mut value = 2 * BILL;
            if mask == 0 {
                value += 547 + (-raw).max(0);
            } else {
                value += i128::from(mask.count_ones()) * (32700000 + 174166 + 758750) - raw;
                let (sel, flag) = if mask == 1 {
                    (l, if br { 4 } else { 8 })
                } else {
                    (f, if af { 4 } else { 8 })
                };
                if mask == 3 || self.ex[sel] & flag == 0 {
                    value += i128::from(mask.count_ones()) * 1100000;
                }
            }
            return total + value * D2;
        }
        assert_eq!(h, e);
        let [p, q] = d.dir[k];
        let adj = i128::from(
            d.cost(i as u32, if af { [p, 0] } else { [0, p] })
                + d.cost(j as u32, if br { [q, 0] } else { [0, q] }),
        ) - x;
        let uid = if g & 4 != 0 { 2 * k } else { 2 * k + bit };
        total += 2 * (self.upay(d, h, uid, f, l, af, br) - self.tri_tolls(d, ch, key, &plan, h));
        if h == 1 {
            return total + D2 * (ARM + adj.max(-raw) + i128::from(self.e3[uid]) + 174166);
        }
        let mut r = i128::from(self.h[2 * k + bit]) * MULT;
        if let Some(&u) = self.pt.get(&uid) {
            r = r.min((i128::from(u) + 30000000) * UNIT);
        }
        total + 2 * ((ARM + adj) * UNIT).max(r - (30000000 + raw) * UNIT)
    }
    fn single(
        &self,
        d: &Data,
        ch: &Ch,
        i: usize,
        mask: usize,
        reach: usize,
        angle: Option<i128>,
    ) -> i128 {
        let a = &d.a;
        let j = a.next[i];
        let h = mask & 1;
        let k = mask >> 1;
        let mut key = ilabel(d, i, mask);
        key[4] = reach;
        let mut total = self.direct(d, h, i, !a.q[i]) + self.direct(d, k, j, !a.q[i])
            - 2 * self.y[i]
            - self.z.for_key(d, key);
        let x = i128::from(d.x[i]);
        let z = angle.unwrap_or_else(|| {
            assert_eq!(mask, 3);
            2 * (self.exterior(d, i, true) + self.exterior(d, j, false))
        });
        total -= z;
        if a.q[i] {
            return total
                + D2 * if mask == 0 {
                    (-x).max(0)
                } else {
                    (16350000 + 1030000 + 87083) * i128::from(mask.count_ones()) - x
                };
        }
        total += 2
            * (self.ipay(d, i, h, true) + self.ipay(d, j, k, false) - self.coins.cost(d, ch, key));
        if (i, mask) == (34371, 2) {
            total -= 2 * self.grant(0, 700000000);
        }
        if (i, mask) == (20865, 1) {
            total -= 2 * self.grant(0, 700000001);
        }
        if mask != 0 {
            let floor = (ARM + (-x).max(0)) * 2;
            let value = if mask == 3 {
                4 * (ARM + x.max(0)) - 2 * x
            } else {
                (2 * ARM + x.max(0)).min(8200000) + 2 * (ARM + x.max(0) - x)
            };
            let granted = mask == 3
                || (mask == 1 && self.ex[j] & 1 == 0)
                || (mask == 2 && self.ex[i] & 2 == 0);
            let extra = i128::from(mask.count_ones())
                * (174166 + 758750 + if granted { 1100000 } else { 0 });
            total += value.max(floor) * UNIT + (i128::from(self.ei[i][mask]) + extra) * D2;
        }
        total
    }
    fn wall(
        &self,
        d: &Data,
        ch: &Ch,
        i: usize,
        p: usize,
        q: usize,
        h: usize,
        angle: Option<i128>,
    ) -> i128 {
        let key = [87, i, p, q, h];
        let t = place(d, key);
        let (u, v) = (t.u, t.v);
        let (_, i0, g0) = d.mate(p as u32);
        let (_, i1, g1) = d.mate(q as u32);
        let k = if g0 < 48 { u } else { i0 };
        let l = if g1 < 48 { i1 } else { v };
        let fee = |j: usize| signed(j % 2 == 0 || d.edges[j / 2][2] >= 384);
        let angle = angle.unwrap_or_else(|| {
            assert_eq!(h, 1);
            2 * (self.exterior(d, u, t.after) + self.exterior(d, v, t.second))
        });
        let total = self.direct(d, h, u, false) + self.direct(d, h, v, false)
            - self.z.for_key(d, key)
            - angle;
        let mut gross = BILL * UNIT - self.y[i] - self.y[k] - self.y[l] - fee(p) * self.p[p / 2]
            + fee(q) * self.p[q / 2]
            - self.coins.cost(d, ch, key);
        let id = [i, p, q];
        if h == 0 {
            if let Some(&(b, r)) = self.over.get(&id) {
                gross += self.grant(0, b) + (547 + i128::from(r)) * UNIT;
            } else {
                let r = self.w[&id];
                assert!(r >= 0);
                gross += (547 + i128::from(r)) * UNIT;
            }
        } else {
            let y0 = i128::from(d.x[i] + d.x[k] + d.x[l]) + fee(p) * i128::from(d.price[p / 2])
                - fee(q) * i128::from(d.price[q / 2]);
            gross += (32700000 + 174166 + i128::from(self.ew[&id]) - y0) * UNIT;
        }
        total + 2 * gross
    }
}
const VOID: i128 = -(1i128 << 120);
fn scan(name: &str, mut read: impl FnMut([usize; 4], i128)) {
    let f = std::fs::read(name).unwrap();
    assert_eq!(f.len() % 32, 0);
    for r in f.chunks_exact(32) {
        let k = <[u32; 4] as Decode>::get(r).map(|z| z as usize);
        let v = i128::from_le_bytes(r[16..].try_into().unwrap());
        read(k, v);
    }
}
fn main() {
    std::env::set_current_dir(std::env::args().nth(1).unwrap()).unwrap();
    let d = Data::build();
    let a = &d.a;
    let ch = Ch::build();
    let c = Paid::new(&d);
    c.coins.verify(&d, &ch);
    let mut seen = vec![0u8; d.edges.len() * 2];
    let mut single = vec![0u8; FOOT];
    let mut stats = Measure::default();
    let mut miss = [0usize; 8];
    let kind = |s: usize| usize::from(a.selected[a.who[s]]);
    let pairname = |name: &[&'static str], k: usize| {
        let [u, v, _] = d.edges[k];
        name[kind(u as usize) + kind(v as usize)]
    };

    for p in ["radial.pwb", "radial.iq", "radial.hh"] {
        scan(p, |[ty, k, r, s], val| {
            let key = [ty, k, r, s, 0];
            match ty {
                87 => {
                    if val == VOID {
                        miss[0] += 1;
                        return;
                    }
                    let id = [k, r, s];
                    if c.w.get(&id).is_none_or(|&x| x < 0) && !c.over.contains_key(&id) {
                        miss[1] += 1;
                        return;
                    }
                    stats.check("W-H", key, c.wall(&d, &ch, k, r, s, 0, Some(val)));
                }
                80 => {
                    let bit = 1 << s;
                    let adr = 2 * k + r;
                    assert_eq!(seen[adr] & bit, 0, "{key:?}");
                    seen[adr] |= bit;
                    if val == VOID {
                        miss[2] += 1;
                        return;
                    }
                    let mark = (d.edges[k][2] >> (1 - r)) & 1 != 0;
                    let f = if mark {
                        let n = if kind(d.edges[k][0] as usize) + kind(d.edges[k][1] as usize) == 1
                        {
                            "Mq"
                        } else {
                            "P4"
                        };
                        format!("{n}-{s}")
                    } else {
                        assert_eq!(s, 0);
                        pairname(&["OO-H", "Mt-H", "P3-H"], k).to_string()
                    };
                    stats.check(&f, key, c.pair(&d, &ch, k, r, s, Some(val)));
                }
                73 => {
                    single[k] |= 1 << r;
                    if val == VOID {
                        miss[3] += 1;
                        return;
                    }
                    let f = format!(
                        "{}{}-{r}",
                        if kind(k) == 1 { "I" } else { "O" },
                        if a.q[k] { "4" } else { "3" }
                    );
                    stats.check(&f, key, c.single(&d, &ch, k, r, s, Some(val)));
                }
                _ => panic!(),
            }
        });
    }
    let old = read::<[i64; 2]>("wide.sides");
    let q2 = read::<[i32; 5]>("q2expanded.bin");
    let qe = read::<[i32; 4]>("q139.bin");
    assert_eq!(q2.len(), qe.len());
    for ([addr, w0, w1, w2, w3], [k, r0, r1, r2]) in q2.into_iter().zip(qe) {
        let eid = addr as usize / 2;
        let bit = addr as usize % 2;
        assert_eq!(addr, k);
        let [a, b, _] = d.edges[eid];
        let sel = kind(a as usize) + kind(b as usize);
        for (mask, (w, r)) in [w0, w1, w2, w3]
            .into_iter()
            .zip([r0, r1, r2, 0])
            .enumerate()
        {
            if w == 0 {
                continue;
            }
            if seen[addr as usize] & (1 << mask) != 0 {
                continue;
            }
            if sel > 0 {
                miss[4] += 1;
                continue;
            }
            let angle = -(w + r) as i128 * D2;
            stats.check(
                "OO-Q",
                [80, eid, bit, mask, 0],
                c.pair(&d, &ch, eid, bit, mask, Some(angle)),
            );
        }
    }
    for (k, &[u, v, g]) in d.edges.iter().enumerate().skip(1) {
        if old[k][0] == i64::MAX {
            continue;
        }
        let (u, v, g) = (u as usize, v as usize, g as usize);
        let ns = kind(u) + kind(v);
        for bit in 0..2 {
            let key = [80, k, bit, 3, 0];
            let af = bit == 0;
            let br = af == (g >= 384);
            if g & (2 >> bit) == 0 {
                if seen[2 * k + bit] & 1 == 0 && c.h[2 * k + bit] < 1 << 59 {
                    if ns != 0 {
                        miss[5] += 1;
                    } else {
                        stats.check(
                            "OO-H-passive",
                            [80, k, bit, 0, 0],
                            c.pair(&d, &ch, k, bit, 0, Some(0)),
                        );
                    }
                }
                if seen[2 * k + bit] & 8 == 0 {
                    stats.check(
                        pairname(&["OO-E", "Mt-E", "P3-E"], k),
                        key,
                        c.pair(&d, &ch, k, bit, 3, None),
                    );
                }
            } else {
                let q = |i: usize, t: bool| {
                    if kind(i) == 1 {
                        c.v[2 * FOOT + i * 2 + usize::from(t)]
                    } else {
                        33000000 * UNIT
                    }
                };
                stats.check(
                    "Long-contact",
                    key,
                    2 * (q(u, af) + q(v, br) - signed(af) * c.p[k]),
                );
            }
        }
    }

    for [ty, i, p, q, h, _, _] in read::<[i32; 7]>("obs.bin") {
        if ty == 87 && h == 1 {
            let (i, p, q) = (i as usize, p as usize, q as usize);
            stats.check("W-E", [87, i, p, q, 1], c.wall(&d, &ch, i, p, q, 1, None));
        }
    }
    let mut wild = vec![0i64; 2 * FOOT];
    let mut present = vec![false; 2 * FOOT];
    let bands = "bands.txt";
    for t in input(&bands) {
        if t[2..8].iter().all(|&x| x == 1296) {
            let j = 2 * t[0] as usize + t[1] as usize;
            assert!(!present[j]);
            present[j] = true;
            wild[j] = t[8];
        }
    }
    let vh = read::<i64>("valHHfull.bin");
    for i in 0..FOOT {
        let j = a.next[i];
        let sel = kind(i);
        if a.q[i] {
            let mut sum = c.y[i];
            for (s, up) in [(i, true), (j, false)] {
                let q = if sel == 1 {
                    c.v[2 * FOOT + 2 * s + usize::from(up)]
                } else {
                    33000000 * UNIT
                };
                sum += q;
                let k = [101, s, usize::from(up), 0, 0];
                let index = 2 * s + usize::from(up);
                if sel == 1 {
                    assert!(present[index]);
                }
                let upper = wild[index];
                if upper != i64::MIN {
                    stats.check(
                        "Long-H",
                        [104, s, usize::from(up), 0, 0],
                        c.direct(&d, 0, s, false) + 2 * q - i128::from(upper) * (D2 / DEN),
                    );
                }
                stats.check(
                    "Long-E",
                    k,
                    c.direct(&d, 1, s, false) + 2 * (q - c.exterior(&d, s, up))
                        - c.z.for_key(&d, k),
                );
            }
            stats.check("Long-I", [76, i, 0, 0, 0], 2 * (67000000 * UNIT - sum));
        }
        for mask in 0..4 {
            if single[i] & (1 << mask) != 0 {
                continue;
            }
            if sel != 0 {
                miss[6] += 1;
                continue;
            }
            let angle = if mask == 0 && !a.q[i] {
                -2 * (i128::from(vh[i]) * MULT).max((ARM + (-i128::from(d.x[i])).max(0)) * UNIT)
            } else {
                0
            };
            let res = c.single(&d, &ch, i, mask, 0, Some(angle));
            stats.check(
                if a.q[i] { "O4-passive" } else { "O3-passive" },
                [73, i, mask, 0, 0],
                res,
            );
        }
    }
    println!("impossible WH {} P {} I {}", miss[0], miss[2], miss[3]);
    println!(
        "unlisted WH={} P4={} P3H={} I={}",
        miss[1], miss[4], miss[5], miss[6]
    );
    stats.report();

    assert_eq!([miss[1], miss[4], miss[5], miss[6]], [0; 4]);
    assert!(stats.0.values().all(|r| r.2 == 0));
    println!("PASS");
}
