// D4 prices from the end formula. Expand the unary prices in all literal frames.
const T: I = 45737200000;
const Q: I = 87041200000;
const L: I = 2782000000;
const U: I = 2395008;
const B0: I = 85 * (D / 1000);
const TOLL: I = 38 * (D / 1000);
#[derive(Default)]
struct Angular {
    e: HashMap<Key, I>,
    g: HashMap<Key, I>,
    d: HashMap<Key, I>,
    y: HashMap<Angle, I>,
    b: HashMap<Angle, I>,
    n: HashMap<Angle, I>,
    h: HashMap<(i64, Bill), I>,
    v: HashMap<WK, I>,
    active: HashMap<Vec<u16>, (I, I, I)>,
}
fn lines(k: &str) -> impl Iterator<Item = String> {
    BufReader::new(File::open(k).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn wk(m: &Map, k: WK) -> WK {
    m.best[first(k[0])]
        .iter()
        .map(|&i| k.map(|t| act(m, t, i)))
        .min()
        .unwrap()
}
fn exact_insert<K: Eq + std::hash::Hash>(map: &mut HashMap<K, I>, k: K, v: I) {
    if let Some(a) = map.insert(k, v) {
        assert_eq!(a, v);
    }
}
impl Angular {
    fn new(m: &Map) -> Self {
        let mut s = Self::default();
        for (i, l) in lines("active").enumerate() {
            let mut it = l.split_ascii_whitespace();
            let tag = it.next().unwrap().parse().unwrap();
            let s0 = it.next().unwrap().parse().unwrap();
            let w = it.map(|x| x.parse().unwrap()).collect::<Vec<u16>>();
            assert!(tag >= 0 && s0 < B0 * (w.len() / 2) as i64);
            assert!(s.active.insert(w, (tag, i as i64, s0)).is_none());
        }
        for name0 in ["owners", "angles", "extra", "marks"] {
            for l in lines(name0) {
                let mut it = l.split_ascii_whitespace();
                let c = it.next().unwrap();
                let value = it.next().unwrap().parse::<i64>().unwrap();
                let tag = if c == "H" {
                    it.next().unwrap().parse().unwrap()
                } else {
                    0
                };
                let mut next = || {
                    let k = fields::<6>(&mut it);
                    assert!(
                        k[1] < BL
                            && k[4] == m.d.inv[k[1] as usize]
                            && (k[0] == BL) == (k[5] == BL)
                            && (k[2] == BL) == (k[3] == BL)
                    );
                    k
                };
                match c {
                    "E" | "G" | "D" => {
                        let t = next();
                        if c == "D" {
                            assert!(t[0] == BL && t[2] == BL && value >= 0);
                        }
                        for i in 0..48 {
                            let e = act(m, t, i);
                            let j = flip(&m.d, e);
                            match c {
                                "E" => {
                                    for a in [e, j] {
                                        exact_insert(&mut s.e, a, value);
                                        exact_insert(&mut s.e, ex(a), -value);
                                    }
                                }
                                "G" => {
                                    exact_insert(&mut s.g, e, value);
                                    exact_insert(&mut s.g, j, -value);
                                }
                                _ => {
                                    exact_insert(&mut s.d, e, value);
                                    exact_insert(&mut s.d, j, value);
                                }
                            }
                        }
                    }
                    "Y" | "Q" | "B" => {
                        let pair = [next(), next()];
                        let [u, v] = pair;
                        assert_eq!(u[0] == BL, c != "Y");
                        assert_eq!(v[0] == BL, c != "Y");
                        if c == "Y" {
                            assert_eq!([u[4], u[5], u[0]], [v[0], v[1], m.d.inv[v[5] as usize]]);
                        }
                        let target = match c {
                            "Y" => &mut s.y,
                            "B" => &mut s.b,
                            _ => &mut s.n,
                        };
                        assert!(target.insert(angle(m, pair), value).is_none());
                    }
                    "H" => {
                        let k = [next(), next(), next(), next()];
                        assert!(s.h.insert((tag, rbill(m, k)), value).is_none());
                    }
                    "V" => {
                        let k = [next(), next(), next()];
                        assert_eq!(k[0][2], BL);
                        assert!(s.v.insert(wk(m, k), value).is_none());
                    }
                    _ => panic!(),
                }
                assert!(it.next().is_none());
            }
        }
        s
    }
    fn guard(&self, m: &Map) {
        let all = self
            .e
            .keys()
            .chain(self.g.keys())
            .chain(self.d.keys())
            .copied()
            .collect::<HashSet<_>>();
        let amt = |k: Key| B0 + get(&self.e, k) - get(&self.g, k) - 2 * get(&self.d, k);
        let mut marks = B0 - TOLL;
        let mut tri = HashMap::<[W; 3], I>::new();
        for &k in &all {
            let v = amt(k);
            if k[2] == BL {
                marks = marks.min(v - TOLL);
            } else {
                let t = [k[1], k[2], k[3]];
                let n = tri.entry(t).or_insert(B0);
                *n = (*n).min(v);
            }
        }
        let mut no_y = 2 * B0;
        for (&[x, y, z], &v) in &tri {
            let opposite = [
                m.d.rev[y as usize],
                m.d.rev[x as usize],
                m.d.swp[z as usize],
            ];
            no_y = no_y.min(v + tri.get(&opposite).copied().unwrap_or(B0));
        }
        let both = |map: &HashMap<Angle, I>, toll: I| {
            let mut lo = 2 * B0;
            for (&k, &p) in map {
                for [u, v] in [k, refl(m, k)] {
                    lo = lo.min(amt(ex(u)) + amt(flip(&m.d, v)) - 2 * (p + toll));
                }
            }
            lo
        };
        let yes_y = both(&self.y, 0);
        let yes_b = both(&self.b, TOLL);
        let guard = (-2 * marks).max(-yes_y).max(-yes_b).max(-no_y);
        println!("Guard literal records {} E/G/D {:?} groups {} extrema {marks} {yes_b} {yes_y} {no_y} exact integral needed {}",all.len(),[self.e.len(),self.g.len(),self.d.len()],tri.len(),(guard+1)/2);
        assert!(guard <= 2 * 8376620000);
        for r in [95_000, 125_000, 140_000, 140_175] {
            let floor = 12 * ((r - 85_000) * (D / 1_000_000) - 8_376_620_000) - (4 * T).max(3 * Q);
            println!("cut {r} floor {} remainder {}", floor / U, floor % U);
        }
        let base = 12 * (TAU - B0 - 8_376_620_000) - (4 * T).max(3 * Q);
        assert!(base >= 55_024_001 * U);
        assert_eq!(i128::from(12 * EXTRA), 2 * CALL_CAP * i128::from(U));
        for d in 4..=24 {
            for n in 0..=d {
                let rate = base * d + 12 * EXTRA * n;
                assert!(rate >= 55_000_000 * U * d);
                let reserve = rate + 2_508_000 * U - 55_127_667 * U * d;
                assert!(i128::from(reserve) >= 2 * CALL_CAP * i128::from(n * U));
            }
        }
    }
    fn score(&self, m: &Map, w: &[u16], s0: i64, tag: i64) -> (i64, i64) {
        let n = w.len() / 2;
        let mut e = [VOID; 24];
        let mut cnt = 0;
        for i in 0..n {
            let k = (i + n - 1) % n;
            let x = w[2 * i];
            let y = w[2 * i + 1];
            let z = w[2 * k + 1];
            e[i] = [
                if z == BL { BL } else { w[2 * k] },
                x,
                if y == BL { BL } else { w[2 * ((i + 1) % n)] },
                y,
                m.d.inv[x as usize],
                if z == BL { BL } else { m.d.inv[z as usize] },
            ];
        }
        let mut value = 12 * s0;
        for i in 0..n {
            let a = e[i];
            let u = ex(a);
            let v = e[(i + 1) % n];
            let l = e[(i + n - 1) % n];
            let r = e[(i + 2) % n];
            let step = [u, v];
            value += 12 * get(&self.e, a);
            if a[0] == BL && a[2] == BL {
                if tag >= 0 {
                    value -= 6 * L
                        + 12 * (get(&self.v, wk(m, [u, v, l]))
                            + get(&self.v, wk(m, [rev(m, a), rev(m, ex(l)), flip(&m.d, v)])));
                } else {
                    value -= 24 * get(&self.d, a);
                }
            }
            if u[0] == BL {
                cnt += 1;
                value -= 3 * Q;
                value += 12
                    * if tag >= 0 {
                        get(&self.n, angle(m, step))
                    } else {
                        -TOLL - get(&self.b, angle(m, step))
                    };
            } else {
                value -= 4 * T;
                value += 12
                    * if tag >= 0 {
                        get(&self.h, (tag, rbill(m, [l, u, v, r])))
                    } else {
                        -get(&self.y, angle(m, step))
                    };
            }
        }
        (value, cnt)
    }
}

use std::io::Write;
fn classify(m: &Map, f: &Angular, tasks: &Distinguished, anchored: &mut Anchored) {
    let mut tests = Incidences::default();
    let mut sets = vec![];
    let mut nprev = -1;
    for file in ["below", "high"] {
        let mut h = HashMap::new();
        for l in lines(file) {
            let mut it = l.split_ascii_whitespace();
            let head: [i64; 5] =
                std::array::from_fn(|_| it.next().unwrap().parse::<i64>().unwrap());
            let w = it.map(|i| i.parse::<W>().unwrap()).collect::<Vec<W>>();
            assert!(h.insert(w, head).is_none());
            if file == "high" {
                assert!(head[3] > nprev);
                nprev = head[3];
            }
        }
        sets.push(h);
    }
    let mut ex = std::io::BufWriter::new(File::create("ex140.txt").unwrap());
    let mut seen = HashSet::with_capacity(16_000_000);
    let mut cnt = [[0i64; 6]; 4];
    let mut lowrate = [i64::MAX; 5];
    let mut extmin = [i64::MAX; 25];
    let mut eq = [0i64; 8];
    let mut close = [(i64::MAX, i64::MAX); 8];
    let mut outside = std::collections::BTreeMap::new();
    let mut extra = 0;
    let mut degrees = [0usize; 25];
    let mut unique = vec![];
    let mut act = 0;
    let mut nested = [0i64; 5];
    let mut tags = HashSet::new();
    for l in lines("register") {
        let mut it = l.split_ascii_whitespace();
        let s = it.next().unwrap().parse::<I>().unwrap();
        let w = it.map(|x| x.parse::<W>().unwrap()).collect::<Vec<W>>();
        assert!(w.len() % 2 == 0 && (8..=48).contains(&w.len()));
        let d = w.len() as i64 / 2;
        let (tag, id, s0) = f.active.get(&w).copied().unwrap_or((-1, -1, s));
        assert_eq!(s, s0);
        degrees[d as usize] += 1;
        if tag >= 0 {
            act += 1;
            tags.insert(tag);
        }
        let (score, marks) = f.score(m, &w, s0, tag);
        tests.check(m, tasks, anchored, &w, s0);
        let y = score.div_euclid(U * d);
        let c = if y < 9650000 {
            0
        } else if y < 39000000 {
            1
        } else if y < 55000000 {
            2
        } else {
            3
        };
        if s >= 140 * (D / 1000) * d {
            assert!(c == 3 && tag < 0);
            extra += 1;
            lowrate[4] = lowrate[4].min(y);
        }
        if c < 2 {
            assert!(s < [95, 125][c] * (D / 1000) * d);
            assert_eq!(
                sets[c].remove(&w).unwrap(),
                [score, tag, id, nested[c + 1], s0]
            );
        }
        if c == 2 {
            writeln!(ex, "{score} {tag} {id} -1 {l}").unwrap();
        }
        if c >= 2 {
            if tag >= 0 {
                assert!(outside.insert(id, format!("0 {tag} {id} 0 {l}")).is_none());
            }
            let base = if c == 2 { score } else { 54849001 * U * d };
            let profit = score - base + (2508000 - 104500 * d - 174166 * d) * U;
            assert!(profit >= 0);
            extmin[d as usize] = extmin[d as usize].min(profit);
            if c >= 3 && tag >= 0 {
                unique.push((tag, id, s0, y));
            }
        }
        cnt[c][usize::from(tag >= 0)] += 1;
        cnt[c][2] += d;
        cnt[c][3] += marks;
        for i in 0..d as usize {
            let a = w[2 * i + 1] == BL;
            let b = w[2 * ((i + 1) % d as usize) + 1] == BL;
            cnt[c][4] += i64::from(a && b);
            cnt[c][5] += i64::from(!a && !b);
        }
        lowrate[c] = lowrate[c].min(y);
        for (i, diff) in [85_000, 95_000, 125_000, 140_000, 140_175]
            .map(|r| s - r * (D / 1_000_000) * d)
            .into_iter()
            .chain([9650000, 39000000, 55000000].map(|r| score - r * U * d))
            .enumerate()
        {
            if diff == 0 {
                eq[i] += 1;
            }
            if diff < 0 {
                if i < 5 {
                    nested[i] += 1;
                }
                close[i].0 = close[i].0.min(-diff);
            } else {
                close[i].1 = close[i].1.min(diff);
            }
        }
        assert!(seen.insert(w));
    }
    ex.flush().unwrap();
    let mut stream = std::io::BufWriter::new(File::create("outside-active.txt").unwrap());
    assert_eq!(outside.len(), 231);
    for row in outside.into_values() {
        writeln!(stream, "{row}").unwrap();
    }
    stream.flush().unwrap();
    println!(
        "Weighted register {} nested {nested:?} active {act} tags {}",
        seen.len(),
        tags.len()
    );
    println!("Degrees {degrees:?}");
    println!("Counts [cold, active, slots, marks, between marks, between triangles] {cnt:?}");
    println!("Minimum rates by class and beyond 140 {lowrate:?}");
    println!("Cut equalities {eq:?}");
    for (i, (below, above)) in close.into_iter().enumerate() {
        let show = |v: i64| {
            if v == i64::MAX {
                "none".into()
            } else {
                v.to_string()
            }
        };
        println!(
            "Cut {i} nearest below {} at or above {}",
            show(below),
            show(above)
        );
    }
    println!("Remaining active {unique:?}, extra rows {extra}");
    println!("reserve minimum numerators d4..d11 {:?}", &extmin[4..=11]);
    assert_eq!(act, f.active.len());
    assert_eq!(tags.len(), 14487);
    assert!(sets.iter().all(|h| h.is_empty()));
    assert_eq!(nested, [3193929, 4404885, 10441830, 15578986, 15650803]);
    assert_eq!(cnt[0], [12343, 91947, 654907, 37489, 5076, 585005]);
    assert_eq!(cnt[1], [457266, 84764, 3463089, 241968, 18737, 2997890]);
    assert_eq!(cnt[2], [638778, 230, 4117892, 279178, 16282, 3575818]);
    assert_eq!(cnt[3], [14370080, 1, 96137504, 6507493, 279989, 83402507]);
    assert_eq!(extra, 76423);
    assert!(anchored.is_empty());
    tests.report();
    assert_eq!(unique.len(), 1);
}

use std::collections::BTreeMap;
fn raw_bounds() {
    const D: i64 = 199584000000000;
    let mut t = BTreeMap::<String, (i64, i64, usize)>::new();
    for f in ["q", "prices"] {
        for (i, l) in BufReader::new(File::open(f).unwrap()).lines().enumerate() {
            let l = l.unwrap();
            let a = l.split_ascii_whitespace().collect::<Vec<_>>();
            if f == "q" && i == 0 {
                assert_eq!(a, ["7200000000"]);
                continue;
            }
            let (k, v) = if f == "q" {
                assert_eq!(a.len(), 7);
                ("q", a[6].parse::<i64>().unwrap() * 27720)
            } else {
                (a[0], a[1].parse::<i64>().unwrap())
            };
            assert!(v.abs() < if k == "E" || k == "q" { 2 * D } else { D });
            let p = t.entry(k.into()).or_insert((i64::MAX, i64::MIN, 0));
            p.0 = p.0.min(v);
            p.1 = p.1.max(v);
            p.2 += 1;
        }
    }
    println!("raw {t:?}");
    assert!(t["A"].1 < D && t["Q"].1 < D && t["A"].0 > -D);
    let safety = 25 * (16 + 11) * D;
    assert!(safety < 1i64 << 59);
    println!("25*27D upper {safety} vs 2^59 {}", 1i64 << 59);
}
