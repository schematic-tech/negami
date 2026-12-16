const UNIT: I = 2395008;
type Arms = HashMap<Key, Vec<(Key, u8)>>;
fn marks(s: &str, d: &Dict) -> Vec<WK> {
    let data = s
        .split_ascii_whitespace()
        .skip(5)
        .map(|u| u.parse::<W>().unwrap())
        .collect::<Vec<_>>();
    let t = data.iter().step_by(2).copied().collect::<Vec<_>>();
    let y = data[1..].iter().step_by(2).copied().collect::<Vec<_>>();
    wings(d, &t, &y)
}
fn getrows(name: &str) -> impl Iterator<Item = String> {
    BufReader::new(File::open(name).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn relabel(m: &Map, e: Key, g: usize) -> Key {
    act(m, if g >= 48 { flip(&m.d, e) } else { e }, g % 48)
}
fn load(dir: &str, m: &Map) -> (Arms, Arms, HashSet<Angle>, Vec<(WK, bool)>) {
    let mut high = HashMap::<Angle, u8>::new();
    let mut low = vec![];
    let mut seen = HashSet::new();
    for f in ["below", "high.txt"] {
        for l in getrows(&format!("{dir}/{f}")) {
            let tag = l
                .split_ascii_whitespace()
                .nth(1)
                .unwrap()
                .parse::<i32>()
                .unwrap();
            let raw = marks(&l, &m.d);
            if tag >= 0 {
                seen.insert(
                    l.split_ascii_whitespace()
                        .skip(5)
                        .map(|u| u.parse::<W>().unwrap())
                        .collect::<Vec<_>>(),
                );
            }
            if f == "below" {
                for t in raw {
                    low.push((t, tag >= 0));
                }
            } else {
                for [e, _, v] in raw {
                    if e[2] == BL {
                        *high.entry(angle(m, [ex(e), v])).or_default() |= 1u8 << u8::from(tag >= 0);
                    }
                }
            }
        }
    }
    assert_eq!(low.len(), 654907);
    let mut ht = HashSet::new();
    let mut n = 0usize;
    for l in getrows(&format!("{dir}/active")) {
        let tag = l
            .split_ascii_whitespace()
            .skip(2)
            .map(|u| u.parse::<W>().unwrap())
            .collect::<Vec<_>>();
        if seen.contains(&tag) {
            continue;
        }
        n += 1;
        for [e, _, v] in marks(&format!("0 0 0 {l}"), &m.d) {
            if e[2] == BL {
                ht.insert(angle(m, [ex(e), v]));
            }
        }
    }
    assert_eq!(n, 231);
    println!(
        "seen{} extra active{} marks{} H{}",
        seen.len(),
        n,
        ht.len(),
        high.len()
    );
    let mut a = Arms::new();
    let mut b = Arms::new();
    for ([i, j], s) in high {
        for g in 0..96 {
            let (p, q) = if g < 48 { (ex(i), j) } else { (j, ex(i)) };
            let p = relabel(m, p, g);
            let q = relabel(m, q, g);
            a.entry(p).or_default().push((q, s));
            b.entry(q).or_default().push((ex(p), s));
        }
    }
    for h in [&mut a, &mut b] {
        for v in h.values_mut() {
            v.sort_unstable();
            v.dedup();
        }
    }
    (a, b, ht, low)
}
struct Rooms<'a> {
    m: &'a Map,
    q: &'a Terms,
    path: &'a Path,
    f: &'a Offers,
    base: HashMap<[Key; 2], [I; 2]>,
    r: HashMap<[Key; 3], [I; 2]>,
}
impl Rooms<'_> {
    fn price(&mut self, x: [Key; 4], status: [u8; 4]) -> I {
        let m = self.m;
        let f = self.f;
        let q = self.q;
        let path = self.path;
        let mut res = QLOSS;
        for j in 0..4 {
            let [a, b, c] = [x[j], x[(j + 1) % 4], x[(j + 3) % 4]];
            let z = self.base.entry([a, b]).or_insert_with(|| {
                let k = angle(m, [a, b]);
                let base = base_step(m, q, path, a, b);
                [base - TOLL - get(&f.b1, k), base + get(&f.q, k)]
            });
            let w = self.r.entry([a, b, c]).or_insert_with(|| {
                let root = roleq(m, [a, b, c]);
                let y = get(&q.zz, root);
                [y, y + get(&f.r, root)]
            });
            res -= z[status[j] as K] + w[(status[j] & status[(j + 3) % 4]) as K];
        }
        res * 12
    }
}
type Memo = HashMap<([Key; 3], u8), [i32; 4]>;

const BND: i32 = 15849001;
type Tapes = HashMap<Key, Vec<(Key, u8, i32)>>;
fn extra(dir: &str, m: &Map) -> (Tapes, Tapes) {
    let mut pairs = HashMap::<(Angle, u8), i32>::new();
    let mut count = 0;
    let mut activated = 0;
    for row in getrows(&format!("{dir}/ex140.txt")) {
        let mut f = row.split_ascii_whitespace();
        let score = f.next().unwrap().parse::<i64>().unwrap();
        let active = f.next().unwrap().parse::<i32>().unwrap() >= 0;
        let items = marks(&row, &m.d);
        let val = score / UNIT / (items.len() as i64) - 39000000;
        assert!(val >= 0);
        let cost = val.min(BND as i64) as i32;
        count += 1;
        activated += usize::from(active);
        for [e, _, h] in items {
            if e[2] != BL {
                continue;
            }
            let k = (angle(m, [ex(e), h]), active as u8);
            let v = pairs.entry(k).or_insert(cost);
            *v = (*v).min(cost);
        }
    }
    assert_eq!(count, 639008);
    assert_eq!(activated, 230);
    println!("ext {count} act {activated} classes{}", pairs.len());
    let mut f = Tapes::new();
    let mut b = Tapes::new();
    for (([l, h], z), val) in pairs {
        for g in 0..96 {
            let (x, y) = if g < 48 { (ex(l), h) } else { (h, ex(l)) };
            let x = relabel(m, x, g);
            let y = relabel(m, y, g);
            f.entry(x).or_default().push((y, 1 << z, val));
            b.entry(y).or_default().push((ex(x), 1 << z, val));
        }
    }
    for t in [&mut f, &mut b] {
        for row in t.values_mut() {
            row.sort_unstable();
            row.dedup();
        }
    }
    (f, b)
}
fn lookup(
    fa: &Tapes,
    fb: &Tapes,
    fits: &HashSet<[u16; 4]>,
    a: &Arms,
    b: &Arms,
    hot: &HashSet<Angle>,
    r: &mut Rooms<'_>,
    u: Key,
    v: Key,
    t: Key,
    first: u8,
    last: u8,
    neg: &mut [I; 4],
) -> [i32; 4] {
    let m = r.m;
    let left = ex(v);
    let mut result = [i32::MAX, i32::MAX, i32::MAX, 2 * BND];
    let mut compare = |e: Key, s: u8, h: u8, c: K, plus: i32| {
        for j in 0..2 {
            if s >> j & 1 == 0 {
                continue;
            }
            for k in 0..2 {
                if h >> k & 1 == 0 {
                    continue;
                }
                let z = r.price([u, v, e, t], [first, j, k, last]);
                assert!(z >= 0);
                neg[c] = neg[c].min(z);
                let gain = (z / UNIT).max(0).min(1000000000) as i32 + plus;
                result[c] = result[c].min(gain);
            }
        }
    };

    if let (Some(aa), Some(bb)) = (a.get(&left), b.get(&t)) {
        let (w, z, order) = if aa.len() < bb.len() {
            (aa, bb, false)
        } else {
            (bb, aa, true)
        };
        for &(e, c) in w {
            let k = z.partition_point(|i| i.0 < e);
            if k < z.len() && z[k].0 == e {
                let d = z[k].1;
                let (s, h) = if order { (d, c) } else { (c, d) };
                compare(e, s, h, 0, 0);
            }
        }
    }

    let possible = |l: Key, h: Key| -> bool { fits.contains(&[l[0], l[1], h[1], h[2]]) };
    if let Some(arm) = a.get(&left) {
        for &(e, s) in arm {
            if !possible(ex(e), t) {
                continue;
            }
            let h = if hot.contains(&angle(m, [e, t])) {
                3
            } else {
                1
            };
            compare(e, s, h, 2, BND);
        }
    }
    if let Some(arm) = b.get(&t) {
        for &(e, h) in arm {
            if !possible(left, e) {
                continue;
            }
            let s = if hot.contains(&angle(m, [v, e])) {
                3
            } else {
                1
            };
            compare(e, s, h, 1, BND);
        }
    }

    if let Some(l) = fa.get(&left) {
        for &(e, s, z1) in l {
            if !possible(ex(e), t) {
                continue;
            }
            if let Some(c) = b.get(&t) {
                let idx = c.partition_point(|q| q.0 < e);
                if idx < c.len() && c[idx].0 == e {
                    compare(e, s, c[idx].1, 1, z1);
                }
            }
            let h = if hot.contains(&angle(m, [e, t])) {
                3
            } else {
                1
            };
            compare(e, s, h, 3, z1 + BND);
            if let Some(c) = fb.get(&t) {
                let mut idx = c.partition_point(|q| q.0 < e);
                while idx < c.len() && c[idx].0 == e {
                    compare(e, s, c[idx].1, 3, z1 + c[idx].2);
                    idx += 1;
                }
            }
        }
    }
    if let Some(l) = fb.get(&t) {
        for &(e, h, z1) in l {
            if !possible(left, e) {
                continue;
            }
            if let Some(c) = a.get(&left) {
                let idx = c.partition_point(|q| q.0 < e);
                if idx < c.len() && c[idx].0 == e {
                    compare(e, c[idx].1, h, 2, z1);
                }
            }
            let s = if hot.contains(&angle(m, [v, e])) {
                3
            } else {
                1
            };
            compare(e, s, h, 3, z1 + BND);
        }
    }
    result
}
#[derive(Clone, Copy)]
#[repr(C)]
struct Item {
    p: u32,
    amount: [i32; 4],
}
pub fn exec(dir: &str, raw: &[[u32; 3]], sides: &[[i64; 3]]) {
    let m = &Map::new();
    let q = &Terms::read(
        m,
        "supplement/certificate/initial/prices.txt",
        &format!("{dir}/initial.txt"),
    );
    let path = &Path::build(m, q);
    let f = &Offers::read(m, dir);
    let (a, b, ht, low) = load(dir, m);
    let mut r = Rooms {
        m,
        q,
        path,
        f,
        base: HashMap::new(),
        r: HashMap::new(),
    };
    let (fa, fb) = extra(dir, m);
    let mut cache = Memo::new();
    let mut neg = [I::MAX; 4];
    let mut items = vec![];
    let mut n = 0;
    let mut hist = [[0usize; 4]; 4];

    // Keep exactly the windows certified by a physical four-word state.
    // The two flanks of an observed marked turn can independently be blank.
    let mut fits = HashSet::new();
    let atlas = four::prepare();
    for &t in atlas.terms() {
        for g in 0..96 {
            let mut w = t;
            if g >= 48 {
                w.reverse();
                w = w.map(|i| m.d.rev[i as K]);
            }
            let [a, b, c, d] = w.map(|i| m.d.maps[g % 48][i as K]);
            fits.extend([[a, b, c, d], [BL, b, c, d], [a, b, c, BL], [BL, b, c, BL]]);
        }
    }
    drop(atlas);
    println!("windows {}", fits.len());
    assert_eq!(fits.len(), 25162344);
    // Use both sides even when swapping ends fixes the contact record.
    for (k, &[i, j, g]) in raw.iter().enumerate().skip(1) {
        if sides[k][0] == I::MAX {
            continue;
        }
        let i = i as K;
        let j = j as K;
        let g = g as K / 8;
        for side in 0..2 {
            let before = side != 0;
            let (u, v, t, first, last) = if !before {
                let ([e, _, w], hot) = low[i];
                if e[2] != BL {
                    continue;
                }
                let ([_, l, r], z) = low[j];
                (
                    ex(e),
                    w,
                    ex(relabel(m, if g < 48 { l } else { r }, g)),
                    hot,
                    z,
                )
            } else {
                let ([e, w, _], hot) = low[i];
                if e[0] != BL {
                    continue;
                }
                let ([_, l, r], z) = low[j];
                (e, relabel(m, if g < 48 { r } else { l }, g), ex(w), z, hot)
            };
            let first = first as u8;
            let last = last as u8;
            let g = m.best[if u[0] == BL { u[1] } else { u[0] } as usize].as_slice();
            let nr = g
                .iter()
                .map(|&z| [u, v, t].map(|p| act(m, p, z)))
                .min()
                .unwrap();
            let [x1, x2, x3] = nr;
            let mut result = *cache.entry((nr, first + 2 * last)).or_insert_with(|| {
                lookup(
                    &fa, &fb, &fits, &a, &b, &ht, &mut r, x1, x2, x3, first, last, &mut neg,
                )
            });
            if before {
                result.swap(1, 2);
            }
            for (j, &z) in result.iter().enumerate() {
                hist[j][if z == i32::MAX {
                    0
                } else if z == 0 {
                    1
                } else if z < 30000000 {
                    2
                } else {
                    3
                }] += 1;
            }
            n += 1;
            assert!(result[3] > 0 && result[3] < i32::MAX);
            {
                items.push(Item {
                    p: (2 * k + side) as u32,
                    amount: result.map(|v| if v == i32::MAX { 0 } else { v }),
                });
            }
            if r.r.len() > 8000000 {
                r.r.clear();
            }
            if r.base.len() > 6000000 {
                r.base.clear();
            }
        }
    }
    println!(
        "total{n} keys{} items{} hist{hist:?} min{neg:?}",
        cache.len(),
        items.len()
    );

    assert_eq!(n, 6908629);
    assert_eq!(cache.len(), 679385);
    assert_eq!(
        hist,
        [
            [4278063, 0, 1022988, 1607578],
            [3329236, 0, 354001, 3225392],
            [3145404, 0, 385692, 3377533],
            [0, 0, 58199, 6850430]
        ]
    );
    assert!(neg.iter().all(|&q| q > 0));
    use std::io::{BufWriter, Write};
    let mut out = BufWriter::new(File::create(format!("{dir}/q2expanded.bin")).unwrap());
    let mut totals = [0i128; 4];
    for row in &items {
        out.write_all(&row.p.to_le_bytes()).unwrap();
        for (i, &q) in row.amount.iter().enumerate() {
            out.write_all(&q.to_le_bytes()).unwrap();
            totals[i] += i128::from(q);
        }
    }
    out.flush().unwrap();
    drop(out);
    println!("Q2 totals {totals:?}");
    drop((items, fa, fb, cache, r));
    let mut r = Rooms {
        m,
        q,
        path,
        f,
        base: HashMap::new(),
        r: HashMap::new(),
    };
    // For isolated low positions allow every possible opposite active turn.
    let mut table = ht;
    for l in getrows(&format!("{dir}/active")) {
        for [e, _, v] in marks(&format!("0 0 0 {l}"), &m.d) {
            if e[2] == BL {
                table.insert(angle(m, [ex(e), v]));
            }
        }
    }
    let mut totalbonus = 0i128;
    let mut palette = std::collections::BTreeMap::new();
    let mut total = 0u64;
    for (slot, &([s, _, v], hot)) in low.iter().enumerate() {
        if s[2] != BL {
            continue;
        }
        let [u, v] = angle(m, [ex(s), v]);
        palette
            .entry((u, v, hot as u8))
            .or_insert_with(Vec::new)
            .push(slot);
    }
    for &(u, v, _) in palette.keys() {
        total +=
            b.get(&u).map_or(0, |a| a.len()) as u64 * a.get(&ex(v)).map_or(0, |a| a.len()) as u64;
    }
    println!("total pairs{total} palette{}", palette.len());
    let mut ans = vec![0i32; low.len()];
    let mut save = BufWriter::new(std::fs::File::create(format!("{dir}/q1exact.bin")).unwrap());
    let inverse = (0..48)
        .map(|i| {
            (0..48)
                .find(|&j| (0..N).all(|k| m.d.maps[i][m.d.maps[j][k] as usize] == k as W))
                .unwrap()
        })
        .collect::<Vec<_>>();
    let mut countrows = 0u64;
    let mut badhot = 0usize;
    let mut hist = [0u64; 5];
    let mut filtered = 0u64;
    let mut nr = 0;
    for ((u, v, h), ids) in palette {
        let mut least = I::MAX;
        let mut viewed = HashMap::new();
        if let (Some(l), Some(right)) = (b.get(&u), a.get(&ex(v))) {
            for &(y, ys) in right {
                let d = ex(y);
                for &(z, zs) in l {
                    if !fits.contains(&[d[0], d[1], z[1], z[2]]) {
                        continue;
                    }
                    filtered += 1;
                    let mut local = I::MAX;
                    let allow = table.contains(&angle(m, [y, z])) as u8;
                    for j in 0..2 {
                        if ys >> j & 1 == 0 {
                            continue;
                        }
                        for k in 0..2 {
                            if zs >> k & 1 == 0 {
                                continue;
                            }
                            for tag in 0..=allow {
                                let val = r.price([u, v, y, z], [h, j, tag, k]);
                                local = local.min(val);
                                least = least.min(val);
                            }
                        }
                    }
                    let entry = viewed.entry((y, z)).or_insert(I::MAX);
                    *entry = (*entry).min(local);
                }
            }
        }
        let bonus = (least / (UNIT * 2)).min(1000000000).max(0);
        hist[if least == I::MAX {
            0
        } else if bonus < 1 {
            1
        } else if bonus < 1000000 {
            2
        } else if bonus < 30000000 {
            3
        } else {
            4
        }] += ids.len() as u64;
        for i in ids {
            ans[i] = bonus as i32;
            let ([s, _, t], _) = low[i];
            let p = [ex(s), t];
            let mut choice = None;
            for (sense, a) in [(false, p), (true, refl(m, p))] {
                for &k in &m.best[first(a[0])] {
                    if a.map(|r| act(m, r, k)) == [u, v] {
                        choice = Some((sense, inverse[k]));
                    }
                }
            }
            let (sense, g) = choice.unwrap();
            let mut sorted = vec![];
            for (&(y, z), &amt) in &viewed {
                if amt < 0 {
                    badhot += 1;
                }
                let mut adj = [act(m, y, g), act(m, z, g)];
                if sense {
                    adj = refl(m, adj);
                }
                let [q2, z1] = adj;
                sorted.push((ex(z1), q2, (amt / (2 * UNIT)).max(0).min(1000000000) as i32));
            }
            sorted.sort_unstable();
            for (prev, next, extra) in sorted {
                save.write_all(&(i as u32).to_le_bytes()).unwrap();
                for v in prev.into_iter().chain(next) {
                    save.write_all(&v.to_le_bytes()).unwrap();
                }
                save.write_all(&extra.to_le_bytes()).unwrap();
                countrows += 1;
                totalbonus += i128::from(extra);
            }
        }
        nr += 1;
        if r.r.len() > 5_000_000 {
            r.r.clear();
        }
        if r.base.len() > 5_000_000 {
            r.base.clear();
        }
    }

    assert_eq!(badhot, 0);
    assert_eq!(nr, 13827);
    assert_eq!(countrows, 29290023);
    assert_eq!(hist, [9130, 616, 8144, 3291, 16308]);
    save.flush().unwrap();
    println!("Q1 keys {nr} fits {filtered} cases {hist:?} rows {countrows} total {totalbonus}");
    let mut out = BufWriter::new(File::create(format!("{dir}/q1hh.bin")).unwrap());
    for t in ans {
        out.write_all(&t.to_le_bytes()).unwrap();
    }
    out.flush().unwrap();
}
