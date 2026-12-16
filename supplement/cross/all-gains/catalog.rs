// Directed triangular presentations. The two choices mapping the
// anchor crossing to (0,2) BOTH go in the table, independently of
// which one would minimize a lexicographic representative.
#[derive(Copy, Clone, Debug, PartialOrd, Ord, Eq, PartialEq)]
struct Shape {
    l: R,
    r: R,
    t: i32,
    alpha: V,
    p: V,
    q: V,
}
#[derive(Copy, Clone, Debug, PartialOrd, Ord, Eq, PartialEq)]
struct Candidate {
    shape: Shape,
    h: V,
    e: V,
}
impl Shape {
    fn new(o: &Geo, prices: &Tables, [u, v, l, r]: C, t: i32) -> Self {
        let (alpha, p, q) = if u[0] != BL {
            let a = prices;
            let address = o.dir([u, v, l, r]);
            let add = if t < 0 {
                -val(&a.y, o.dir([u, v]))
            } else {
                val(&a.h, (address, t))
            };
            let alpha = a.a_price(o, [u, v]) - val(&a.delta, address) + add;
            (alpha, a.end(o, [x(u), l, v]), a.end(o, [v, x(u), r]))
        } else {
            (0, 0, 0)
        };
        Shape {
            l,
            r,
            t,
            alpha,
            p,
            q,
        }
    }
    fn mapped(mut self, o: &Geo, f: usize) -> Self {
        self.l = o.act(f, self.l);
        self.r = o.act(f, self.r);
        if f >= 48 {
            std::mem::swap(&mut self.l, &mut self.r);
            std::mem::swap(&mut self.p, &mut self.q);
        }
        self
    }
}
struct Catalogue {
    key: Map<S, [u32; 2]>,
    values: Vec<Candidate>,
    low: Vec<Shape>,
}
impl Catalogue {
    fn new(s: &Search, q: &Tables) -> Self {
        let Search { o, d, low, .. } = *s;
        let donor = integers(d, "donor.txt", HIGH);
        let mut raw = Vec::<(S, Candidate)>::with_capacity(28_400_000);
        let mut active = Map::new();
        let mut off = 0;
        for name in ["high.txt", "ex140.txt", "outside-active.txt"] {
            let mut count = 0;
            for row in rows(d, name) {
                let (amount, t, z) = decode(&row);
                let high = name == "high.txt";
                let outside = name == "outside-active.txt";
                if name == "ex140.txt" && t >= 0 {
                    assert!(active.insert(row[2], (t, z.clone())).is_none());
                }
                if outside {
                    if let Some(data) = active.remove(&row[2]) {
                        assert_eq!(data, (t, z));
                        continue;
                    }
                    off += 1;
                    assert_eq!(row[2], 132995);
                    assert_eq!(t, 0);
                }
                let slots = o.slots(&z);
                let e = if high {
                    EMPTY
                } else if outside {
                    BETA * U
                } else {
                    amount / (slots.len() as V) - 39_000_000 * U
                };
                assert!(high || (0..SENT).contains(&e));
                for i in 0..slots.len() {
                    let h = if high { donor[count + i] } else { EMPTY };
                    let c = view(&slots, i);
                    let [u, v, _, _] = c;
                    if high {
                        let floor = if u[0] == BL { 9100000 } else { 4100000 };
                        assert!((floor..SENT).contains(&h));
                    }
                    if u[0] == BL {
                        continue;
                    }
                    assert!(o.consistent([u, v]) && o.window([u, v]));
                    let m = Shape::new(o, q, c, t);
                    for j in [false, true] {
                        let b = if j { o.mirror_s([u, v]) } else { [u, v] };
                        for f in o.anchor[b[0][1] as usize] {
                            let shape = m.mapped(o, f + 48 * usize::from(j));
                            raw.push((b.map(|a| o.tr(a, f)), Candidate { shape, h, e }));
                        }
                    }
                }
                count += slots.len();
            }
            println!(
                "Catalogue {name} slots {count}, cumulative placements {}",
                raw.len()
            );
            assert_eq!(
                count,
                match name {
                    "high.txt" => HIGH,
                    "ex140.txt" => 4_117_892,
                    _ => 5,
                }
            );
        }
        assert_eq!(off, 1);
        assert!(active.is_empty());
        raw.sort_unstable();
        let mut key = Map::new();
        let mut values = Vec::<Candidate>::with_capacity(17_500_000);
        let mut peak = 0;
        let mut overlap = 0;
        for g in raw.chunk_by(|a, b| a.0 == b.0) {
            let i = values.len();
            for h in g.chunk_by(|a, b| a.1.shape == b.1.shape) {
                let mut c = h[0].1;
                for j in &h[1..] {
                    c.h = c.h.min(j.1.h);
                    c.e = c.e.min(j.1.e)
                }
                overlap += usize::from(c.h != EMPTY && c.e != EMPTY);
                values.push(c);
            }
            let k = values.len();
            peak = peak.max(k - i);
            key.insert(g[0].0, [i as u32, k as u32]);
        }
        println!(
            "Catalogue directed steps {} entries {} largest row {peak} shared {overlap}",
            key.len(),
            values.len()
        );
        drop(raw);
        let low = (0..LOW)
            .map(|i| Shape::new(o, q, low.view(i), low.tag(i)))
            .collect();
        Self { key, values, low }
    }
    fn list(&self, k: S) -> &[Candidate] {
        let Some(&[a, b]) = self.key.get(&k) else {
            return &[];
        };
        &self.values[a as usize..b as usize]
    }
    fn lookup(&self, o: &Geo, k: S) -> (&[Candidate], usize) {
        let f = o.anchor[k[0][1] as usize][0];
        (self.list(k.map(|z| o.tr(z, f))), o.inv[f])
    }
}
// Root at the single unspecified step (u,v). The two low turns in
// face order after this step are (v,w) then (w,u).
#[derive(Clone, Copy, Ord, PartialOrd, Eq, PartialEq)]
struct PairJob {
    key: K,
    code: u32,
    permutation: u8,
}
fn pjobs(s: &Search) -> Vec<PairJob> {
    let Search { o, low, .. } = *s;
    let mut tasks = Vec::with_capacity(31_800_119);
    for k in 1..=RAW {
        if !low.valid(k) {
            continue;
        }
        let [i, j, h] = low.raw(k);
        let f = h / 8;
        for b in 0..2 {
            if h & (2 >> b) != 0 {
                continue;
            }
            let side = b ^ usize::from(f < 48);
            let a = [low.exposed(i, b), low.exposed(j, side)];
            // Before the first low slot, the first exterior record
            // in the common frame belongs to the second low.
            let (u, v, w) = if b == 0 {
                (low.e(a[0]), o.act(f, x(low.e(a[1]))), x(low.e(i)))
            } else {
                (o.act(f, low.e(a[1])), x(low.e(a[0])), low.e(i))
            };
            let p = o.anchor[u[1] as usize][0];
            tasks.push(PairJob {
                key: [u, v, w].map(|z| o.tr(z, p)),
                code: (2 * k + b) as u32,
                permutation: p as u8,
            });
        }
    }
    assert_eq!(tasks.len(), 31_800_119);
    tasks.sort_unstable();
    tasks
}
fn itasks(s: &Search) -> Vec<(S, usize, usize)> {
    let Search { o, low, .. } = *s;
    let mut tasks = Vec::with_capacity(617418);
    for i in 0..LOW {
        if low.marked(i) {
            continue;
        }
        let [u, v, _, _] = low.view(i);
        let p = o.anchor[u[1] as usize][0];
        tasks.push(([o.tr(u, p), o.tr(v, p)], i, p));
    }
    tasks.sort_unstable();
    tasks
}
