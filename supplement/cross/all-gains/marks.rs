// Marked step data in directed frames. Each field concerns one
// specific activity bit. For E the off-list alternative with a cold
// corner exists at every step passing the outer window test.
#[derive(Copy, Clone, Debug)]
struct Options {
    high: [V; 2],
    ext: [V; 2],
    low: bool,
    active: bool,
}
impl Default for Options {
    fn default() -> Self {
        Self {
            high: [EMPTY; 2],
            ext: [BETA, EMPTY],
            low: false,
            active: false,
        }
    }
}
impl Options {
    fn h(&self) -> bool {
        self.high[0] != EMPTY || self.high[1] != EMPTY
    }
    fn available(&self) -> bool {
        self.h() || self.ext[0] < BETA || self.ext[1] != EMPTY
    }
}

struct Marks {
    data: Map<S, Options>,
    next: Map<R, Vec<(R, Options)>>,
    erased: Set<[W; 4]>,
    hazard: Set<R>,
}
impl Marks {
    fn new(s: &Search, prices: &Tables) -> Self {
        let Search { o, d, .. } = *s;
        // Build the legal erased patterns from actual four-word windows.
        let mut erased = Set::new();
        for &[a, b, c, d] in &o.t4 {
            erased.insert([BL, b, c, d]);
            erased.insert([a, b, c, BL]);
            erased.insert([BL, b, c, BL]);
        }
        assert_eq!(erased.len() + o.t4.len(), 25162344);
        let mut data = Map::<S, Options>::new();
        let mut counts = [0usize; 4];
        let chosen = rows(d, "q139.allow")
            .map(|a| a[0] as usize)
            .collect::<Set<_>>();
        assert_eq!(chosen.len(), 16437);
        let mut hazard = Set::new();
        let donor = integers(d, "donor.txt", HIGH);
        let mut active = vec![false; 176942];
        let declarations = rows(d, "active").collect::<Vec<_>>();
        assert_eq!(declarations.len(), active.len());
        let mut shifts = [0usize; 4];
        let mut high = 0;
        for (kind, name) in ["wide.rows", "high.txt", "ex140.txt", "outside-active.txt"]
            .iter()
            .enumerate()
        {
            for (id, row) in rows(d, name).enumerate() {
                let (shift, t, z) = decode(&row);
                if t >= 0 {
                    let a = row[2] as usize;
                    let declared = &declarations[a];
                    assert_eq!(declared[0], row[1]);
                    assert_eq!(declared[1], row[4]);
                    assert_eq!(declared[2..], row[5..]);
                    if kind == 3 && active[a] {
                        continue;
                    }
                    assert!(!std::mem::replace(&mut active[a], true));
                }
                let slots = o.slots(&z);
                let recovered = adjusted_score(o, prices, &slots, t, row[4]);
                if kind == 3 {
                    assert_eq!(row[2], 132995);
                    assert_eq!(recovered, 750_789_929_843_456);
                    assert!(recovered >= (39_000_000 + BETA) * U * slots.len() as V);
                } else {
                    assert_eq!(recovered, shift, "adjusted score {name} {id}");
                }
                shifts[kind] += 1;
                let rate = if kind == 2 {
                    (shift / slots.len() as V / U - 39000000).min(BETA)
                } else {
                    BETA
                };
                assert!(rate >= 0);
                for i in 0..slots.len() {
                    let [u, v, _, _] = view(&slots, i);
                    if u[0] != BL {
                        continue;
                    }
                    counts[kind] += 1;
                    if kind == 1 && chosen.contains(&id) {
                        for f in 0..96 {
                            hazard.insert(o.act(f, u));
                            hazard.insert(o.act(f, x(v)));
                        }
                    }
                    let a = usize::from(t >= 0);
                    for [p, r] in [[u, v], o.mirror_s([u, v])] {
                        let w = [p[3], p[4], r[1], r[2]];
                        assert!(erased.contains(&w) || o.t4.contains(&w));
                        for f in o.anchor[p[1] as usize] {
                            let e = data.entry([o.tr(p, f), o.tr(r, f)]).or_default();
                            e.active |= t >= 0;
                            match kind {
                                0 => e.low = true,
                                1 => e.high[a] = e.high[a].min(donor[high + i]),
                                _ => e.ext[a] = e.ext[a].min(rate),
                            }
                        }
                    }
                }
                if kind == 1 {
                    high += slots.len();
                }
            }
        }
        assert!(active.iter().all(|&ok| ok));
        assert_eq!(shifts, [104290, 542030, 639008, 1]);
        println!(
            "Recovered adjusted scores by list {shifts:?}, active {}",
            active.len()
        );
        assert_eq!(high, HIGH);
        assert_eq!(counts, [37489, 241968, 279178, 1]);
        let mut next = Map::new();
        let mut act = 0;
        for (&[u, v], &p) in &data {
            act += usize::from(p.active);
            if p.available() {
                next.entry(u).or_insert_with(Vec::new).push((v, p));
            }
        }
        println!(
            "Mark counts {counts:?}, directed keys {}, active {}, first records {}",
            data.len(),
            act,
            next.len()
        );
        Self {
            data,
            next,
            erased,
            hazard,
        }
    }
    fn options(&self, o: &Geo, [u, v]: S) -> Options {
        let f = o.anchor[u[1] as usize][0];
        self.data
            .get(&[o.tr(u, f), o.tr(v, f)])
            .copied()
            .unwrap_or_default()
    }
    fn fits(&self, o: &Geo, [u, v]: S) -> bool {
        let key = [u[3], u[4], v[1], v[2]];
        if key[0] == BL || key[3] == BL {
            self.erased.contains(&key)
        } else {
            o.t4.contains(&key)
        }
    }
    // Read the list of predecessors by reversing the whole turn.
    fn extensions(&self, o: &Geo, r: R, back: bool, high_only: bool) -> Vec<(R, Options)> {
        let k = if back { o.rev(r) } else { r };
        let a = o.anchor[k[1] as usize][0];
        self.next
            .get(&o.tr(k, a))
            .into_iter()
            .flatten()
            .filter(|(_, p)| !high_only || p.h())
            .map(|&(v, p)| {
                let w = o.tr(v, o.inv[a]);
                (if back { o.rev(w) } else { w }, p)
            })
            .collect()
    }
}
// Expand cold and active step values and their four incoming roots.
// The side correction at j uses j and j-1, independent of the tag.
#[derive(Clone, Copy)]
struct MarkCost {
    alpha: [V; 2],
    root: V,
    add: V,
}
impl MarkCost {
    fn new(o: &Geo, q: &Tables, [u, v, w]: K) -> Self {
        let step = o.dir([u, v]);
        let key = o.dir([u, v, w]);
        let b = q.b_price(o, [u, v]);
        Self {
            alpha: [b - TOLL - val(&q.h0, step), b + val(&q.n, step)],
            root: val(&q.z, key),
            add: val(&q.dz, key),
        }
    }
    fn side(self, active: usize, prev: usize) -> V {
        self.root + if active & prev != 0 { self.add } else { 0 }
    }
    fn price(self, active: usize, prev: usize) -> V {
        self.alpha[active] + self.side(active, prev)
    }
}
fn marked_cycle(o: &Geo, q: &Tables, w: [R; 4]) -> [MarkCost; 4] {
    arr(|i| MarkCost::new(o, q, [w[i], w[(i + 1) % 4], w[(i + 3) % 4]]))
}
fn slack(f: &[MarkCost; 4], a: [usize; 4]) -> V {
    12 * (Q - (0..4).map(|j| f[j].price(a[j], a[(j + 3) % 4])).sum::<V>())
}
struct Quad<'a> {
    s: &'a Search<'a>,
    q: &'a Tables,
    m: &'a Marks,
}

// Recover 12 S' from the initial score of a roster row. For an active
// entry its initial score and its words are checked against "active".
// Charge each occurrence of nu directly at its doubly marked slot.
fn adjusted_score(o: &Geo, q: &Tables, slots: &[R], tag: i32, initial: V) -> V {
    let mut s = 12 * initial;
    for i in 0..slots.len() {
        let c @ [u, v, l, _] = view(slots, i);
        let e = x(u);
        let k = o.rec(e);
        let step = o.dir([u, v]);
        s += 12 * val(&q.supplement, k);
        if u[0] == BL {
            let fee = if tag >= 0 {
                val(&q.n, step)
            } else {
                -TOLL - val(&q.h0, step)
            };
            s += 12 * fee - 3 * Q;
            if e[0] == BL {
                let nu = if tag >= 0 {
                    val(&q.v, o.dir([u, v, l]))
                        + val(&q.v, o.dir([o.i(u), o.i(l), o.i(v)]))
                        + L0 / 2
                } else {
                    2 * val(&q.d, k)
                };
                s -= 12 * nu;
            }
        } else {
            let fee = if tag >= 0 {
                val(&q.h, (o.dir(c), tag))
            } else {
                -val(&q.y, step)
            };
            s += 12 * fee - 4 * T;
        }
    }
    s
}
