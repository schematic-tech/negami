// Triangle arithmetic. A step contributes its own charge and both of
// its arms. Each join contributes the initial root once and an exact
// or bounded credit. All edge and corner contributions are scaled by 12.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
struct End {
    flank: R,
    tag: i32,
    price: V,
    arm: V,
}
#[derive(Copy, Clone)]
struct Term {
    incoming: End,
    outgoing: End,
    weight: V,
}
#[derive(Copy, Clone)]
struct Root {
    key: K,
    root: V,
}
impl Root {
    fn new(o: &Geo, q: &Tables, key: K) -> Self {
        Self {
            key,
            root: val(&q.f, o.dir(key)),
        }
    }
    fn term(&self, o: &Geo, q: &Tables, a: Shape) -> Term {
        let [u, v, w] = self.key;
        let la = val(&q.arm, o.dir([u, v, w, a.l]));
        let ra = val(&q.arm, o.dir([o.rev(v), o.rev(u), o.rev(w), o.i(a.r)]));
        Term {
            incoming: End {
                flank: a.l,
                tag: a.t,
                price: a.p,
                arm: la,
            },
            outgoing: End {
                flank: a.r,
                tag: a.t,
                price: a.q,
                arm: ra,
            },
            weight: -12 * (a.alpha + la + ra),
        }
    }
    fn cold(&self, o: &Geo, q: &Tables) -> V {
        let [u, v, w] = self.key;
        -12 * (q.a_price(o, [u, v]) + val(&q.j, o.dir([u, v, w])) - val(&q.y, o.dir([u, v])))
    }
    // The two other flanks and the end prices are attached to the two
    // participating steps. On a failed window on the opposite face the
    // contact cannot occur.
    fn credit(&self, o: &Geo, q: &Tables, left: End, right: End) -> Option<V> {
        let [u, v, w] = self.key;
        let j = [u, v, w, left.flank, right.flank];
        let alt = other(j);
        let hot = left.tag >= 0 && right.tag >= 0;
        let opp = q.w(o, alt)?;
        let beta = self.root + left.arm + right.arm + opp - left.price - right.price;
        assert!(beta >= 0, "beta={beta} {j:?}");
        if alt[0][0] == BL {
            let z = if hot {
                val(&q.dz, o.dir([alt[0], alt[1], alt[2]]))
            } else {
                0
            };
            Some(12 * (beta + z))
        } else {
            let pi = if hot {
                val(&q.pi, (o.dir(j), left.tag, right.tag))
            } else {
                0
            };
            Some(6 * beta + 12 * pi)
        }
    }
}
struct Ghost(Map<S, Vec<R>>);
impl Ghost {
    fn new(o: &Geo, q: &Tables) -> Self {
        let mut rows = Map::new();
        // There are at most two ways to map the central crossing to 02.
        // Unlike a least-key index, keep both even if the remaining fields differ.
        for &[e, k, b] in q.p.keys() {
            for f in o.anchor[e[1] as usize] {
                rows.entry([o.tr(e, f), o.tr(k, f)])
                    .or_insert_with(Vec::new)
                    .push(o.tr(b, f));
            }
        }
        clean(&mut rows);
        Self(rows)
    }
    fn credit(&self, o: &Geo, q: &Tables, [u, v, w]: K, e: End) -> V {
        let mut lo = val(&q.lambda, o.rec(u)) - e.price + val(&q.f, o.dir([u, v, w])) + e.arm;
        assert!(lo >= 0);
        if lo > 0 {
            let f = o.anchor[u[1] as usize][0];
            let k = [o.tr(u, f), o.tr(x(w), f)];
            for &b in self.0.get(&k).into_iter().flatten() {
                let b = o.tr(b, o.inv[f]);
                if let Some(p) = q.beta(o, [u, v, w, e.flank, b]) {
                    lo = lo.min(p);
                    if lo == 0 {
                        break;
                    }
                }
            }
        }
        if u[2] == BL { 12 * lo } else { 6 * lo }
    }
}
struct Triangle<'a> {
    o: &'a Geo,
    q: &'a Tables,
    index: &'a Catalogue,
    d: &'a Path,
    low: &'a Low,
}
impl<'a> Triangle<'a> {
    fn roots(&self, [u, v, w]: K) -> ([Root; 3], V) {
        let o = self.o;
        let roots = [[u, v, w], [v, w, u], [w, u, v]].map(|k| Root::new(o, self.q, k));
        let base = 12 * (T - roots.iter().map(|r| r.root).sum::<V>());
        (roots, base)
    }
}
