#[derive(Default)]
struct Tables {
    supplement: Map<R, V>,
    d: Map<R, V>,
    p: Map<K, V>,
    lambda: Map<R, V>,
    a: Map<S, V>,
    b: Map<S, V>,
    arm: Map<C, V>,
    f: Map<K, V>,
    z: Map<K, V>,
    j: Map<K, V>,
    h: Map<(C, i32), V>,
    n: Map<S, V>,
    y: Map<S, V>,
    h0: Map<S, V>,
    v: Map<K, V>,
    dz: Map<K, V>,
    pi: Map<(J, i32, i32), V>,
    delta: Map<C, V>,
    a1: Map<R, V>,
    b1: Map<R, V>,
    b2: Map<R, V>,
    ra: Map<S, V>,
    rb: Map<S, V>,
}
impl Tables {
    // Each price map uses signed permutations alone. Insert the
    // appropriate mirror separately and check equality at coincidences.
    fn read(o: &Geo, data_root: &Path) -> Self {
        let mut q = Self::default();
        let step = |m: &mut Map<S, V>, s: S, v: V| {
            for k in [s, o.mirror_s(s)] {
                add(m, o.dir(k), v)
            }
        };
        let face = |m: &mut Map<K, V>, f: K, v: V| {
            for k in [f, o.mirror_f(f)] {
                add(m, o.dir(k), v)
            }
        };
        for file_id in [
            "fees", "owners", "angles", "extra", "roles", "marks", "skew",
        ] {
            let old = file_id == "fees";
            let data = input(data_root, if old { "initial.txt" } else { file_id });
            let mut counts = std::collections::BTreeMap::new();
            for row in data.lines() {
                let mut a = row.split_ascii_whitespace();
                let t = a.next().unwrap();
                *counts.entry(t).or_insert(0) += 1;
                let cost = a.next().unwrap().parse::<V>().unwrap();
                assert!(cost.abs() <= 5 * D);
                let mut tag = [-1_i32; 2];
                if !old && (t == "P" || t == "H") {
                    tag[0] = a.next().unwrap().parse().unwrap();
                    assert!(tag[0] >= 0);
                    if t == "P" {
                        tag[1] = a.next().unwrap().parse().unwrap();
                        assert!(tag[1] >= 0)
                    }
                }
                let mut key = || {
                    let z: R = arr(|_| a.next().unwrap().parse().unwrap());
                    o.verify_rec(z);
                    z
                };
                match (old, t) {
                    (true, "E") => {
                        let _ = key();
                    }
                    (true, "P") => {
                        let k = arr(|_| key());
                        for w in [k, o.mirror_k(k)] {
                            add(&mut q.p, o.dir(w), cost);
                            raise(&mut q.lambda, o.rec(x(w[0])), cost)
                        }
                    }
                    (true, "A") => {
                        let s: S = arr(|_| key());
                        assert!(o.consistent(s));
                        assert_eq!(o.window(s), o.window(o.mirror_s(s)));
                        assert!(cost.abs() < D);
                        step(&mut q.a, s, cost)
                    }
                    (true, "Q") => {
                        let s: S = arr(|_| key());
                        assert!(s.iter().all(|e| e[0] == BL) && o.okmark(s));
                        step(&mut q.b, s, cost)
                    }
                    (true, "F") => {
                        assert!(cost >= 0);
                        face(&mut q.f, arr(|_| key()), cost)
                    }
                    (true, "Z") => {
                        assert!(cost >= 0);
                        face(&mut q.z, arr(|_| key()), cost)
                    }
                    (true, "J") => {
                        assert!(cost >= 0);
                        let [u, v, w] = arr(|_| key());
                        add(&mut q.j, o.dir([u, v, w]), cost);
                        add(&mut q.j, o.dir([o.rev(v), o.rev(u), o.rev(w)]), cost)
                    }
                    (true, "L") => {
                        assert!(cost > 0);
                        add(&mut q.arm, o.dir(arr(|_| key())), cost)
                    }
                    (false, "E") => {
                        let k = key();
                        for z in [k, o.i(k)] {
                            add(&mut q.supplement, o.rec(z), cost);
                            add(&mut q.supplement, o.rec(x(z)), -cost);
                        }
                    }
                    (false, "G") => {
                        let _ = key();
                    }
                    (false, "D") => {
                        let z = key();
                        assert!(z[0] == BL && z[2] == BL && cost >= 0);
                        add(&mut q.d, o.rec(z), cost);
                        add(&mut q.d, o.rec(o.i(z)), cost)
                    }
                    (false, "B") => {
                        assert!(cost >= 0);
                        step(&mut q.h0, arr(|_| key()), cost)
                    }
                    (false, "Q") => {
                        assert!(cost <= TOLL);
                        step(&mut q.n, arr(|_| key()), cost)
                    }
                    (false, "V") => {
                        let k: K = arr(|_| key());
                        assert!(k[0][2] == BL);
                        add(&mut q.v, o.dir(k), cost)
                    }
                    (false, "Y") => {
                        assert!(cost >= 0);
                        step(&mut q.y, arr(|_| key()), cost)
                    }
                    (false, "H") => {
                        let [l, u, v, r] = arr(|_| key());
                        let k = [u, v, l, r];
                        for k in [k, o.mirror_c(k)] {
                            add(&mut q.h, (o.dir(k), tag[0]), cost)
                        }
                    }
                    (false, "R") => {
                        assert!(cost <= B0);
                        face(&mut q.dz, arr(|_| key()), cost)
                    }
                    (false, "P") => {
                        let k = arr(|_| key());
                        let [i, j] = tag;
                        for (g, a, b, p) in [(k, i, j, cost), (other(k), j, i, -cost)] {
                            add(&mut q.pi, (o.dir(g), a, b), p);
                            add(&mut q.pi, (o.dir(o.mirror_j(g)), b, a), p)
                        }
                    }
                    _ => unreachable!(),
                }
                assert!(a.next().is_none());
            }
            println!("{file_id} {counts:?}");
        }
        for &[u, v, w] in q.f.keys() {
            assert!(q.a.contains_key(&o.dir([u, v])) && q.a.contains_key(&o.dir([w, u])));
        }
        for &[u, v, w] in q.z.keys() {
            assert!(q.b.contains_key(&o.dir([u, v])) && q.b.contains_key(&o.dir([w, u])));
        }
        for &[u, v, w] in q.j.keys() {
            assert!(u[0] != BL && u[2] != BL && v[0] != BL && v[2] != BL);
            for s in [[u, v], [v, w], [w, u]] {
                assert!(q.a.contains_key(&o.dir(s)));
            }
        }
        for (&[u, v, w, _], &h) in &q.arm {
            assert!(h <= q.j[&o.dir([u, v, w])])
        }
        println!("Price keys and supports checked");
        q
    }
}
// In an alignment, fix one representative at the known side.
// Reinsert the other side using every tied map, including flanks.
// Sort/dedup removes equal images only.
fn readings<const N: usize>(o: &Geo, k: [R; N]) -> impl Iterator<Item = usize> {
    let (_, h, i) = o.align(k);
    [Some(h), i].into_iter().flatten()
}
fn clean<T: Ord, U>(m: &mut Map<U, Vec<T>>) {
    for a in m.values_mut() {
        a.sort_unstable();
        a.dedup();
    }
}
fn half(x: V) -> V {
    assert!(x >= 0);
    (x + 1) / 2
}
impl Tables {
    // Each arm alone is bounded by J0. For the complete deduction it
    // suffices to meet two positive arms on the same directed triple.
    fn arms(&mut self, o: &Geo) {
        let mut r = Map::new();
        for (&[u, v, w, l], &fee) in &self.arm {
            let k = [u, v, w];
            let row = r.entry(o.dir(k)).or_insert_with(Vec::new);
            for g in readings(o, k) {
                row.push((o.tr(l, g), fee))
            }
        }
        clean(&mut r);
        let mut n = 0_u64;
        for (&[u, v, w, l], &fee) in &self.arm {
            let (k, g, _) = o.align([o.rev(v), o.rev(u), o.rev(w)]);
            if let Some(row) = r.get(&k) {
                for &(r, fee2) in row {
                    let d = fee + fee2 - self.j[&o.dir([u, v, w])];
                    if d > 0 {
                        n += 1;
                        let r = o.i(o.tr(r, o.inv[g]));
                        raise(&mut self.delta, o.dir([u, v, l, r]), d);
                    }
                }
            }
        }
        let mut mirrors = 0;
        for (&k, &z) in &self.delta {
            let other = o.dir(o.mirror_c(k));
            assert_eq!(self.delta[&other], z);
            if k <= other {
                mirrors += 1
            }
        }
        println!(
            "arm directed pair excesses {n}, positive deltas {} / mirror classes {mirrors}",
            self.delta.len()
        );
        assert_eq!(mirrors, 28448);
    }
    // Two consecutive listed A steps. Evaluate the full cycle if the
    // return is listed, otherwise retain any improvement to the halves.
    fn patha(&mut self, o: &Geo) {
        let mut middle = Map::new();
        for (&[u, v], &price) in &self.a {
            raise(&mut self.a1, o.rec(u), price);
            let list = middle.entry(o.rec(u)).or_insert_with(Vec::new);
            for g in readings(o, [u]) {
                list.push((o.tr(v, g), price))
            }
        }
        clean(&mut middle);
        let mut paths = 0_u64;
        let mut complete = 0_u64;
        let mut peak = 0;
        let mut exact = V::MIN;
        for (&[u, v], &a) in &self.a {
            let ([v], g, _) = o.align([v]);
            let u = o.tr(u, g);
            if let Some(list) = middle.get(&v) {
                for &(w, b) in list {
                    paths += 1;
                    let key = [w, u];
                    assert!(o.consistent(key));
                    assert_eq!(o.window(key), o.window(o.mirror_s(key)));
                    let k = o.dir(key);
                    let fee = a + b + val(&self.f, o.dir([v, w, u]));
                    if let Some(&c) = self.a.get(&k) {
                        complete += 1;
                        let z = fee
                            + c
                            + val(&self.f, o.dir([u, v, w]))
                            + val(&self.f, o.dir([w, u, v]))
                            + [[u, v, w], [v, w, u], [w, u, v]]
                                .into_iter()
                                .map(|s| val(&self.j, o.dir(s)))
                                .sum::<V>();
                        exact = exact.max(z);
                        assert!(z <= 0);
                    } else if o.window(key) {
                        peak = peak.max(fee);
                        let lo = half(val(&self.a1, o.rec(u)).max(val(&self.a1, o.rec(o.rev(w)))));
                        if fee > lo {
                            raise(&mut self.ra, k, fee);
                        }
                    }
                }
            }
        }
        let mut n = 0;
        for (&k, &z) in &self.ra {
            let rev = o.dir(o.mirror_s(k));
            assert_eq!(self.ra[&rev], z);
            if k <= rev {
                n += 1
            }
        }
        println!(
            "A directed paths {paths} complete {complete} exact max {exact} open peak {peak} returns {}/{} mirrored",
            self.ra.len(),
            n
        );
        assert_eq!(n, 244227);
        assert_eq!(peak, 93804480000000);
    }
    fn a_price(&self, o: &Geo, s: S) -> V {
        let k = o.dir(s);
        if let Some(&v) = self.a.get(&k) {
            v
        } else {
            -val(&self.ra, k).max(half(
                val(&self.a1, o.rec(s[1])).max(val(&self.a1, o.rec(o.rev(s[0])))),
            ))
        }
    }
    fn end(&self, o: &Geo, k: K) -> V {
        self.p
            .get(&o.dir(k))
            .copied()
            .unwrap_or_else(|| -val(&self.lambda, o.rec(k[0])))
    }
    fn w(&self, o: &Geo, [u, v, w, l, b]: J) -> Option<V> {
        if u[0] == BL {
            return Some(val(&self.z, o.dir([u, v, w])));
        }
        if !o.face([u, v, w]) {
            return None;
        }
        let [p, q, s] = o.mirror_f([u, v, w]);
        Some(
            val(&self.f, o.dir([u, v, w]))
                + val(&self.arm, o.dir([u, v, w, l]))
                + val(&self.arm, o.dir([p, q, s, o.i(b)])),
        )
    }
    fn beta(&self, o: &Geo, j: J) -> Option<V> {
        let [u, v, w, l, b] = j;
        let z = self.w(o, j)? + self.w(o, other(j))?
            - self.end(o, [x(u), l, v])
            - self.end(o, [u, x(w), b]);
        assert!(z >= 0, "bad β {z} {j:?}");
        Some(z)
    }
}
type Paths = Map<R, Vec<(R, V)>>;
fn graph(o: &Geo, list: &Map<S, V>) -> (Paths, Paths) {
    let mut f = Map::new();
    let mut b = Map::new();
    for (&[u, v], &a) in list {
        for g in readings(o, [u]) {
            f.entry(o.rec(u))
                .or_insert_with(Vec::new)
                .push((o.tr(v, g), a))
        }
        for g in readings(o, [v]) {
            b.entry(o.rec(v))
                .or_insert_with(Vec::new)
                .push((o.tr(u, g), a))
        }
    }
    clean(&mut f);
    clean(&mut b);
    (f, b)
}
fn neigh(o: &Geo, u: R, paths: &Paths) -> Vec<(R, V)> {
    let ([h], g, _) = o.align([u]);
    paths
        .get(&h)
        .into_iter()
        .flatten()
        .map(|&(a, b)| (o.tr(a, o.inv[g]), b))
        .collect()
}
impl Tables {
    // Fix a directed middle step and
    // retain all incoming and outgoing records in the middle frame.
    fn pathb(&mut self, o: &Geo) {
        let (after, before) = graph(o, &self.b);
        let mut two = 0_u64;
        for (&[u, v], &p) in &self.b {
            let k = o.rec(u);
            raise(&mut self.b1, k, p);
            raise(&mut self.b2, k, p);
            for (w, b) in neigh(o, v, &after) {
                two += 1;
                raise(&mut self.b2, k, p + b + val(&self.z, o.dir([v, w, u])))
            }
        }
        let mut test = 0_u64;
        let mut cycles = 0_u64;
        let mut peak = V::MIN;
        for (&[u, v], &p) in &self.b {
            let tail = neigh(o, v, &after)
                .into_iter()
                .map(|(r, c)| (r, c + val(&self.z, o.dir([v, r, u]))))
                .collect::<Vec<_>>();
            for (l, a) in neigh(o, u, &before) {
                let c = p + a + val(&self.z, o.dir([u, v, l]));
                for &(r, b) in &tail {
                    test += 1;
                    if !o.okmark([r, l]) {
                        continue;
                    }
                    let open = c + b;
                    let k = o.dir([r, l]);
                    if let Some(&d) = self.b.get(&k) {
                        cycles += 1;
                        let sum = open
                            + d
                            + val(&self.z, o.dir([r, l, v]))
                            + val(&self.z, o.dir([l, u, r]));
                        assert!(sum <= 0);
                        peak = peak.max(sum);
                    } else if open > 0 && open > self.halves(o, k) {
                        raise(&mut self.rb, k, open)
                    }
                }
            }
        }
        let mut n = 0;
        for (&k, &z) in &self.rb {
            let rev = o.dir(o.mirror_s(k));
            assert_eq!(self.rb[&rev], z);
            if k <= rev {
                n += 1
            }
        }
        println!(
            "B directed paths {two} three {test} cycles {cycles} peak {peak} returns {}/{} mirrored",
            self.rb.len(),
            n
        );
        assert_eq!(n, 19340);
    }
    fn halves(&self, o: &Geo, [a, b]: S) -> V {
        let u = o.rec(o.rev(a));
        let v = o.rec(b);
        half(
            (val(&self.b1, u) + val(&self.b1, v))
                .max(val(&self.b2, u))
                .max(val(&self.b2, v)),
        )
    }
    fn b_price(&self, o: &Geo, s: S) -> V {
        let k = o.dir(s);
        self.b
            .get(&k)
            .copied()
            .unwrap_or_else(|| -val(&self.rb, k).max(self.halves(o, k)))
    }
}
impl Geo {
    fn slots(&self, w: &[W]) -> Vec<R> {
        let d = w.len() / 2;
        (0..d)
            .map(|i| {
                let j = (d + i - 1) % d;
                let k = (i + 1) % d;
                let t = w[2 * i];
                let y = w[2 * i + 1];
                let prev = w[2 * j + 1];
                [
                    if prev == BL { BL } else { w[2 * j] },
                    t,
                    if y == BL { BL } else { w[2 * k] },
                    y,
                    self.s(t),
                    self.s(prev),
                ]
            })
            .collect()
    }
}
