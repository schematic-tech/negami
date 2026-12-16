// Literal records have integer IDs. A directed class identifies a step
// only under signed relabelling. Both senses are always entered.
type K = u32;
type L = [K; 2];
type W = i64;
const D: W = D0 as W;
const T: W = 38 * D / 1000;
const B0: W = 85 * D / 1000;
const Q: W = QUAD_ALLOWANCE as W;
#[derive(Default)]
struct Keys {
    ids: Map<E, K>,
    all: Vec<E>,
    rev: Vec<K>,
}
impl Keys {
    fn id(&mut self, k: E) -> K {
        if let Some(&q) = self.ids.get(&k) {
            q
        } else {
            let q = self.all.len() as K;
            self.all.push(k);
            self.ids.insert(k, q);
            q
        }
    }
    fn at(&self, k: E) -> K {
        self.ids[&k]
    }
    fn raw(&self, k: K) -> E {
        self.all[k as usize]
    }
}
fn normal(d: &Globe, a: [E; 2]) -> [E; 2] {
    d.p.iter()
        .map(|p| a.map(|k| k.map(|x| p[x as usize])))
        .min()
        .unwrap()
}
fn both(d: &Globe, a: [E; 2]) -> [[E; 2]; 2] {
    [a, [d.rev(a[1]), d.rev(a[0])]]
}
#[derive(Clone, Copy)]
struct Link {
    v: K,
    c: W,
    k: usize,
}
struct Tab {
    rep: Vec<(L, W)>, // directed only, retaining both senses
    edges: Map<L, W>,
    joins: Map<[K; 3], W>, // in literal walk order
    incoming: Vec<Vec<Link>>,
    outgoing: Vec<Vec<Link>>,
}
fn take<const M: usize>(a: &[W]) -> [E; M] {
    assert_eq!(a.len(), 6 * M);
    std::array::from_fn(|j| std::array::from_fn(|i| u16::try_from(a[6 * j + i]).unwrap()))
}
fn insert<P: std::hash::Hash + Eq>(m: &mut Map<P, W>, k: P, v: W) {
    if let Some(old) = m.insert(k, v) {
        assert_eq!(v, old);
    }
}
impl Tab {
    fn read(
        d: &Globe,
        fit: &Fit,
        keys: &mut Keys,
        prices: Map<[E; 2], W>,
        sums: Vec<([E; 3], W)>,
    ) -> Self {
        let mut rep = vec![];
        let mut edges = Map::new();
        let mut joins = Map::new();
        let mut literals = vec![];
        for (&a, &b) in &prices {
            let k = rep.len();
            rep.push((a.map(|e| keys.id(e)), b));
            assert_eq!(a, normal(d, a));
            for p in &d.p {
                let pair = a.map(|e| e.map(|j| p[j as usize]));
                let [u, v] = pair;
                assert_eq!((u[0], u[5], v[0], v[5]), (BL, BL, BL, BL));
                assert!(fit.ok(u, v));
                let l = pair.map(|e| keys.id(e));
                if let Some(old) = edges.insert(l, b) {
                    assert_eq!(old, b)
                } else {
                    literals.push((l, b, k));
                }
            }
        }
        for ([u, v, w], c) in sums {
            for a in [[w, u, v], [d.rev(v), d.rev(u), d.rev(w)]] {
                for p in &d.p {
                    let k = a.map(|e| keys.at(e.map(|j| p[j as usize])));
                    assert!(edges.contains_key(&[k[0], k[1]]) && edges.contains_key(&[k[1], k[2]]));
                    insert(&mut joins, k, c);
                }
            }
        }
        let mut incoming = vec![vec![]; keys.all.len()];
        let mut outgoing = incoming.clone();
        for ([x, y], c, k) in literals {
            incoming[y as usize].push(Link { v: x, c, k });
            outgoing[x as usize].push(Link { v: y, c, k });
        }
        println!(
            "rep={} literal={} joins={}",
            rep.len(),
            edges.len(),
            joins.len()
        );
        Self {
            rep,
            edges,
            joins,
            incoming,
            outgoing,
        }
    }
    fn preds(&self, u: K) -> &[Link] {
        self.incoming
            .get(u as usize)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }
    fn succ(&self, v: K) -> &[Link] {
        self.outgoing
            .get(v as usize)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }
    fn z(&self, l: K, v: K, r: K) -> W {
        self.joins.get(&[l, v, r]).copied().unwrap_or(0)
    }
}
struct Bounds {
    old: Tab,
    hot: Tab,
    cold: Map<L, W>,
    keys: Keys,
    active: Map<Vec<i64>, i64>,
    p: Vec<[W; 2]>,
    exception: Map<L, W>,
}
impl Bounds {
    fn read(d: &Globe, fit: &Fit) -> Self {
        let mut keys = Keys::default();
        let mut b = Map::new();
        let mut z = vec![];
        for l in txt(FEES).lines() {
            match l.as_bytes()[0] {
                b'Q' => {
                    let a = nums(l);
                    assert!(a[0] <= 3 * D / 4);
                    for pair in both(d, take(&a[1..])) {
                        insert(&mut b, normal(d, pair), a[0]);
                    }
                }
                b'Z' => {
                    let a = nums(l);
                    assert!(a[0] >= 0);
                    z.push((take(&a[1..]), a[0]));
                }
                _ => {}
            }
        }
        let old = Tab::read(d, fit, &mut keys, b, z);
        let mut active = Map::new();
        let mut signs = Set::new();
        for l in txt(ACTIVE).lines() {
            let a = nums(l);
            let e = d.ring(&a[2..]);
            assert!(a[0] >= 0);
            assert!(active.insert(a[2..].to_vec(), a[0]).is_none());
            for i in 0..e.len() {
                if e[i][3] == BL {
                    let q = [x(e[i]), e[(i + 1) % e.len()]];
                    signs.extend(both(d, q));
                }
            }
        }
        let signs: Set<_> = signs.into_iter().map(|pair| normal(d, pair)).collect();
        let mut n = Map::new();
        let mut r = vec![];
        let mut cold = Map::new();
        for f in ["marks", "roles", "extra"] {
            for l in txt(f).lines() {
                let a = nums(l);
                match l.as_bytes()[0] {
                    b'Q' => {
                        assert!(a[0] <= T);
                        for pair in both(d, take(&a[1..])) {
                            insert(&mut n, normal(d, pair), a[0]);
                        }
                    }
                    b'R' => {
                        assert!(a[0] <= B0);
                        r.push((take(&a[1..]), a[0]));
                    }
                    b'B' => {
                        assert!(a[0] >= 0);
                        for pair in both(d, take(&a[1..])) {
                            for p in &d.p {
                                insert(
                                    &mut cold,
                                    pair.map(|e| keys.id(e.map(|j| p[j as usize]))),
                                    a[0],
                                );
                            }
                        }
                    }
                    b'D' | b'V' => {}
                    _ => panic!(),
                }
            }
        }
        assert!(n.keys().all(|k| signs.contains(k)));
        for l in signs {
            n.entry(l).or_insert(0);
        }
        let hot = Tab::read(d, fit, &mut keys, n, r);
        keys.rev = keys.all.iter().map(|&e| keys.at(d.rev(e))).collect();
        println!(
            "active={} ids={} initial B max={:?} hot N max={:?} hot z max={:?}",
            active.len(),
            keys.all.len(),
            old.edges.values().max(),
            hot.edges.values().max(),
            hot.joins.values().max()
        );
        let p = vec![[0; 2]; keys.all.len()];
        Self {
            old,
            hot,
            cold,
            active,
            keys,
            p,
            exception: Map::new(),
        }
    }
    fn arcs(&mut self) {
        // Fix the second step, enumerate all literal predecessors. The
        // ordinary two-step price has a single join term. For a walk of
        // joins we use a doubled join term and one copy of each step.
        let h = &self.old;
        let n = h.rep.len();
        let mut edges = Vec::with_capacity(9200000);
        let mut two = vec![0; n];
        for (k, &([a, b], v)) in h.rep.iter().enumerate() {
            for l in h.preds(a) {
                let z = h.z(l.v, a, b);
                two[l.k] = two[l.k].max(l.c + v + z);
                edges.push((l.k, k, l.c + v + 2 * z));
            }
        }
        for (i, r) in h.outgoing.iter().enumerate() {
            for link in r {
                self.p[i][0] = self.p[i][0].max(link.c);
                self.p[i][1] = self.p[i][1].max(link.c).max(two[link.k]);
            }
        }
        println!(
            "arcs={} p1,p2={:?}",
            edges.len(),
            [0, 1].map(|j| self.p.iter().map(|x| x[j]).max().unwrap())
        );
        let mut vals = vec![0; n];
        for j in 1..=3 {
            let mut more = vec![0; n];
            for &(u, v, c) in &edges {
                more[v] = more[v].max(vals[u] + c);
            }
            vals = more;
            let peak = *vals.iter().max().unwrap();
            println!("max weight of at most {j} joins, incoming = {peak}");
            assert!(peak <= 2 * C5 as i64);
        }
        // Solve the opposite (incoming) dual, in-place relaxations.
        // Enumerate a final pass separately.
        vals.fill(0);
        let m = 9 * D / 8;
        for _ in 0..100 {
            let mut changed = false;
            for &(u, v, c) in &edges {
                let t = vals[u] + c - m;
                if t > vals[v] {
                    vals[v] = t;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        assert!(vals.iter().all(|&z| z >= 0 && z <= 2 * m));
        for &(u, v, c) in &edges {
            assert!(c <= m + vals[v] - vals[u]);
        }
        println!("incoming dual max={} M={}", vals.iter().max().unwrap(), m);
    }
    fn halves(&self, a: K, b: K) -> W {
        let [x, p] = self.p[self.keys.rev[a as usize] as usize];
        let [y, q] = self.p[b as usize];
        ((x + y).max(p).max(q) + 1) / 2
    }
    fn base(&self, u: K, v: K) -> W {
        self.old.edges.get(&[u, v]).copied().unwrap_or_else(|| {
            let e = self.exception.get(&[u, v]).copied().unwrap_or(0);
            -self.halves(u, v).max(e)
        })
    }
    fn test_old(&mut self, d: &Globe, f: &Fit) {
        let h = &self.old;
        let mut nquad = 0usize;
        let mut listed = 0;
        let mut peak = W::MIN;
        let mut pent = W::MIN;
        let mut n5 = 0;
        let mut heavy = 0;
        let mut missing = 0;
        let filter = 7 * D / 10; // smaller threshold than 3/4
        assert!(5 * filter < 2 * (C5 as W));
        for &([u, v], b) in &h.rep {
            let right: Vec<_> = h
                .succ(v)
                .iter()
                .map(|r| (r.v, self.keys.raw(r.v), r.c + h.z(u, v, r.v)))
                .collect();
            for l in h.preds(u) {
                let w = l.v;
                let we = self.keys.raw(w);
                let old = l.c + b + h.z(w, u, v);
                let large = 2 * old - b - l.c >= filter;
                heavy += usize::from(large);
                for &(s, se, vright) in &right {
                    nquad += 1;
                    let path = old + vright;
                    if large {
                        for z in h.preds(w) {
                            let t = z.v;
                            if let Some(&a) = h.edges.get(&[s, t]) {
                                let cost =
                                    path + a + z.c + h.z(v, s, t) + h.z(s, t, w) + h.z(t, w, u);
                                n5 += 1;
                                pent = pent.max(cost);
                            }
                        }
                    }
                    // Every listed step passed the full marked test on
                    // insertion. A missing closing step only needs an
                    // exception if its three half bounds do not suffice.
                    if !f.pair(se, we) {
                        continue;
                    }
                    if let Some(&p) = h.edges.get(&[s, w]) {
                        let tot = path + p + h.z(v, s, w) + h.z(s, w, u);
                        listed += 1;
                        peak = peak.max(tot);
                    } else if path > self.halves(s, w) {
                        if !f.ok(se, we) {
                            continue;
                        }
                        missing += 1;
                        for p in &d.p {
                            let key = [se, we].map(|e| self.keys.at(e.map(|i| p[i as usize])));
                            let amount = self.exception.entry(key).or_insert(0);
                            *amount = (*amount).max(path);
                        }
                    }
                }
            }
        }
        for (&[a, b], &q) in &self.exception {
            assert_eq!(
                q,
                self.exception[&[self.keys.rev[b as usize], self.keys.rev[a as usize]]]
            );
            assert!(q > self.halves(a, b));
        }
        println!(
            "direct 4 paths={nquad}, listed={listed}, max={peak}, over_half physical={missing} literal exceptions={}",
            self.exception.len()
        );
        println!(
            "pentagon threshold={filter} heavy pairs={heavy}, listed returns={n5}, max={pent}"
        );
        assert!(peak <= 0 && pent as Z <= C5);
    }
    fn quad(&self, q: [K; 4], a: [bool; 4]) -> W {
        let mut tot = 0;
        for i in 0..4 {
            let l = (i + 3) % 4;
            let r = (i + 1) % 4;
            let [w, u, v] = [q[l], q[i], q[r]];
            tot += self.base(u, v) + self.old.z(w, u, v);
            if a[i] {
                tot += self.hot.edges[&[u, v]];
                if a[l] {
                    tot += self.hot.z(w, u, v);
                }
            } else {
                tot -= T + self.cold.get(&[u, v]).copied().unwrap_or(0);
            }
        }
        tot
    }
    fn test_d4(&self, f: &Fit) {
        let h = &self.hot;
        let mut n = [0usize; 3];
        let mut peak = [W::MIN; 3];
        for &([u, v], b) in &h.rep {
            for left in h.preds(u) {
                let w = left.v;
                let inc = left.c + b + h.z(w, u, v) - 2 * T;
                if inc > 0 {
                    // Two consecutive active positions. If both remaining
                    // steps are gaps, use their separate p2 bounds and
                    // Phi0 <= 0. Otherwise at least one neighboring record
                    // gives the hidden record s. Drop both h0 credits.
                    n[0] += 1;
                    let estimate = self.base(w, u) + self.base(u, v) + self.old.z(w, u, v)
                        - (self.p[self.keys.rev[v as usize] as usize][1] + 1) / 2
                        - (self.p[w as usize][1] + 1) / 2;
                    peak[0] = peak[0].max(inc + estimate.min(0));
                    for o in self.old.preds(w).iter().chain(self.old.succ(v)) {
                        let s = o.v;
                        if !f.ok(self.keys.raw(v), self.keys.raw(s))
                            || !f.ok(self.keys.raw(s), self.keys.raw(w))
                        {
                            continue;
                        }
                        let full = self.quad([w, u, v, s], [true, true, false, false])
                            + self.cold.get(&[v, s]).copied().unwrap_or(0)
                            + self.cold.get(&[s, w]).copied().unwrap_or(0);
                        peak[0] = peak[0].max(full);
                    }
                }
                for right in h.succ(v) {
                    let s = right.v;
                    // Three active steps now fix the return. A cold
                    // closing step uses its full h0 deduction here.
                    if !f.ok(self.keys.raw(s), self.keys.raw(w)) {
                        continue;
                    }
                    for i in 1..=2 {
                        if i == 2 && !h.edges.contains_key(&[s, w]) {
                            continue;
                        }
                        let full = self.quad([w, u, v, s], [true, true, true, i == 2]);
                        n[i] += 1;
                        peak[i] = peak[i].max(full);
                    }
                }
            }
        }
        println!("D4 counts {n:?} maxima {peak:?}");
        assert!(peak.iter().all(|&v| v <= Q));
    }
}
