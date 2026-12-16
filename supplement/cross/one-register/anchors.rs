// Enumerate every declaration carrying a distinguished record using the other price table.
// No exterior role or request is imposed in this enumeration.
type GState = (usize, u16, usize);
struct AnchoredSearch<'a> {
    f: &'a Frames,
    p: &'a Table,
    words: Vec<[u16; 2]>,
    adj: Vec<Vec<usize>>,
    c: u16,
    root: usize,
    a: E,
    all: &'a mut super::Anchored,
    targets: &'a HashSet<E>,
    lower: HashMap<GState, i64>,
    calls: [u64; 7],
    w: [E; 24],
}
impl AnchoredSearch<'_> {
    // A physical pair transition consumes the length of the first word.
    fn options(&self, (v, x, left): GState) -> Vec<(GState, E, i64)> {
        let f = self.f;
        let [a, b] = self.words[v];
        let used = f.d.words[a as usize].len();
        let mut found = vec![];
        if used > left {
            return found;
        }
        for &dst in &self.adj[v] {
            if (used == left) != (dst == self.root) {
                continue;
            }
            let [mid, c] = self.words[dst];
            assert_eq!(mid, b);
            if v == self.root && c != 219 {
                continue;
            }
            for &y in f.slots(b, c) {
                if v == self.root && y != 582 || used == left && y != 658 {
                    continue;
                }
                let Some(e) = f.e([a, b, c], x, y) else {
                    continue;
                };
                if v == self.root && e != self.a {
                    continue;
                }
                found.push((
                    (dst, y, left - used),
                    e,
                    self.p.term(f, e) - if self.targets.contains(&e) { EXTRA } else { 0 },
                ));
            }
        }
        found
    }
    // A suffix depends on the pair state, the preceding third word and the crossing count.
    fn lower(&mut self, k: GState) -> i64 {
        if k.2 == 0 {
            return 0;
        }
        if let Some(&v) = self.lower.get(&k) {
            return v;
        }
        let mut lo = INF;
        for (next, _, c) in self.options(k) {
            let v = self.lower(next);
            if v < INF {
                lo = lo.min(v + c);
            }
        }
        self.lower.insert(k, lo);
        lo
    }
    fn walk(&mut self, k: GState, d: usize, left: i64) {
        self.calls[1] += 1;
        if self.lower(k) > left {
            return;
        }
        if k.2 == 0 {
            assert!(k.0 == self.root && k.1 == 658 && d >= 4);
            let f = self.f;
            let p = self.p;
            let w = &self.w[..d];
            assert_eq!(w[0], self.a);
            let mut rest = left - p.restore(f, w[d - 1], w[0]);
            rest -= p.center(f, [w[d - 1], w[d - 2], w[0]]);
            rest -= p.center(f, [w[0], w[d - 1], w[1]]);
            rest -= p.difference(f, w);
            if rest < 0 {
                return;
            }
            let n = w.iter().filter(|e| self.targets.contains(*e)).count() as i64;
            assert!(n > 0);
            self.calls[2] += 1;
            let s0 = p.tau * d as i64 + n * EXTRA - rest;
            if rest == 0 {
                self.calls[3] += 1;
            }
            let t = w.iter().map(|x| x[1]).collect::<Vec<_>>();
            let y = w.iter().map(|x| x[3]).collect::<Vec<_>>();
            let can = owner(f, &t, &y);
            if rest > 0 {
                let candidate = (s0, n);
                if let Some(known) = self.all.insert(can[..2 * d].to_vec(), candidate) {
                    assert_eq!(known, candidate);
                }
                if s0 >= p.tau * d as i64 {
                    self.calls[4] += 1;
                }
            }
            return;
        }
        for (next, e, c) in self.options(k) {
            let mut rem = left - c;
            if self.lower(next) > rem {
                continue;
            }
            if d > 0 {
                rem -= self.p.restore(self.f, self.w[d - 1], e);
            }
            if d > 1 {
                rem -= self.p.center(self.f, [self.w[d - 1], self.w[d - 2], e]);
            }
            self.w[d] = e;
            self.walk(next, d + 1, rem);
        }
    }
    // Allow both orientations and every way to put the anchor in the literal frame.
    fn process(&mut self, o: &pricer::Orbit, width: usize) {
        let n = o.states.len() - 1;
        for refl in [false, true] {
            let mut adj = vec![vec![]; n];
            for v in 0..n {
                for e in o.next(v) {
                    let w = e.dst as usize;
                    if refl {
                        adj[w].push(v);
                    } else {
                        adj[v].push(w);
                    }
                }
            }
            let labels = (0..n)
                .map(|v| {
                    let t = [o.states[v].tile, o.second_tile(v)];
                    if refl {
                        [t[1], t[0]].map(|x| self.f.d.rev[x as usize])
                    } else {
                        t
                    }
                })
                .collect::<Vec<_>>();
            self.adj = adj;
            for g in 0..48 {
                let map = |x: u16| self.f.d.maps[g][x as usize];
                let roots = (0..n)
                    .filter(|&v| {
                        labels[v].map(map) == [self.c, 473]
                            && self.adj[v].iter().any(|&t| map(labels[t][1]) == 219)
                    })
                    .collect::<Vec<_>>();
                if roots.is_empty() {
                    continue;
                }
                self.words = labels.iter().map(|x| x.map(map)).collect();
                for r in roots {
                    self.calls[0] += 1;
                    self.root = r;
                    self.lower.clear();
                    self.walk((r, 658, width), 0, 12 * super::D);
                    self.calls[5] += self.lower.len() as u64;
                    if refl {
                        self.calls[6] += 1;
                    }
                }
            }
        }
    }
}
const EXTRA: i64 = 34 * (super::D / 1000);
fn anchored(cat: &pricer::Pricer, f: &Frames, q: &mut Table) -> super::Anchored {
    q.tau = 140175 * (super::D / 1000000);
    let mut targets = HashSet::new();
    for c in [783, 733] {
        let a = [c, 473, 219, 582, 814, 897];
        for e in [a, f.h(a)] {
            for g in 0..48 {
                let h = f.orient(e, g);
                assert!(targets.insert(h));
            }
        }
    }
    let mut all = std::collections::BTreeMap::new();
    for c in [783, 733] {
        let a = [c, 473, 219, 582, 814, 897];
        assert!(f.slots(c, 473).contains(&658));
        let mut v = AnchoredSearch {
            f,
            p: q,
            words: vec![],
            adj: vec![],
            c,
            root: 0,
            a,
            all: &mut all,
            targets: &targets,
            lower: HashMap::new(),
            calls: [0; 7],
            w: [[BL; 6]; 24],
        };
        for o in cat.orbits() {
            let (_, mask) = cat.scaffold(o.scaffold);
            v.process(o, 24 - 2 * mask.count_ones() as usize);
        }
        assert_eq!(v.calls[3], 0);
        println!(
            "anchored {c} cumulative {} roots/visits/eligible/ties/extra/states/mirrors {:?}",
            v.all.len(),
            v.calls
        );
    }
    println!("Distinct anchored declarations {}", all.len());

    assert_eq!(all.len(), 34933);
    all
}
