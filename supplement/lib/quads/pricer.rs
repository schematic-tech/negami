//! Scoring of four consecutive physical contact words. This is the
//! directed line graph of the three-word scoring automaton, with invalid
//! tiles crossing the seam removed by a four-slot disjointness test.
#[path = "../../lib/triples/pricer.rs"]
#[allow(dead_code)]
mod triple;
pub use self::triple::{Edge, Orbit, State, Witness};
use std::{
    collections::HashMap,
    sync::atomic::{AtomicUsize, Ordering},
    thread,
};
const N: usize = 1296;
type Term = [u16; 4];

struct Sym {
    forward: Vec<Vec<usize>>,
    reverse: Vec<Vec<usize>>,
}
impl Sym {
    fn new(m: &[Vec<u16>]) -> Self {
        let choices = |h: usize| {
            (0..N)
                .map(|i| {
                    let b = (h..h + 48).map(|k| m[k][i]).min().unwrap();
                    (h..h + 48).filter(|&k| m[k][i] == b).collect()
                })
                .collect()
        };
        Self {
            forward: choices(0),
            reverse: choices(48),
        }
    }
    #[inline]
    fn key(&self, a: Term, m: &[Vec<u16>]) -> Term {
        let [x, y, z, w] = a.map(|x| x as usize);
        let mut best = [u16::MAX; 4];
        for &k in &self.forward[x] {
            let p = &m[k];
            best = best.min([p[x], p[y], p[z], p[w]]);
        }
        for &k in &self.reverse[w] {
            let p = &m[k];
            best = best.min([p[w], p[z], p[y], p[x]]);
        }
        best
    }
}
pub struct Pricer {
    triple: triple::Pricer,
    orbits: Vec<Orbit>,
    sy: Sym,
    terms: Vec<Term>,
    ids: HashMap<Term, u32>,
    removed: [usize; 2],
}
pub fn prepare() -> Pricer {
    let triple = triple::prepare();
    let mut orbits = vec![];
    let mut terms = vec![];
    let mut ids = HashMap::new();
    let mut removed = [0; 2];
    let sy = Sym::new(triple.actions());
    let slots: Vec<_> = (0..N).map(|i| triple.tile_slots(i)).collect();
    for o in triple.orbits() {
        let n = o.states.len() - 1;
        let ab: Vec<_> = (0..n)
            .map(|v| [o.states[v].tile, o.second_tile(v)])
            .collect();
        let mut code = vec![u32::MAX; o.edges.len()];
        let mut states = Vec::with_capacity(o.edges.len() + 1);
        let mut roots = 0;
        // A lifted state is one valid underlying transition (A,B,C).
        for v in 0..n {
            let [a, b] = ab[v];
            let sa = slots[a as usize];
            let sb = slots[b as usize];
            assert_eq!(sa & sb, 0);
            for (j, e) in o.next(v).iter().enumerate() {
                let [b2, c] = ab[e.dst as usize];
                assert_eq!(b, b2);
                if (sa | sb) & slots[c as usize] != 0 {
                    removed[0] += 1;
                    continue;
                }
                code[o.states[v].first as usize + j] = states.len() as u32;
                if v < o.roots {
                    roots += 1;
                }
                states.push(State {
                    tile: a,
                    start: o.states[v].start,
                    first: 0,
                });
            }
        }
        let mut edges = Vec::with_capacity(o.edges.len() * 7);
        let mut raw = HashMap::<Term, u32>::new();
        for v in 0..n {
            let [a, b] = ab[v];
            for (j, e) in o.next(v).iter().enumerate() {
                let src = code[o.states[v].first as usize + j];
                if src == u32::MAX {
                    continue;
                }
                let src = src as usize;
                states[src].first = edges.len() as u32;
                let u = e.dst as usize;
                let c = ab[u][1];
                let occupied = slots[a as usize] | slots[b as usize] | slots[c as usize];
                for (k, f) in o.next(u).iter().enumerate() {
                    let d = ab[f.dst as usize][1];
                    if occupied & slots[d as usize] != 0 {
                        removed[1] += 1;
                        continue;
                    }
                    let dst = code[o.states[u].first as usize + k];
                    assert_ne!(dst, u32::MAX);
                    assert!((dst as usize) < roots || dst as usize > src);
                    let q = [a, b, c, d];
                    let term = *raw.entry(q).or_insert_with(|| {
                        let q = sy.key(q, triple.actions());
                        *ids.entry(q).or_insert_with(|| {
                            terms.push(q);
                            (terms.len() - 1) as u32
                        })
                    });
                    edges.push(Edge { dst, term });
                }
                assert!((states[src].first as usize) < edges.len());
            }
        }
        states.push(State {
            tile: u16::MAX,
            start: u8::MAX,
            first: edges.len() as u32,
        });
        orbits.push(Orbit {
            scaffold: o.scaffold,
            multiplicity: o.multiplicity,
            states,
            edges,
            roots,
        });
    }
    Pricer {
        triple,
        orbits,
        sy,
        terms,
        ids,
        removed,
    }
}
impl Pricer {
    pub fn terms(&self) -> &[[u16; 4]] {
        &self.terms
    }
    pub fn orbits(&self) -> &[Orbit] {
        &self.orbits
    }
    pub fn actions(&self) -> &[Vec<u16>] {
        self.triple.actions()
    }
    pub fn scaffold(&self, id: usize) -> ([u8; 6], u8) {
        self.triple.scaffold(id)
    }
    pub fn stats(&self) -> (usize, usize, usize, usize, usize, usize) {
        (
            self.orbits.iter().map(|o| o.multiplicity).sum(),
            self.orbits.len(),
            self.terms.len(),
            self.orbits.iter().map(|o| o.roots).sum(),
            self.orbits.iter().map(|o| o.states.len() - 1).sum(),
            self.orbits.iter().map(|o| o.edges.len()).sum(),
        )
    }
    pub fn excluded(&self) -> [usize; 2] {
        self.removed
    }
    pub fn term_index(&self, a: usize, b: usize, c: usize, d: usize) -> usize {
        let q = [a, b, c, d].map(|x| {
            assert!(x < N);
            x as u16
        });
        self.ids[&self.sy.key(q, self.actions())] as usize
    }
    pub fn verify_symmetry<F: Fn(usize, usize, usize, usize) -> i64>(&self, f: &F) {
        for &q in &self.terms {
            let [a, b, c, d] = q.map(|x| x as usize);
            let z = f(a, b, c, d);
            for (k, m) in self.actions().iter().enumerate() {
                let [x, y, v, w] =
                    if k < 48 { [a, b, c, d] } else { [d, c, b, a] }.map(|j| m[j] as usize);
                assert_eq!(f(x, y, v, w), z);
            }
        }
    }
    fn replay<F: Fn(usize, usize, usize, usize) -> i64>(&self, f: &F, w: &Witness) {
        self.triple.replay_geometry(w);
        let ts = &w.tiles;
        let n = ts.len();
        let cost = (0..n)
            .map(|j| f(ts[j], ts[(j + 1) % n], ts[(j + 2) % n], ts[(j + 3) % n]) as i128)
            .sum::<i128>();
        assert_eq!(cost, w.score as i128);
    }
    fn search(
        &self,
        costs: &[i64],
        threshold: i64,
        lo: usize,
        hi: usize,
        threads: usize,
        mode: Option<Option<usize>>,
    ) -> (Vec<Witness>, bool) {
        assert!(lo >= 4 && lo <= hi && hi <= 24 && (1..=16).contains(&threads));
        assert!(mode.flatten().is_none_or(|v| v > 0 && v <= 100_000));
        assert_eq!(costs.len(), self.terms.len());
        assert!(costs.iter().all(|v| v.unsigned_abs() <= 1 << 52));
        let next = AtomicUsize::new(0);
        let (mut out, complete) = thread::scope(|s| {
            let mut jobs = vec![];
            for _ in 0..threads {
                jobs.push(s.spawn(|| {
                    let mut ws = vec![];
                    let mut ok = true;
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        if i >= self.orbits.len() {
                            break;
                        }
                        let o = &self.orbits[i];
                        let width = 24 - 2 * self.scaffold(o.scaffold).1.count_ones() as usize;
                        if lo > width || 5 * hi < width {
                            continue;
                        }
                        if let Some(cap) = mode {
                            let (cand, all) =
                                self.triple.solve_lifted_roots(o, costs, threshold, cap);
                            ws.extend(cand);
                            ok &= all;
                        } else if let Some(w) =
                            self.triple.solve_lifted(o, costs, threshold, lo, hi)
                        {
                            ws.push(w)
                        }
                    }
                    for w in &ws {
                        assert!((lo..=hi).contains(&w.tiles.len()) && w.score < threshold);
                        self.replay(&|a, b, c, d| costs[self.term_index(a, b, c, d)], w);
                    }
                    (ws, ok)
                }));
            }
            let mut all = vec![];
            let mut complete = true;
            for j in jobs {
                let (v, ok) = j.join().unwrap();
                all.extend(v);
                complete &= ok;
            }
            (all, complete)
        });
        out.sort_unstable_by(|a, b| {
            (a.score, a.scaffold, a.cut, &a.tiles).cmp(&(b.score, b.scaffold, b.cut, &b.tiles))
        });
        (out, complete)
    }
    pub fn minima_terms(
        &self,
        costs: &[i64],
        threshold: i64,
        lo: usize,
        hi: usize,
        threads: usize,
    ) -> Vec<Witness> {
        self.search(costs, threshold, lo, hi, threads, None).0
    }
    pub fn minima_by_root_terms(
        &self,
        costs: &[i64],
        threshold: i64,
        threads: usize,
    ) -> Vec<Witness> {
        self.search(costs, threshold, 4, 24, threads, Some(None)).0
    }
    pub fn below_terms(
        &self,
        costs: &[i64],
        threshold: i64,
        cap_per_orbit: usize,
        threads: usize,
    ) -> (Vec<Witness>, bool) {
        self.search(costs, threshold, 4, 24, threads, Some(Some(cap_per_orbit)))
    }
    pub fn near_terms(
        &self,
        costs: &[i64],
        cap_per_orbit: usize,
        threads: usize,
    ) -> (Vec<Witness>, bool) {
        let optimum = self
            .minima_terms(costs, i64::MAX, 4, 24, threads)
            .into_iter()
            .next()
            .unwrap();
        let (mut out, ok) = self.below_terms(
            costs,
            optimum.score + optimum.score.abs() / 100 + 1,
            cap_per_orbit,
            threads,
        );
        if out[0].score > optimum.score {
            let i = out
                .iter()
                .rposition(|w| w.scaffold == optimum.scaffold)
                .unwrap();
            out.remove(i);
            out.insert(0, optimum);
        }
        (out, ok)
    }
    pub fn price_terms(&self, costs: &[i64], threshold: i64) -> Vec<Vec<usize>> {
        self.minima_terms(costs, threshold, 4, 24, 4)
            .into_iter()
            .map(|w| w.tiles)
            .collect()
    }
    pub fn minima<F: Fn(usize, usize, usize, usize) -> i64 + Sync>(
        &self,
        f: &F,
        threshold: i64,
        lo: usize,
        hi: usize,
        threads: usize,
    ) -> Vec<Witness> {
        let c: Vec<_> = self
            .terms
            .iter()
            .map(|&q| {
                let [a, b, c, d] = q.map(|j| j as usize);
                f(a, b, c, d)
            })
            .collect();
        let ws = self.minima_terms(&c, threshold, lo, hi, threads);
        for w in &ws {
            self.replay(f, w);
        }
        ws
    }
    pub fn price<F: Fn(usize, usize, usize, usize) -> i64 + Sync>(
        &self,
        f: &F,
        threshold: i64,
    ) -> Vec<Vec<usize>> {
        self.minima(f, threshold, 4, 24, 4)
            .into_iter()
            .map(|w| w.tiles)
            .collect()
    }
}
pub fn price<F: Fn(usize, usize, usize, usize) -> i64 + Sync>(
    f: &F,
    threshold: i64,
) -> Vec<Vec<usize>> {
    prepare().price(f, threshold)
}
