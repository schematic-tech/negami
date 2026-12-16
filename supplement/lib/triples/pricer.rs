//! Exact cyclic owner separation for signed-permutation and reflection
//! invariant context scores on actual ordered triples of raw tile IDs.
//! A score is R(A,B,C), not R(A,B,C*). Each cycle charges all centres.
//! The nontrivial symmetry hypothesis is part of each public pricing API.

use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

const DICTIONARY: &str =
    include_str!("../../generated/dictionary.tsv");
const N: usize = 1296;
const INF: i64 = i64::MAX / 3;
const MAX_LAYER: usize = 24;

#[derive(Clone, Debug)]
struct Tile {
    pairs: Vec<(u8, u8)>,
    force_x: u16,
    force_y: u16,
    kind: u8,
    reciprocal: u16,
    slots: u64,
}

#[inline]
fn base_edge(x: u8, y: u8) -> u16 {
    let (a, b) = if x < y { (x, y) } else { (y, x) };
    assert!(a < b && b < 6);
    1u16 << (a * (11 - a) / 2 + b - a - 1)
}
fn dictionary() -> Vec<Tile> {
    let mut out = Vec::with_capacity(N);
    for line in DICTIONARY.lines() {
        let mut words = line.split('\t');
        let id: usize = words.next().unwrap().parse().unwrap();
        assert_eq!(id, out.len());
        let reciprocal = words.next().unwrap().parse().unwrap();
        let s = words.next().unwrap();
        assert!(words.next().is_none());
        let (p, s) = s
            .strip_prefix("TileKey { pairs: [")
            .unwrap()
            .split_once("], force_x: ")
            .unwrap();
        let (fx, s) = s.split_once(", force_y: ").unwrap();
        let (fy, k) = s.split_once(", kind: ").unwrap();
        let mut slots = 0u64;
        let pairs: Vec<_> = p
            .split("), (")
            .map(|z| {
                let (x, y) = z
                    .trim_start_matches('(')
                    .trim_end_matches(')')
                    .split_once(", ")
                    .unwrap();
                let (x, y): (u8, u8) = (x.parse().unwrap(), y.parse().unwrap());
                assert!(x < 6 && y < 6 && x / 2 != y / 2);
                let bit = 1u64 << (6 * x + y);
                assert_eq!(slots & bit, 0);
                slots |= bit;
                (x, y)
            })
            .collect();
        let kind = k.strip_suffix(" }").unwrap().parse().unwrap();
        assert!((1..=5).contains(&pairs.len()));
        out.push(Tile {
            pairs,
            force_x: fx.parse().unwrap(),
            force_y: fy.parse().unwrap(),
            kind,
            reciprocal,
            slots,
        });
    }
    assert_eq!(out.len(), N);
    for (i, t) in out.iter().enumerate() {
        let r = &out[t.reciprocal as usize];
        assert_eq!(r.reciprocal as usize, i);
        assert_eq!((t.force_x, t.force_y), (r.force_y, r.force_x));
        assert!(r
            .pairs
            .iter()
            .copied()
            .eq(t.pairs.iter().rev().map(|&(x, y)| (y, x))));
    }
    out
}

#[derive(Clone, Debug)]
struct Scaffold {
    order: [u8; 6],
    mask: u8,
    own: u16,
    need: u64,
    active: Vec<u8>,
}
impl Scaffold {
    fn make(order: [u8; 6], mask: u8) -> Option<Self> {
        let mut own = 0u16;
        for i in 0..6 {
            if mask & (1 << i) != 0 {
                let (x, y) = (order[i], order[(i + 1) % 6]);
                if x / 2 == y / 2 {
                    return None;
                }
                own |= base_edge(x, y);
            }
        }
        let mut need = 0u64;
        let mut active = Vec::new();
        for x in order {
            for y in 0..6u8 {
                if x / 2 != y / 2 && own & base_edge(x, y) == 0 {
                    need |= 1u64 << (6 * x + y);
                    active.push(x);
                }
            }
        }
        assert_eq!(active.len(), 24 - 2 * mask.count_ones() as usize);
        Some(Self {
            order,
            mask,
            own,
            need,
            active,
        })
    }
    fn fits(&self, t: &Tile, p: usize) -> bool {
        if t.force_x & !self.own != 0 || t.slots & !self.need != 0 {
            return false;
        }
        let mut claimed = 0;
        for (i, &(x, y)) in t.pairs.iter().enumerate() {
            if self.active[(p + i) % self.active.len()] != x {
                return false;
            }
            for (j, &(u, v)) in t.pairs[..i].iter().enumerate() {
                if v != y || u == x || self.own & base_edge(x, u) == 0 {
                    continue;
                }
                if i != j + 1 {
                    return false;
                }
                let bit = base_edge(x, u);
                assert_eq!(claimed & bit, 0);
                claimed |= bit;
            }
        }
        assert_eq!(t.force_x & !claimed, 0);
        // A claim contains the unique adjacent slot pair across this
        // physical leaf boundary. No two disjoint tiles can both claim it.
        true
    }
}
fn all_scaffolds() -> Vec<Scaffold> {
    fn go(a: &mut [u8; 6], i: usize, out: &mut Vec<Scaffold>) {
        if i == 6 {
            for m in 0..64 {
                if let Some(s) = Scaffold::make(*a, m) {
                    out.push(s)
                }
            }
            return;
        }
        for j in i..6 {
            a.swap(i, j);
            go(a, i + 1, out);
            a.swap(i, j);
        }
    }
    let mut v = vec![];
    go(&mut [0, 1, 2, 3, 4, 5], 1, &mut v);
    v.sort_unstable_by_key(|s| (s.order, s.mask));
    assert_eq!(v.len(), 4096);
    assert_eq!(v.iter().map(|s| s.active.len()).sum::<usize>(), 76416);
    v
}
fn signed_maps() -> Vec<[u8; 6]> {
    let mut maps = vec![];
    for a in 0u8..6 {
        for b in 0u8..6 {
            for c in 0u8..6 {
                if a / 2 != b / 2 && a / 2 != c / 2 && b / 2 != c / 2 {
                    maps.push([a, a ^ 1, b, b ^ 1, c, c ^ 1]);
                }
            }
        }
    }
    assert_eq!(maps.len(), 48);
    maps
}
fn classes(ss: &[Scaffold], maps: &[[u8; 6]]) -> Vec<(usize, usize)> {
    let idx: BTreeMap<_, _> = ss
        .iter()
        .enumerate()
        .map(|(i, s)| ((s.order, s.mask), i))
        .collect();
    let mut seen = vec![false; ss.len()];
    let mut reps = vec![];
    for (i, s) in ss.iter().enumerate() {
        if seen[i] {
            continue;
        }
        let mut n = 0;
        for m in maps {
            for rev in [false, true] {
                let zero = s.order.iter().position(|&x| m[x as usize] == 0).unwrap();
                let mut a = [0u8; 6];
                let mut mask = 0;
                for k in 0..6 {
                    let j = if rev {
                        (zero + 6 - k) % 6
                    } else {
                        (zero + k) % 6
                    };
                    a[k] = m[s.order[j] as usize];
                    let h = if rev { (j + 5) % 6 } else { j };
                    mask |= ((s.mask >> h) & 1) << k;
                }
                let r = idx[&(a, mask)];
                if !seen[r] {
                    seen[r] = true;
                    n += 1;
                }
            }
        }
        assert!(n > 0 && 96 % n == 0);
        reps.push((i, n));
    }
    assert!(seen.iter().all(|&v| v));
    reps
}

struct Sym {
    tile_maps: Vec<Vec<u16>>, // 48 simultaneous label maps, then with reflection.
    first: Vec<Vec<usize>>,
    last: Vec<Vec<usize>>,
}
impl Sym {
    fn build(ts: &[Tile], maps: &[[u8; 6]]) -> Self {
        let idx: BTreeMap<_, _> = ts
            .iter()
            .enumerate()
            .map(|(i, t)| (t.pairs.clone(), i as u16))
            .collect();
        assert_eq!(idx.len(), N);
        let mut tile_maps = vec![];
        for rev in [false, true] {
            for m in maps {
                let map_mask = |e: u16| {
                    let mut x = 0;
                    for u in 0..6u8 {
                        for v in u + 1..6 {
                            if e & base_edge(u, v) != 0 {
                                x |= base_edge(m[u as usize], m[v as usize]);
                            }
                        }
                    }
                    x
                };
                let mut action = vec![];
                for t in ts {
                    let mut p: Vec<_> = t
                        .pairs
                        .iter()
                        .map(|&(x, y)| (m[x as usize], m[y as usize]))
                        .collect();
                    if rev {
                        p.reverse()
                    }
                    let j = idx[&p];
                    let r = &ts[j as usize];
                    assert_eq!(
                        (r.kind, r.force_x, r.force_y),
                        (t.kind, map_mask(t.force_x), map_mask(t.force_y))
                    );
                    action.push(j);
                }
                tile_maps.push(action);
            }
        }
        let opt = |range: std::ops::Range<usize>| {
            (0..N)
                .map(|i| {
                    let min = range.clone().map(|k| tile_maps[k][i]).min().unwrap();
                    range
                        .clone()
                        .filter(|&k| tile_maps[k][i] == min)
                        .collect::<Vec<_>>()
                })
                .collect()
        };
        let first = opt(0..48);
        let last = opt(48..96);
        Self {
            tile_maps,
            first,
            last,
        }
    }
    #[inline]
    fn normal(&self, a: u16, b: u16, c: u16) -> [u16; 3] {
        let mut best = [u16::MAX; 3];
        for &k in &self.first[a as usize] {
            let p = &self.tile_maps[k];
            best = best.min([p[a as usize], p[b as usize], p[c as usize]]);
        }
        for &k in &self.last[c as usize] {
            let p = &self.tile_maps[k];
            best = best.min([p[c as usize], p[b as usize], p[a as usize]]);
        }
        best
    }
}

#[derive(Debug, Clone, Copy)]
struct Arc {
    tile: u16,
    dst: u16,
}
#[derive(Debug)]
struct Node {
    p: usize,
    mask: u8,
    next: Vec<Arc>,
}
fn layer_graph(s: &Scaffold, ts: &[Tile]) -> Vec<Node> {
    let w = s.active.len();
    let mut idx = [[u16::MAX; 64]; 24];
    let mut nodes = vec![];
    for (p, &x) in s.active.iter().enumerate() {
        let offset = s.active[..p].iter().rev().take_while(|&&v| v == x).count();
        let need = (s.need >> (6 * x)) as u8 & 63;
        for mask in 0u8..64 {
            if mask & !need != 0 || mask.count_ones() as usize != offset {
                continue;
            }
            idx[p][mask as usize] = nodes.len() as u16;
            nodes.push(Node {
                p,
                mask,
                next: vec![],
            });
        }
    }
    for n in &mut nodes {
        let x = s.active[n.p];
        for (i, t) in ts.iter().enumerate() {
            if !s.fits(t, n.p) || (t.slots >> (6 * x)) as u8 & n.mask != 0 {
                continue;
            }
            // Previously traversed leaves are full. A tile may end a leaf
            // only by using every required label there, by cardinality.
            let end = (n.p + t.pairs.len()) % w;
            let y = s.active[end];
            let mask = if y != t.pairs.last().unwrap().0 {
                0
            } else {
                ((t.slots >> (6 * y)) as u8 & 63) | if x == y { n.mask } else { 0 }
            };
            let dst = idx[end][mask as usize];
            assert_ne!(dst, u16::MAX);
            n.next.push(Arc {
                tile: i as u16,
                dst,
            });
        }
    }
    nodes
}
#[derive(Clone, Copy)]
pub struct Edge {
    pub dst: u32,
    pub term: u32,
}
#[derive(Clone, Copy)]
pub struct State {
    pub tile: u16,
    pub start: u8,
    pub first: u32,
}
pub struct Orbit {
    pub scaffold: usize,
    pub multiplicity: usize,
    pub states: Vec<State>,
    pub edges: Vec<Edge>,
    pub roots: usize,
}
impl Orbit {
    fn build(
        s: &Scaffold,
        id: usize,
        multiplicity: usize,
        ts: &[Tile],
        sy: &Sym,
        terms: &mut Vec<[u16; 3]>,
        ids: &mut HashMap<[u16; 3], u32>,
    ) -> Self {
        let ns = layer_graph(s, ts);
        let w = s.active.len();
        let mut pressure = [0usize; 24];
        for n in &ns {
            for a in &n.next {
                for d in 0..ts[a.tile as usize].pairs.len() {
                    pressure[(n.p + d) % w] += ns[a.dst as usize].next.len();
                }
            }
        }
        let cut = (0..w).min_by_key(|&p| pressure[p]).unwrap();
        let key = |p: usize, k: usize| {
            let x = (p + w - cut) % w;
            if x == 0 || x + k > w {
                0usize
            } else {
                x
            }
        };
        // State consists of the start node (including consumed target
        // subset on its current leaf), and first two tiles A,B. The
        // moving transition appends C, charges R(A,B,C), and drops A.
        let mut start: Vec<Vec<u32>> = ns.iter().map(|n| vec![u32::MAX; n.next.len()]).collect();
        let mut order = vec![];
        for (i, n) in ns.iter().enumerate() {
            for (j, a) in n.next.iter().enumerate() {
                order.push((key(n.p, ts[a.tile as usize].pairs.len()), i, j));
            }
        }
        order.sort_unstable();
        let mut size = 0;
        for &(_, i, j) in &order {
            start[i][j] = size;
            size += ns[ns[i].next[j].dst as usize].next.len() as u32;
        }
        let roots = pressure[cut];
        let mut states = Vec::with_capacity(size as usize + 1);
        let mut edges = vec![];
        let mut local = HashMap::<[u16; 3], u32>::new();
        for &(layer, i, j) in &order {
            let a = ns[i].next[j];
            let v = a.dst as usize;
            assert_eq!(states.len(), start[i][j] as usize);
            for (k, b) in ns[v].next.iter().enumerate() {
                let u = b.dst as usize;
                let dst = start[v][k];
                states.push(State {
                    tile: a.tile,
                    start: ns[i].p as u8,
                    first: edges.len() as u32,
                });
                assert_eq!(layer == 0, states.len() <= roots);
                assert!((dst as usize) < roots || dst as usize >= states.len());
                for (j2, c) in ns[u].next.iter().enumerate() {
                    let term = *local.entry([a.tile, b.tile, c.tile]).or_insert_with(|| {
                        let triple = sy.normal(a.tile, b.tile, c.tile);
                        *ids.entry(triple).or_insert_with(|| {
                            let id = terms.len() as u32;
                            terms.push(triple);
                            id
                        })
                    });
                    edges.push(Edge {
                        dst: dst + j2 as u32,
                        term,
                    });
                }
            }
        }
        assert_eq!(states.len(), size as usize);
        states.push(State {
            tile: u16::MAX,
            start: u8::MAX,
            first: edges.len() as u32,
        });
        Self {
            scaffold: id,
            multiplicity,
            states,
            edges,
            roots,
        }
    }
    #[inline(always)]
    pub fn next(&self, v: usize) -> &[Edge] {
        &self.edges[self.states[v].first as usize..self.states[v + 1].first as usize]
    }
    /// The next state's leading tile is independent of which outgoing
    /// transition is used. Each prefix always admits a singleton tile.
    pub fn second_tile(&self, v: usize) -> u16 {
        self.states[self.next(v)[0].dst as usize].tile
    }
    pub fn raw_triple(&self, v: usize, e: Edge) -> [u16; 3] {
        let u = e.dst as usize;
        [
            self.states[v].tile,
            self.states[u].tile,
            self.second_tile(u),
        ]
    }
}

pub struct Pricer {
    ts: Vec<Tile>,
    ss: Vec<Scaffold>,
    os: Vec<Orbit>,
    terms: Vec<[u16; 3]>,
    sy: Sym,
    ids: HashMap<[u16; 3], u32>,
}
pub fn prepare() -> Pricer {
    let ts = dictionary();
    let ss = all_scaffolds();
    let maps = signed_maps();
    let reps = classes(&ss, &maps);
    let sy = Sym::build(&ts, &maps);
    let mut ids = HashMap::new();
    let mut terms = vec![];
    let os = reps
        .into_iter()
        .map(|(i, k)| Orbit::build(&ss[i], i, k, &ts, &sy, &mut terms, &mut ids))
        .collect();
    Pricer {
        ts,
        ss,
        os,
        terms,
        sy,
        ids,
    }
}
impl Pricer {
    /// Immutable graph interface. Real states are 0..states.len()-1;
    /// the final sentinel only records the end offset. Roots are 0..roots.
    /// Every non-root destination is larger than its source.
    pub fn orbits(&self) -> &[Orbit] {
        &self.os
    }
    pub fn scaffold(&self, id: usize) -> ([u8; 6], u8) {
        let s = &self.ss[id];
        (s.order, s.mask)
    }
    /// Signed permutations (indices 0..48), then permutations composed
    /// with reversal of each individual word (indices 48..96).
    pub fn actions(&self) -> &[Vec<u16>] {
        &self.sy.tile_maps
    }
    /// Bit (6*x+y) is the ordered crossing slot from leaf x to label y.
    pub fn tile_slots(&self, id: usize) -> u64 {
        self.ts[id].slots
    }
    pub fn replay_geometry(&self, w: &Witness) {
        let mut copy = w.clone();
        copy.score = 0;
        self.replay(&copy, &|_, _, _| 0)
    }
    // For the four-block line graph, using the identical search invariant.
    pub(crate) fn solve_lifted(
        &self,
        o: &Orbit,
        costs: &[i64],
        threshold: i64,
        lo: usize,
        hi: usize,
    ) -> Option<Witness> {
        Search::new(o, costs, threshold, lo, hi).solve(&self.ss[o.scaffold])
    }
    pub(crate) fn solve_lifted_roots(
        &self,
        o: &Orbit,
        costs: &[i64],
        threshold: i64,
        cap: Option<usize>,
    ) -> (Vec<Witness>, bool) {
        Search::new(o, costs, threshold, 4, 24).multi(&self.ss[o.scaffold], cap)
    }
    pub fn stats(&self) -> (usize, usize, usize, usize, usize, usize) {
        (
            self.os.iter().map(|o| o.multiplicity).sum(),
            self.os.len(),
            self.terms.len(),
            self.os.iter().map(|o| o.roots).sum(),
            self.os.iter().map(|o| o.states.len() - 1).sum(),
            self.os.iter().map(|o| o.edges.len()).sum(),
        )
    }
}

#[derive(Clone, Debug)]
pub struct Witness {
    pub scaffold: usize,
    pub multiplicity: usize,
    pub order: [u8; 6],
    pub mask: u8,
    pub cut: usize,
    pub score: i64,
    pub tiles: Vec<usize>,
}
struct Search<'a> {
    o: &'a Orbit,
    costs: &'a [i64],
    suffix: Vec<i64>,
    best_edge: Vec<u32>,
    arrived: Vec<[i64; 3]>,
    stamp: Vec<[u32; 3]>,
    root: usize,
    best: i64,
    path: [u16; MAX_LAYER],
    winner: Vec<usize>,
    lower_degree: usize,
    upper_degree: usize,
}
impl<'a> Search<'a> {
    fn new(o: &'a Orbit, costs: &'a [i64], threshold: i64, lo: usize, hi: usize) -> Self {
        let n = o.states.len() - 1;
        let mut suffix = vec![0; n];
        let mut best_edge = vec![0; n];
        // Omitting closure to the specified root (and the degree bound)
        // gives a lower bound on every possible suffix ending at any root.
        for v in (0..n).rev() {
            let mut bound = INF;
            for (j, e) in o.next(v).iter().enumerate() {
                let tail = if (e.dst as usize) < o.roots {
                    0
                } else {
                    suffix[e.dst as usize]
                };
                let z = costs[e.term as usize] + tail;
                if z < bound {
                    best_edge[v] = j as u32;
                    bound = z;
                }
            }
            assert!(bound < INF);
            suffix[v] = bound;
        }
        let slots = if lo == 4 && hi == 24 { n } else { n * 8 };
        Self {
            o,
            costs,
            suffix,
            best_edge,
            arrived: vec![[0; 3]; slots],
            stamp: vec![[0; 3]; slots],
            root: 0,
            best: threshold,
            path: [0; MAX_LAYER],
            winner: vec![],
            lower_degree: lo,
            upper_degree: hi,
        }
    }
    fn visit(&mut self, v: usize, k: usize, score: i64) {
        if score + self.suffix[v] >= self.best || k >= self.upper_degree {
            return;
        }
        // At the same root, same node, every future placement and cost
        // agree. For unrestricted 4..24, depths >=3 all admit the same
        // completions (one transition remains; width <=24). Otherwise
        // retain exact depth to allow prescribed final degree restrictions.
        let depth = if self.lower_degree == 4 && self.upper_degree == 24 {
            k.min(3)
        } else {
            k
        };
        if k > 0 {
            let slot = v + (depth - 1) / 3 * (self.o.states.len() - 1);
            let j = (depth - 1) % 3;
            if self.stamp[slot][j] == self.root as u32 + 1 && self.arrived[slot][j] <= score {
                return;
            }
            self.stamp[slot][j] = self.root as u32 + 1;
            self.arrived[slot][j] = score;
        }
        self.path[k] = self.o.states[v].tile;
        let edges = self.o.next(v);
        let first = self.best_edge[v] as usize;
        for j in 0..edges.len() {
            let e = edges[if j == 0 {
                first
            } else if j == first {
                0
            } else {
                j
            }];
            let cost = score + self.costs[e.term as usize];
            let dst = e.dst as usize;
            if dst < self.o.roots {
                if dst == self.root && k + 1 >= self.lower_degree && cost < self.best {
                    self.best = cost;
                    self.winner.clear();
                    self.winner
                        .extend(self.path[..=k].iter().map(|&v| v as usize));
                }
            } else if cost + self.suffix[dst] < self.best {
                self.visit(dst, k + 1, cost);
            }
            if score + self.suffix[v] >= self.best {
                break;
            }
        }
    }
    fn solve(mut self, s: &Scaffold) -> Option<Witness> {
        let mut roots: Vec<_> = (0..self.o.roots)
            .filter(|&v| self.suffix[v] < self.best)
            .collect();
        roots.sort_unstable_by_key(|&v| (self.suffix[v], v));
        let mut cut = 0;
        for root in roots {
            if self.suffix[root] >= self.best {
                break;
            }
            self.root = root;
            let old = self.best;
            self.visit(root, 0, 0);
            if self.best < old {
                cut = self.o.states[root].start as usize;
            }
        }
        if self.winner.is_empty() {
            None
        } else {
            Some(Witness {
                scaffold: self.o.scaffold,
                multiplicity: self.o.multiplicity,
                order: s.order,
                mask: s.mask,
                cut,
                score: self.best,
                tiles: self.winner,
            })
        }
    }
}
impl Pricer {
    pub fn terms(&self) -> &[[u16; 3]] {
        &self.terms
    }
    pub fn term_index(&self, a: usize, b: usize, c: usize) -> usize {
        assert!(a < N && b < N && c < N);
        self.ids[&self.sy.normal(a as u16, b as u16, c as u16)] as usize
    }
    /// Check the symmetry hypothesis over the entire 96-element action
    /// on each term installed in this automaton.
    pub fn verify_symmetry<F: Fn(usize, usize, usize) -> i64>(&self, lookup: &F) {
        for &[a, b, c] in &self.terms {
            let v = lookup(a as usize, b as usize, c as usize);
            for (k, m) in self.sy.tile_maps.iter().enumerate() {
                let [x, y, z] = if k < 48 { [a, b, c] } else { [c, b, a] };
                assert_eq!(
                    lookup(
                        m[x as usize] as usize,
                        m[y as usize] as usize,
                        m[z as usize] as usize
                    ),
                    v,
                    "non-invariant score at {a},{b},{c} under action {k}"
                );
            }
        }
    }
    /// One exact minimum per scaffold orbit if strictly below threshold.
    /// Calling with threshold=i64::MAX returns every feasible orbit minimum.
    /// Lookup must be invariant under all signed permutations and the mirror
    /// (a,b,c) -> (rev(c),rev(b),rev(a)), with abs(score) <= 2^52.
    pub fn minima<F: Fn(usize, usize, usize) -> i64 + Sync>(
        &self,
        lookup: &F,
        threshold: i64,
        lo: usize,
        hi: usize,
        threads: usize,
    ) -> Vec<Witness> {
        let costs: Vec<_> = self
            .terms
            .iter()
            .map(|&[a, b, c]| {
                let v = lookup(a as usize, b as usize, c as usize);
                assert!(v.unsigned_abs() <= 1 << 52);
                v
            })
            .collect();
        let ws = self.minima_terms(&costs, threshold, lo, hi, threads);
        for w in &ws {
            self.replay(w, lookup);
        }
        ws
    }
    /// costs has one entry for each canonical term, in terms() order.
    pub fn minima_terms(
        &self,
        costs: &[i64],
        threshold: i64,
        lo: usize,
        hi: usize,
        threads: usize,
    ) -> Vec<Witness> {
        assert!(lo >= 4 && lo <= hi && hi <= 24);
        assert!((1..=16).contains(&threads));
        assert_eq!(costs.len(), self.terms.len());
        assert!(costs.iter().all(|v| v.unsigned_abs() <= 1 << 52));
        let next = AtomicUsize::new(0);
        let mut out = thread::scope(|s| {
            let mut jobs = vec![];
            for _ in 0..threads {
                jobs.push(s.spawn(|| {
                    let mut answer = vec![];
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        if i >= self.os.len() {
                            break;
                        }
                        let o = &self.os[i];
                        let sc = &self.ss[o.scaffold];
                        if 5 * hi < sc.active.len() || lo > sc.active.len() {
                            continue;
                        }
                        if let Some(w) = Search::new(o, costs, threshold, lo, hi).solve(sc) {
                            self.replay(&w, &|a, b, c| costs[self.term_index(a, b, c)]);
                            assert!((lo..=hi).contains(&w.tiles.len()) && w.score < threshold);
                            answer.push(w);
                        }
                    }
                    answer
                }));
            }
            jobs.into_iter()
                .flat_map(|j| j.join().unwrap())
                .collect::<Vec<_>>()
        });
        out.sort_unstable_by_key(|w| (w.score, w.scaffold));
        out
    }
    fn replay<F: Fn(usize, usize, usize) -> i64>(&self, w: &Witness, lookup: &F) {
        let s = &self.ss[w.scaffold];
        let width = s.active.len();
        let mut open = s.need;
        let mut at = w.cut;
        let mut claims = 0;
        let mut sum = 0i128;
        let d = w.tiles.len();
        assert!((4..=24).contains(&d));
        for (k, &id) in w.tiles.iter().enumerate() {
            let t = &self.ts[id];
            assert_eq!(t.force_x & !s.own, 0);
            for (i, &(x, y)) in t.pairs.iter().enumerate() {
                assert_eq!(x, s.active[at % width]);
                at += 1;
                let bit = 1u64 << (6 * x + y);
                assert_ne!(open & bit, 0);
                open ^= bit;
                for (j, &(u, v)) in t.pairs[..i].iter().enumerate() {
                    if x != u && y == v && s.own & base_edge(x, u) != 0 {
                        let b = base_edge(x, u);
                        assert_eq!(j + 1, i);
                        assert_eq!(claims & b, 0);
                        claims |= b;
                    }
                }
            }
            sum += lookup(w.tiles[(k + d - 1) % d], id, w.tiles[(k + 1) % d]) as i128;
        }
        assert_eq!(open, 0);
        assert_eq!(at, w.cut + width);
        assert_eq!(sum, w.score as i128);
    }
    /// The same symmetry and integer hypotheses as minima().
    pub fn price<F: Fn(usize, usize, usize) -> i64 + Sync>(
        &self,
        lookup: &F,
        threshold: i64,
    ) -> Vec<Vec<usize>> {
        self.minima(lookup, threshold, 4, 24, 4)
            .into_iter()
            .map(|w| w.tiles)
            .collect()
    }
    pub fn price_terms(&self, costs: &[i64], threshold: i64) -> Vec<Vec<usize>> {
        self.minima_terms(costs, threshold, 4, 24, 4)
            .into_iter()
            .map(|w| w.tiles)
            .collect()
    }
}
/// Reuse prepare() and Pricer::price for repeated proposals.
pub fn price<F: Fn(usize, usize, usize) -> i64 + Sync>(
    lookup: &F,
    threshold: i64,
) -> Vec<Vec<usize>> {
    prepare().price(lookup, threshold)
}

impl<'a> Search<'a> {
    fn root_witness(&self, s: &Scaffold, k: usize, score: i64) -> Witness {
        Witness {
            scaffold: self.o.scaffold,
            multiplicity: self.o.multiplicity,
            order: s.order,
            mask: s.mask,
            cut: self.o.states[self.root].start as usize,
            score,
            tiles: self.path[..k].iter().map(|&v| v as usize).collect(),
        }
    }
    // If no completion passed under this score, every later, more
    // expensive arrival can be discarded. Successful prefixes never
    // dominate other solutions when we want all near-optimal cycles.
    fn below(
        &mut self,
        v: usize,
        k: usize,
        score: i64,
        s: &Scaffold,
        cap: usize,
        out: &mut Vec<Witness>,
    ) {
        if score + self.suffix[v] >= self.best || k == 24 {
            return;
        }
        let j = k.saturating_sub(1).min(2);
        let seen = self.root as u32 + 1;
        if self.stamp[v][j] == seen && self.arrived[v][j] <= score {
            return;
        }
        let old = out.len();
        self.path[k] = self.o.states[v].tile;
        let edges = self.o.next(v);
        let first = self.best_edge[v] as usize;
        for h in 0..edges.len() {
            let e = edges[if h == 0 {
                first
            } else if h == first {
                0
            } else {
                h
            }];
            let cost = score + self.costs[e.term as usize];
            let dst = e.dst as usize;
            if dst < self.o.roots {
                if dst == self.root && k + 1 >= 4 && cost < self.best {
                    out.push(self.root_witness(s, k + 1, cost));
                }
            } else if cost + self.suffix[dst] < self.best {
                self.below(dst, k + 1, cost, s, cap, out);
            }
            if out.len() == cap {
                return;
            }
        }
        if old == out.len() {
            self.stamp[v][j] = seen;
            self.arrived[v][j] = score;
        }
    }
    fn multi(mut self, s: &Scaffold, cap: Option<usize>) -> (Vec<Witness>, bool) {
        let mut roots: Vec<_> = (0..self.o.roots)
            .filter(|&v| self.suffix[v] < self.best)
            .collect();
        roots.sort_unstable_by_key(|&v| (self.suffix[v], v));
        let mut out = vec![];
        for root in roots {
            self.root = root;
            if let Some(limit) = cap {
                self.below(root, 0, 0, s, limit, &mut out);
                if out.len() == limit {
                    return (out, false);
                }
            } else {
                let threshold = self.best;
                self.winner.clear();
                self.visit(root, 0, 0);
                if !self.winner.is_empty() {
                    out.push(Witness {
                        scaffold: self.o.scaffold,
                        multiplicity: self.o.multiplicity,
                        order: s.order,
                        mask: s.mask,
                        cut: self.o.states[root].start as usize,
                        score: self.best,
                        tiles: std::mem::take(&mut self.winner),
                    });
                }
                self.best = threshold;
            }
        }
        (out, true)
    }
}
impl Pricer {
    fn multi_terms(
        &self,
        costs: &[i64],
        threshold: i64,
        cap: Option<usize>,
        threads: usize,
    ) -> (Vec<Witness>, bool) {
        assert!((1..=16).contains(&threads));
        assert!(cap.is_none_or(|v| v > 0 && v <= 100_000));
        assert_eq!(costs.len(), self.terms.len());
        assert!(costs.iter().all(|v| v.unsigned_abs() <= 1 << 52));
        let next = AtomicUsize::new(0);
        let (mut out, complete) = thread::scope(|s| {
            let mut jobs = vec![];
            for _ in 0..threads {
                jobs.push(s.spawn(|| {
                    let mut answer = vec![];
                    let mut complete = true;
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        if i >= self.os.len() {
                            break;
                        }
                        let o = &self.os[i];
                        let sc = &self.ss[o.scaffold];
                        let (records, ok) = Search::new(o, costs, threshold, 4, 24).multi(sc, cap);
                        for w in &records {
                            self.replay(w, &|a, b, c| costs[self.term_index(a, b, c)]);
                            assert!(w.score < threshold);
                        }
                        answer.extend(records);
                        complete &= ok;
                    }
                    (answer, complete)
                }));
            }
            let mut out = vec![];
            let mut complete = true;
            for j in jobs {
                let (v, ok) = j.join().unwrap();
                out.extend(v);
                complete &= ok;
            }
            (out, complete)
        });
        out.sort_unstable_by(|a, b| {
            (a.score, a.scaffold, a.cut, &a.tiles).cmp(&(b.score, b.scaffold, b.cut, &b.tiles))
        });
        (out, complete)
    }
    /// Exact optimum below threshold per physical root state. There are
    /// 8,594 possible roots across 68 representative scaffolds. Different
    /// roots may have the same first pair and a different used slot mask.
    pub fn minima_by_root_terms(
        &self,
        costs: &[i64],
        threshold: i64,
        threads: usize,
    ) -> Vec<Witness> {
        self.multi_terms(costs, threshold, None, threads).0
    }
    /// All cycles strictly below threshold, capped per scaffold. The flag is
    /// true only when no cap was hit. With a hit the sample is deterministic,
    /// but is not necessarily the cheapest subset or a complete list.
    pub fn below_terms(
        &self,
        costs: &[i64],
        threshold: i64,
        cap_per_orbit: usize,
        threads: usize,
    ) -> (Vec<Witness>, bool) {
        self.multi_terms(costs, threshold, Some(cap_per_orbit), threads)
    }
    /// Exact global minimum and a sample within one percent (inclusive).
    /// Integer comparison means score - minimum <= floor(abs(minimum)/100).
    /// The minimum is always included. The flag is as in below_terms.
    pub fn near_terms(
        &self,
        costs: &[i64],
        cap_per_orbit: usize,
        threads: usize,
    ) -> (Vec<Witness>, bool) {
        let opt = self
            .minima_terms(costs, i64::MAX, 4, 24, threads)
            .into_iter()
            .next()
            .unwrap();
        let bound = opt.score + opt.score.abs() / 100 + 1;
        let (mut ws, ok) = self.below_terms(costs, bound, cap_per_orbit, threads);
        if ws[0].score > opt.score {
            let i = ws.iter().rposition(|w| w.scaffold == opt.scaffold).unwrap();
            ws.remove(i);
            ws.insert(0, opt);
        }
        (ws, ok)
    }
}

// Optional exact path inventory, independent of all costs, pruning,
// arrival dominance and witness selection in Search. Counts include
// all physical cycles on each representative, exactly once per cut.
// No count is divided by a stabilizer of the contact pattern.
impl Orbit {
    fn inventory(&self) -> [u128; 25] {
        let n = self.states.len() - 1;
        let mut dp = vec![[0u128; 25]; n];
        let mut lo = vec![25usize; n];
        let mut hi = vec![0usize; n];
        let mut answer = [0u128; 25];
        for r in 0..self.roots {
            for e in self.next(r) {
                let v = e.dst as usize;
                assert!(v >= self.roots);
                dp[v][1] += 1;
                lo[v] = 1;
                hi[v] = 1;
            }
            for u in self.roots..n {
                if lo[u] > hi[u] {
                    continue;
                }
                let m = lo[u];
                let h = hi[u];
                assert!(h < 24);
                let cur = dp[u];
                dp[u][m..=h].fill(0);
                lo[u] = 25;
                hi[u] = 0;
                for e in self.next(u) {
                    let v = e.dst as usize;
                    let row = if v == r {
                        &mut answer
                    } else if v < self.roots {
                        continue;
                    } else {
                        assert!(v > u);
                        lo[v] = lo[v].min(m + 1);
                        hi[v] = hi[v].max(h + 1);
                        &mut dp[v]
                    };
                    for k in m..=h {
                        row[k + 1] = row[k + 1].checked_add(cur[k]).unwrap();
                    }
                }
            }
        }
        answer
    }
}
impl Pricer {
    pub fn counts(&self, threads: usize) -> Vec<([u8; 6], u8, usize, [u128; 25])> {
        assert!((1..=16).contains(&threads));
        let index = AtomicUsize::new(0);
        let mut rows = thread::scope(|s| {
            let mut jobs = vec![];
            for _ in 0..threads {
                jobs.push(s.spawn(|| {
                    let mut v = vec![];
                    loop {
                        let i = index.fetch_add(1, Ordering::Relaxed);
                        if i >= self.os.len() {
                            break;
                        }
                        let o = &self.os[i];
                        let sc = &self.ss[o.scaffold];
                        v.push((sc.order, sc.mask, o.multiplicity, o.inventory()));
                    }
                    v
                }));
            }
            jobs.into_iter()
                .flat_map(|h| h.join().unwrap())
                .collect::<Vec<_>>()
        });
        rows.sort_unstable_by_key(|x| (x.0, x.1));
        rows
    }
}
