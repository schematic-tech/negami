// Transpose the lifted graph, compute suffix bounds, and enumerate through the weighted cutoff inclusively.
#[derive(Copy, Clone)]
struct Arc {
    from: u32,
    tag: u32,
    low: i64,
}
struct Back<'a> {
    tasks: &'a Distinguished,
    z: &'a System,
    m: &'a Map,
    q: &'a Terms,
    n: usize,
    roots: usize,
    start: Vec<usize>,
    arcs: Vec<Arc>,
    verts: Vec<[W; 2]>,
    offsets: Vec<(usize, usize)>,
    next: Vec<(i64, usize)>,
    trace: [[W; 2]; 24],
    rows: Vec<(i64, Vec<W>)>,
    count: [u64; 5],
    memo: Vec<(usize, i64)>,
}
impl<'a> Back<'a> {
    fn new(g: Graph, z: &'a System, m: &'a Map, q: &'a Terms, tasks: &'a Distinguished) -> Self {
        let n = g.labels.len();
        let roots = g.roots;
        let mut start = vec![0usize; n + 1];
        for e in &g.edges {
            start[e.v as usize + 1] += 1;
        }
        for i in 0..n {
            start[i + 1] += start[i];
        }
        let mut pointer = start.clone();
        let mut arcs = vec![
            Arc {
                from: u32::MAX,
                tag: u32::MAX,
                low: INF
            };
            g.edges.len()
        ];
        for v in 0..n {
            for e in &g.edges[g.start[v]..g.start[v + 1]] {
                let t = e.v as usize;
                assert!(t < roots || t > v);
                arcs[pointer[t]] = Arc {
                    from: v as u32,
                    tag: e.id,
                    low: INF,
                };
                pointer[t] += 1;
            }
        }
        assert_eq!(&pointer[..n], &start[1..]);
        drop(g.edges);
        // 'from' is the original source and the new destination.
        let mut w = Self {
            tasks,
            z,
            m,
            q,
            n,
            roots,
            start,
            arcs,
            verts: g.labels,
            offsets: vec![],
            next: vec![],
            trace: [[0; 2]; 24],
            rows: vec![],
            count: [0; 5],
            memo: vec![],
        };
        w.bound();
        w
    }
    fn rng(&self, j: usize) -> std::ops::Range<usize> {
        self.start[j]..self.start[j + 1]
    }
    fn bound(&mut self) {
        // The transposed graph is traversed without a reachability mask.
        let z = self.z;
        let order = (self.roots..self.n).chain(0..self.roots);
        for v in order.clone() {
            for j in self.rng(v) {
                let a = self.arcs[j];
                let t = a.from as usize;
                let mut best = INF;
                if t < self.roots {
                    for k in self.rng(t) {
                        best = best.min(z.gain(self.arcs[k].tag, a.tag));
                    }
                } else {
                    for k in self.rng(t) {
                        let f = self.arcs[k];
                        if f.low >= best {
                            break;
                        }
                        best = best.min(f.low + z.gain(f.tag, a.tag));
                    }
                }
                if best < INF {
                    self.arcs[j].low = best + z.tags[a.tag as usize].cost;
                }
            }
            let rng = self.rng(v);
            self.arcs[rng].sort_unstable_by_key(|x| (x.low, x.from, x.tag));
        }
        // Prefixes exclude the current edge. A join in reversed order has the original later edge first in the trace.
        let mut prefixes = vec![INF; self.arcs.len()];
        self.offsets = vec![(0, 0); self.arcs.len()];
        for v in order.rev() {
            for j in self.rng(v) {
                let a = self.arcs[j];
                let t = a.from as usize;
                let prefix = if v < self.roots { 0 } else { prefixes[j] };
                if t < self.roots || prefix + a.low > 12 * D {
                    continue;
                }
                let u = prefix + z.tags[a.tag as usize].cost;
                let i = self.next.len();
                for k in self.rng(t) {
                    let f = self.arcs[k];
                    if u + f.low > 12 * D {
                        break;
                    }
                    let p = u + z.gain(f.tag, a.tag);
                    if p + f.low > 12 * D {
                        continue;
                    }
                    let gap = p + f.low - prefix - a.low;
                    assert!(gap >= 0);
                    prefixes[k] = prefixes[k].min(p);
                    self.next.push((gap, k));
                }
                self.next[i..].sort_unstable();
                self.offsets[j] = (i, self.next.len());
            }
        }
        self.memo = vec![(usize::MAX, 0); self.arcs.len()];
    }
    fn finish(&mut self, d: usize, left: i64) {
        // Trace contains all source labels in reverse order. Read the direct cyclic order.
        let m = self.m;
        let q = self.q;
        let mut t = [BL; 24];
        let mut y = [BL; 24];
        let mut e = [VOID; 24];
        for i in 0..d {
            [t[i], y[i]] = self.trace[d - i - 1];
        }
        for i in 0..d {
            let l = (i + d - 1) % d;
            e[i] = [
                if y[l] == BL { BL } else { t[l] },
                t[i],
                if y[i] == BL { BL } else { t[(i + 1) % d] },
                y[i],
                m.d.inv[t[i] as usize],
                if y[l] == BL {
                    BL
                } else {
                    m.d.inv[y[l] as usize]
                },
            ];
        }
        let mut exact = -12 * D;
        let mut restored = 0;
        for i in 0..d {
            let a = e[i];
            let [l, b, r] = [(i + d - 1) % d, (i + 1) % d, (i + 2) % d].map(|j| e[j]);
            let k = nx(m, a);
            let u = ex(a);
            let h = angle(m, [u, b]);
            let p = *q.p.get(&name(m, [a, l, b])).unwrap_or(&-get(&q.limit, k));
            let step = q
                .amount
                .get(&h)
                .map(|x| *x + get(&q.ded, h))
                .or_else(|| q.extra.get(&h).copied())
                .unwrap_or_else(|| {
                    self.z.path.omitted(
                        self.z.path.locate(m, u),
                        self.z.path.locate(m, b),
                        u[0] != BL,
                    )
                });
            let delta = if u[0] == BL {
                0
            } else {
                get(&q.owe, rbill(m, [l, u, b, r]))
            };
            exact += 2 * D + if u[0] == BL { D } else { 0 } + get(&q.price, k) + p + step - delta;
            restored += p + get(&q.limit, k) + get(&q.ded, h) - delta;
        }
        assert!(restored >= 0);
        // Recount the distinguished records in the literal trace before canonicalization.
        let n = e[..d]
            .iter()
            .filter(|k| self.tasks.targets.contains(*k))
            .count() as i64;
        let bound = TAU * d as i64 + EXTRA * n;
        assert_eq!(exact, bound + restored - left);
        if exact == bound {
            self.count[4] += 1;
        }
        if exact < bound {
            self.count[3] += 1;
            self.rows.push((exact, canon(m, &t[..d], &y[..d])));
        }
    }
    fn dfs(&mut self, edge: usize, k: usize, first: u32, root: usize, left: i64) -> i64 {
        // Return a lower bound for additional cost to this root. It excludes the final correction to the actual first edge.
        self.count[0] += 1;
        let e = self.arcs[edge];
        let v = e.from as usize;
        if v < self.roots {
            if v != root {
                return INF;
            }
            assert!((4..=24).contains(&k));
            self.count[1] += 1;
            let extra = self.z.gain(first, e.tag) + self.z.tags[e.tag as usize].cost - e.low;
            assert!(extra >= 0);
            if extra <= left {
                self.count[2] += 1;
                self.finish(k, left - extra);
            }
            return 0;
        }
        assert!(k < 24);
        let (last, lb) = self.memo[edge];
        if last == root && lb > left {
            return lb;
        }
        self.trace[k] = self.verts[v];
        let (a, b) = self.offsets[edge];
        let mut lo = INF;
        for i in a..b {
            let (dx, t) = self.next[i];
            if dx > left {
                lo = lo.min(dx);
                break;
            }
            let min = self.dfs(t, k + 1, first, root, left - dx);
            lo = lo.min(dx + min);
        }
        // Return zero at a feasible root before any closing tests. The stored bound is therefore independent of the first edge.
        self.memo[edge] = (root, lo);
        lo
    }
    fn collect(mut self) -> (Vec<(i64, Vec<W>)>, [u64; 5]) {
        for v in 0..self.roots {
            self.trace[0] = self.verts[v];
            for j in self.rng(v) {
                let e = self.arcs[j];
                if e.low > 12 * D {
                    break;
                }
                self.dfs(j, 1, e.tag, v, 12 * D - e.low);
            }
        }

        (self.rows, self.count)
    }
}
fn reverse_search(graphs: Vec<Graph>, m: &Map, q: &Terms, z: &System, tasks: &Distinguished) {
    let queue = std::sync::Mutex::new(std::collections::VecDeque::from(graphs));
    let out = std::sync::Mutex::new(vec![]);
    std::thread::scope(|s| {
        for _ in 0..16 {
            s.spawn(|| loop {
                let g = queue.lock().unwrap().pop_front();
                let Some(g) = g else {
                    return;
                };
                let v = Back::new(g, z, m, q, tasks).collect();
                out.lock().unwrap().push(v);
            });
        }
    });
    let out = out.into_inner().unwrap();
    assert_eq!(out.len(), 68);
    let mut raw = vec![];
    let mut totals = [0u64; 5];
    for (a, j) in out {
        raw.extend(a);
        for (x, v) in totals.iter_mut().zip(j) {
            *x += v;
        }
    }
    println!("Reverse visits/returns/restorations/strict/at cutoff {totals:?}");
    raw.sort_unstable();
    raw.dedup();
    println!("Distinct weighted declarations {}", raw.len());
    use std::io::Write;
    let mut dst = std::io::BufWriter::new(File::create("strict").unwrap());
    let mut small = std::io::BufWriter::new(File::create("strict85").unwrap());
    let mut wider = std::io::BufWriter::new(File::create("register").unwrap());
    for (s, w) in raw {
        let d = (w.len() / 2) as i64;
        let print = |f: &mut std::io::BufWriter<File>| {
            write!(f, "{s}").unwrap();
            for &k in &w {
                write!(f, " {k}").unwrap();
            }
            writeln!(f).unwrap();
        };
        print(&mut wider);
        if s < 140 * (D / 1000) * d {
            print(&mut dst);
        }
        if s < 85 * (D / 1000) * d {
            print(&mut small);
        }
    }
    wider.flush().unwrap();
    dst.flush().unwrap();
    small.flush().unwrap();
}
