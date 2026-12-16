// The ring computation is adapted from owner-strict-negative-perimeter.
const Z: u16 = N as u16;
type Tile = [u16; 2];
type Port = [u16; 6];
type Word = Vec<Tile>;
fn exch([a, b, c, d, e, f]: Port) -> Port {
    [d, e, f, a, b, c]
}
struct Sym {
    d: Dict,
    p: Vec<Vec<u16>>,
    mul: Vec<Vec<usize>>,
    inv: Vec<usize>,
    min: Vec<Vec<usize>>,
}
impl Sym {
    fn new() -> Self {
        let d = Dict::new();
        let mut p = vec![];
        for rev in [false, true] {
            for row in &d.maps {
                let mut a = row.clone();
                if rev {
                    for v in &mut a {
                        *v = d.rev[*v as usize]
                    }
                }
                a.push(Z);
                p.push(a)
            }
        }
        let mut mul = vec![vec![0; p.len()]; p.len()];
        let mut inv = vec![0; p.len()];
        for (i, x) in p.iter().enumerate() {
            for (j, y) in p.iter().enumerate() {
                let z = (0..96)
                    .find(|&k| (0..N).all(|t| x[y[t] as usize] == p[k][t]))
                    .unwrap();
                mul[i][j] = z;
                if z == 0 {
                    inv[i] = j
                }
            }
        }
        let mut min = vec![];
        for t in 0..N {
            let z = p.iter().map(|x| x[t]).min().unwrap();
            min.push((0..96).filter(|&g| p[g][t] == z).collect())
        }
        Self {
            d,
            p,
            mul,
            inv,
            min,
        }
    }
    fn port(&self, e: Port, g: usize) -> Port {
        let [a, b, c, x, y, z] = e.map(|i| self.p[g][i as usize]);
        if g >= 48 {
            [c, b, a, z, y, x]
        } else {
            [a, b, c, x, y, z]
        }
    }
    fn word(&self, w: &Word, g: usize, k: usize) -> Word {
        let n = w.len();
        (0..n)
            .map(|j| {
                let i = if g >= 48 {
                    (k + n - j) % n
                } else {
                    (k + j) % n
                };
                let y = if g >= 48 {
                    let y = w[(i + n - 1) % n][1];
                    if y == Z { Z } else { self.d.inv[y as usize] }
                } else {
                    w[i][1]
                };
                [self.p[g][w[i][0] as usize], self.p[g][y as usize]]
            })
            .collect()
    }
    fn edge(&self, w: &Word, k: usize) -> Port {
        let n = w.len();
        let [a, x] = w[(k + n - 1) % n];
        let [t, y] = w[k];
        let b = w[(k + 1) % n][0];
        [
            if x == Z { Z } else { a },
            t,
            if y == Z { Z } else { b },
            y,
            self.d.inv[t as usize],
            if x == Z { Z } else { self.d.inv[x as usize] },
        ]
    }
    fn canon(&self, w: &Word) -> Word {
        let mut out: Word = vec![];
        for (k, &[t, _]) in w.iter().enumerate() {
            for &g in &self.min[t as usize] {
                if !out.is_empty() && self.p[g][t as usize] > out[0][0] {
                    continue;
                }
                let q = self.word(w, g, k);
                if out.is_empty() || q < out {
                    out = q
                }
            }
        }
        out
    }
}
struct Data {
    words: Vec<Word>,
    lo: Vec<usize>,
    p: Vec<Port>,
    nx: Vec<[usize; 2]>,
}
impl Data {
    fn read(s: &Sym, rows: &[String]) -> Self {
        let mut out = Self {
            words: vec![],
            lo: vec![],
            p: vec![],
            nx: vec![],
        };
        let mut seen = std::collections::HashSet::new();
        for l in rows {
            let a = l
                .split_whitespace()
                .skip(1)
                .map(|v| v.parse::<u16>().unwrap())
                .collect::<Vec<_>>();
            assert_eq!(a.len() % 2, 0);
            let w = a.chunks_exact(2).map(|x| [x[0], x[1]]).collect::<Word>();
            assert!(w.len() >= 4 && w.iter().all(|t| t[0] < Z && t[1] <= Z));
            assert!(seen.insert(s.canon(&w)));
            let b = out.p.len();
            let n = w.len();
            out.lo.push(b);
            for j in 0..n {
                out.p.push(s.edge(&w, j));
                out.nx.push([b + (j + n - 1) % n, b + (j + 1) % n]);
            }
            out.words.push(w);
        }
        out.lo.push(out.p.len());
        out
    }
}
type U = usize;
type Id = u32;
fn toid(x: usize) -> Id {
    x.try_into().unwrap()
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Step {
    next: Id,
    with: Id,
}
struct Network {
    slots: Vec<U>,
    choices: Vec<Id>,
    mirror: Vec<Id>,
    low: Vec<U>,
    hops: Vec<Step>,
    live: Vec<bool>,
    on: Vec<bool>,
}
impl Network {
    fn new(s: &Sym, d: &Data) -> Self {
        let mut index: HashMap<Port, Vec<Id>> = HashMap::new();
        for (i, &e) in d.p.iter().enumerate() {
            for &g in &s.min[e[1] as usize] {
                index
                    .entry(s.port(e, g))
                    .or_default()
                    .push(toid(96 * i + g));
            }
        }
        let mut slots = vec![];
        let mut choices = vec![];
        for &p in &d.p {
            let q = exch(p);
            let g = s.min[q[1] as usize][0];
            let key = s.port(q, g);
            slots.push(choices.len());
            if let Some(menu) = index.get(&key) {
                for &k in menu {
                    let k = k as usize;
                    let j = k / 96;
                    let h = s.mul[s.inv[g]][k % 96];
                    choices.push(toid(j * 96 + h));
                }
                choices[*slots.last().unwrap()..].sort_unstable();
            }
        }
        slots.push(choices.len());
        let mut mirror = vec![];
        let mut low = vec![];
        let mut hops = vec![];
        let mut block = vec![u32::MAX; 96 * d.p.len()];
        for (i, &p) in d.p.iter().enumerate() {
            let t = d.nx[i][1];
            for &encoded in &choices[slots[i]..slots[i + 1]] {
                let jj = encoded as usize / 96;
                let g = encoded as usize % 96;
                let other = choices[slots[jj]..slots[jj + 1]]
                    .binary_search(&toid(96 * i + s.inv[g]))
                    .unwrap()
                    + slots[jj];
                mirror.push(toid(other));
                low.push(hops.len());
                if p[2] == Z {
                    continue;
                }
                let j = d.nx[jj][usize::from(g >= 48)];
                for r in slots[j]..slots[j + 1] {
                    let q = choices[r] as usize;
                    let k = d.nx[q / 96][usize::from(s.mul[g][q % 96] >= 48)];
                    let idx = k * 96 + s.mul[g][q % 96];
                    block[idx] = toid(r);
                }
                for a in slots[t]..slots[t + 1] {
                    let with = block[choices[a] as usize];
                    if with == u32::MAX {
                        continue;
                    }
                    hops.push(Step {
                        next: toid(a),
                        with,
                    });
                }
                for r in slots[j]..slots[j + 1] {
                    let q = choices[r] as usize;
                    let k = d.nx[q / 96][usize::from(s.mul[g][q % 96] >= 48)];
                    let idx = k * 96 + s.mul[g][q % 96];
                    block[idx] = u32::MAX;
                }
            }
        }
        low.push(hops.len());
        for (i, &x) in mirror.iter().enumerate() {
            assert_eq!(toid(i), mirror[x as usize]);
        }
        println!("{} links {} transitions", choices.len(), hops.len());
        let live = vec![true; choices.len()];
        let on = vec![true; d.words.len()];
        Self {
            slots,
            choices,
            mirror,
            low,
            hops,
            live,
            on,
        }
    }
    fn range(&self, i: U) -> std::ops::Range<U> {
        self.slots[i]..self.slots[i + 1]
    }
    fn links(&self, p: U) -> &[Step] {
        &self.hops[self.low[p]..self.low[p + 1]]
    }
    fn cycle(
        &self,
        steps: &[U],
        closed: bool,
        f: &mut [u64],
        b: &mut [u64],
        keep: &mut [bool],
    ) -> bool {
        let mut ok = false;
        let p = steps[0];
        let mut a = self.range(p).filter(|&i| self.live[i]);
        loop {
            let mut count = 0;
            for i in self.range(p) {
                f[i] = 0;
            }
            if closed {
                for k in 0..64 {
                    let Some(i) = a.next() else { break };
                    f[i] = 1 << k;
                    count += 1;
                }
                if count == 0 {
                    break;
                }
            } else {
                for i in self.range(p) {
                    f[i] = self.live[i] as u64;
                }
            }
            for t in steps.windows(2) {
                for i in self.range(t[1]) {
                    f[i] = 0
                }
                for i in self.range(t[0]) {
                    let c = f[i];
                    if c == 0 {
                        continue;
                    }
                    for &Step { next: r, with: w } in self.links(i) {
                        if self.live[r as U] && self.live[w as U] {
                            f[r as U] |= c;
                        }
                    }
                }
            }
            let mut good = false;
            for t in steps.iter().rev().copied() {
                for i in self.range(t) {
                    if f[i] == 0 {
                        b[i] = 0;
                        continue;
                    }
                    let mut c = 0;
                    if t == *steps.last().unwrap() {
                        if !closed {
                            c = 1
                        } else {
                            for &Step { next: r, with: w } in self.links(i) {
                                if self.live[w as U] {
                                    c |= f[r as U]
                                }
                            }
                        }
                    } else {
                        for &Step { next: r, with: w } in self.links(i) {
                            if self.live[w as U] {
                                c |= b[r as U]
                            }
                        }
                    }
                    b[i] = c & f[i];
                    if b[i] != 0 {
                        keep[i] = true;
                        good = true;
                    }
                }
            }
            ok |= good;
            if !closed || count < 64 {
                break;
            }
        }
        ok
    }
    fn row(&self, d: &Data, k: U, f: &mut [u64], b: &mut [u64], keep: &mut [bool]) -> bool {
        let span = d.lo[k]..d.lo[k + 1];
        let mut steps = vec![];
        if let Some(p) = span.clone().find(|&i| d.p[i][2] == Z) {
            for i in (p + 1..span.end).chain(span.start..p + 1) {
                steps.push(i);
                if d.p[i][2] == Z {
                    if !self.cycle(&steps, false, f, b, keep) {
                        return false;
                    }
                    steps.clear()
                }
            }
            true
        } else {
            let p = span
                .clone()
                .min_by_key(|&v| self.range(v).filter(|&i| self.live[i]).count())
                .unwrap();
            steps.extend((p..span.end).chain(span.start..p));
            self.cycle(&steps, true, f, b, keep)
        }
    }
    fn stabilize(&mut self, d: &Data) -> usize {
        let mut f = vec![0; self.live.len()];
        let mut b = f.clone();
        let mut keep = vec![false; f.len()];
        for pass in 0.. {
            keep.fill(false);
            let mut dead = 0;
            let mut angles = 0;
            let mut marks = 0;
            let mut nt = 0;
            let mut live = 0;
            for k in 0..d.words.len() {
                if !self.on[k] {
                    continue;
                }
                if !self.row(d, k, &mut f, &mut b, &mut keep) {
                    self.on[k] = false;
                    dead += 1;
                    keep[self.slots[d.lo[k]]..self.slots[d.lo[k + 1]]].fill(false);
                } else {
                    live += 1;
                    let m = d.words[k].iter().filter(|p| p[1] == Z).count();
                    marks += m;
                    nt += usize::from(m != 0);
                    angles += d.words[k].len();
                }
            }
            let mut edges = 0;
            let mut died = 0;
            for i in 0..keep.len() {
                if !self.live[i] {
                    continue;
                }
                if keep[i] && keep[self.mirror[i] as U] {
                    edges += 1;
                } else {
                    died += 1;
                    self.live[i] = false;
                }
            }
            println!(
                "pass {pass} owners {live} ntowners {nt} marks {marks} angles {angles} edges {edges} lost {dead} {died}"
            );
            if dead + died == 0 {
                return pass + 1;
            }
        }
        unreachable!()
    }
}
fn classify(d: &Data, _g: &Network, i: usize) -> usize {
    d.lo.partition_point(|&x| x <= i).checked_sub(1).unwrap()
}
