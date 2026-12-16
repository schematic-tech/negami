#[path = "../../lib/ledger/ledger.rs"]
mod ledger;
#[path = "../../lib/turns/support.rs"]
mod support;
use std::collections::HashMap;
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::sync::atomic::{AtomicUsize, Ordering};
use support::{Dict, N};
type Port = [u16; 6];
const NS: usize = 654907;
const NE: usize = 28997078;
const M: i128 = 179625600000;
const D: i128 = 2395008;
const BL: u16 = N as u16;
const CONV: i128 = M / D;
const THREADS: usize = 8;
struct Owner {
    shift: i64,
    tag: i32,
    data: Vec<u16>,
}
fn lines(p: &str) -> impl Iterator<Item = String> {
    BufReader::new(File::open(p).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn sparse(path: &str) -> (Vec<i128>, Vec<i128>) {
    let mut source = lines(path);
    assert_eq!(source.next().unwrap().parse::<i128>().unwrap(), M);
    let mut y = vec![0i128; NS];
    let mut p = vec![0i128; NE + 1];
    for line in source {
        let mut fields = line.split_ascii_whitespace();
        let label = fields.next().unwrap();
        let id = fields.next().unwrap().parse::<usize>().unwrap();
        let amount = fields.next().unwrap().parse::<i128>().unwrap();
        assert!(amount != 0 && fields.next().is_none());
        let value = match label {
            "y" => &mut y[id],
            "p" if id > 0 => &mut p[id],
            _ => panic!("invalid label or index"),
        };
        assert_eq!(*value, 0);
        *value = amount;
    }
    (y, p)
}

struct Star {
    rows: Vec<Owner>,
    prev: Vec<usize>,
    next: Vec<usize>,
    e: Vec<Port>,
    map: Vec<Vec<u16>>,
    comp: [[u8; 96]; 96],
    inv: [u8; 96],
    marked: Vec<bool>,
}
impl Star {
    fn read(dir: &str) -> Self {
        let mut dict = Dict::new();
        assert_eq!(dict.maps.len(), 48);
        dict.inv.push(BL);
        dict.rev.push(BL);
        let map = (0..96)
            .map(|i| {
                let mut a = dict.maps[i % 48].clone();
                if i >= 48 {
                    for x in &mut a {
                        *x = dict.rev[*x as usize];
                    }
                }
                a.push(BL);
                a
            })
            .collect::<Vec<_>>();
        assert!((0..=N).all(|x| map[0][x] == x as u16));
        let mut inv = [0; 96];
        let mut comp = [[0u8; 96]; 96];
        for (i, a) in map.iter().enumerate() {
            for (j, b) in map.iter().enumerate() {
                let mut it = map
                    .iter()
                    .enumerate()
                    .filter(|(_, c)| (0..=N).all(|x| a[b[x] as usize] == c[x]));
                let k = it.next().unwrap().0;
                assert!(it.next().is_none());
                assert_eq!(k >= 48, (i >= 48) ^ (j >= 48));
                comp[i][j] = k as u8;
                if k == 0 {
                    inv[i] = j as u8;
                }
            }
        }
        for i in 0..96 {
            assert_eq!(comp[i][inv[i] as usize], 0);
            assert_eq!(comp[inv[i] as usize][i], 0);
        }
        let mut rows = Vec::new();
        let mut prev = vec![];
        let mut next = vec![];
        let mut e = vec![];
        let mut marked = vec![];
        for line in lines(&format!("{dir}/below")) {
            let a = line
                .split_ascii_whitespace()
                .map(|v| v.parse::<i64>().unwrap())
                .collect::<Vec<_>>();
            let data = a[5..]
                .iter()
                .map(|&x| u16::try_from(x).unwrap())
                .collect::<Vec<_>>();
            let n = data.len() / 2;
            assert!((4..=24).contains(&n) && data.len() == 2 * n);
            let l = e.len();
            let w = |j: usize| data[2 * (j % n)];
            let t = |j: usize| data[2 * (j % n) + 1];
            for j in 0..n {
                let left = j + n - 1;
                assert!(w(j) < BL && t(j) <= BL);
                e.push([
                    if t(left) < BL { w(left) } else { BL },
                    w(j),
                    if t(j) < BL { w(j + 1) } else { BL },
                    t(j),
                    dict.inv[w(j) as usize],
                    dict.inv[t(left) as usize],
                ]);
                prev.push(l + left % n);
                next.push(l + (j + 1) % n);
                marked.push(t(j) == BL);
            }
            rows.push(Owner {
                shift: a[0],
                tag: i32::try_from(a[1]).unwrap(),
                data,
            });
        }
        assert_eq!((rows.len(), e.len()), (104290, NS));
        Self {
            rows,
            prev,
            next,
            e,
            map,
            comp,
            inv,
            marked,
        }
    }
    fn contacts(&self) -> Vec<[u32; 3]> {
        let idx = |e: Port| {
            let [a, b, c, d, e, f] = e;
            [d, e, f, a, b, c]
        };
        let mut book = HashMap::<Port, Vec<u32>>::new();
        for (i, &a) in self.e.iter().enumerate() {
            book.entry(idx(a)).or_default().push(i as u32);
        }
        let mut result = Vec::with_capacity(NE + 1);
        result.push([0; 3]);
        for (j, &e) in self.e.iter().enumerate() {
            let j = j as u32;
            for (g, m) in self.map.iter().enumerate() {
                let [a, b, c, d, e, f] = e.map(|k| m[k as usize]);
                let source = if g < 48 {
                    [a, b, c, d, e, f]
                } else {
                    [c, b, a, f, e, d]
                };
                let Some(matches) = book.get(&source) else {
                    continue;
                };
                let h = self.inv[g] as usize;
                for &i in matches {
                    if (i, g) > (j, h) {
                        break;
                    }
                    let p = i as usize;
                    let fold = i == j && g == h && g < 48;
                    let f = u32::from(self.marked[self.prev[p]])
                        + u32::from(self.marked[p]) * 2
                        + 4 * u32::from(fold);
                    result.push([i, j, 8 * g as u32 + f]);
                }
            }
        }
        result[1..].sort_unstable();
        assert_eq!(result.len(), NE + 1);
        assert!(result[1..].windows(2).all(|x| x[0] < x[1]));
        result
    }
}
fn rows(a: &Star, dir: &str, mut y: Vec<i128>) -> Vec<i128> {
    let x = lines(&format!("{dir}/slots.txt"))
        .map(|v| {
            v.split_whitespace()
                .next()
                .unwrap()
                .parse::<i128>()
                .unwrap()
                * M
        })
        .collect::<Vec<_>>();
    assert_eq!(x.len(), NS);
    println!("Y values {}", y.iter().filter(|&&v| v != 0).count());
    for (v, z) in y.iter_mut().zip(x) {
        *v += z;
    }
    let mut low = i128::MAX;
    let mut high = i128::MIN;
    let mut n = 0usize;
    let mut pos = 0usize;
    for r in &a.rows {
        let d = r.data.len() / 2;
        let m = a.marked[pos..pos + d].iter().filter(|&&x| x).count();
        let c = 12 - (2 * d + m) as i128;
        let h = i128::from(r.shift) * CONV + c * 209000 * M + y[pos..pos + d].iter().sum::<i128>();
        low = low.min(h);
        high = high.max(h);
        n += usize::from(h == 0);
        pos += d;
    }
    assert_eq!(pos, NS);
    assert!(low >= 0);
    println!(
        "owners {} zero {n} least {low} greatest {high}",
        a.rows.len()
    );
    y
}
#[derive(Clone, Copy, Default)]
struct Step {
    at: u32,
    score: i32,
}
struct Model {
    adj: Vec<Vec<Step>>,
    sides: Vec<[i128; 2]>,
}
fn directed(
    a: &Star,
    dir: &str,
    mut price: Vec<i128>,
    adjust: &[i128],
    edges: &[[u32; 3]],
    raw: &[[i64; 3]],
) -> Model {
    assert_eq!(price[0], 0);
    println!("P values {}", price.iter().filter(|&&v| v != 0).count());
    let mut used = vec![false; NE + 1];
    for l in lines(&format!("{dir}/pairs.txt")) {
        let t = l
            .split_ascii_whitespace()
            .map(|v| v.parse::<i128>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(t.len(), 5);
        let [p, q, g] = [t[0], t[1], t[2]].map(|v| u32::try_from(v).unwrap());
        let k = 1 + edges[1..]
            .binary_search_by_key(&[p, q, g], |&[x, y, s]| [x, y, s / 8])
            .unwrap();
        assert!(!used[k] && raw[k][0] != i64::MAX);
        if edges[k][2] & 4 != 0 {
            assert_eq!(t[3], 0);
        }
        used[k] = true;
        price[k] += t[3] * M;
    }
    let mut sides = vec![[0i128; 2]];
    let mut adj = vec![vec![]; 2 * NS];
    let mut fixed = 0;
    let mut arcs = 0;
    let mut counts = vec![0usize; NS];
    for &[i, j, b] in &edges[1..] {
        counts[i as usize] += 1;
        if i != j || b / 8 != u32::from(a.inv[b as usize / 8]) {
            counts[j as usize] += 1;
        }
    }
    for (i, n) in counts.into_iter().enumerate() {
        adj[2 * i].reserve_exact(n);
        adj[2 * a.prev[i] + 1].reserve_exact(n);
    }
    for (k, &[i, j, f]) in edges.iter().enumerate().skip(1) {
        if raw[k][0] == i64::MAX {
            assert_eq!(price[k], 0);
            continue;
        }
        let (i, j, g) = (i as usize, j as usize, (f / 8) as usize);
        let h = a.inv[g] as usize;
        let same = i == j && g == h;
        if same && g < 48 {
            assert_eq!(price[k], 0);
            fixed += 1;
        }
        let id = sides.len() as i32;
        let mut vals = [0; 2];
        let mut add = |l: usize, r: usize, u: usize, sign: i32| {
            for rev in [false, true] {
                let near = if rev { a.prev[l] } else { l };
                let far = if rev ^ (u >= 48) { r } else { a.prev[r] };
                assert_eq!(a.marked[near], a.marked[far]);
                if raw[k][2] != 0 {
                    assert!(a.marked[near]);
                }
                let tag = if rev { -sign } else { sign };
                let side = usize::from(tag < 0);
                let amount = CONV * (2 * i128::from(raw[k][side]) - i128::from(raw[k][2]))
                    + adjust[near]
                    + adjust[far]
                    + 2 * price[k] * i128::from(tag);
                if l == i && r == j && u == g {
                    vals[side] = amount;
                } else {
                    assert_eq!(vals[side], amount);
                }
                adj[2 * near + usize::from(rev)].push(Step {
                    at: (far * 96 + u) as u32,
                    score: tag * id,
                });
            }
            arcs += 1;
        };
        add(i, j, g, 1);
        if !same {
            add(j, i, h, if g >= 48 { 1 } else { -1 });
        }
        if same && g < 48 {
            assert_eq!(vals[0], vals[1]);
        }
        sides.push(vals);
    }
    println!("physical {} directed {arcs} fixed {fixed}", sides.len() - 1);
    assert_eq!((sides.len() - 1, arcs, fixed), (19354374, 38694120, 13076));
    Model { adj, sides }
}
#[derive(Clone, Copy)]
struct Totals {
    roots: [usize; 2],
    two: [u64; 2],
    visits: u64,
    unique: u64,
    pairs: u64,
    joins: u64,
    high: [i128; 2],
    witness: [(usize, usize); 2],
}
impl Totals {
    fn new() -> Self {
        Self {
            roots: [0; 2],
            two: [0; 2],
            visits: 0,
            unique: 0,
            pairs: 0,
            joins: 0,
            high: [i128::MIN; 2],
            witness: [(0, 0); 2],
        }
    }
    fn offer(&mut self, which: usize, value: i128, i: usize, j: usize) {
        if value > self.high[which] || value == self.high[which] && (i, j) < self.witness[which] {
            self.high[which] = value;
            self.witness[which] = (i, j);
        }
    }
}
fn walk(a: &Star, m: &Model) -> Totals {
    // Each cache belongs to one worker. Its key pairs a native turn
    // with the chart carrying that turn to the current root.
    let ticket = AtomicUsize::new(0);
    let sums = std::thread::scope(|scope| {
        let mut all = vec![];
        let count = &ticket;
        for _ in 0..THREADS {
            all.push(scope.spawn(move || {
                let mut result = Totals::new();
                let mut cache = vec![0u32; NS * 96];
                let mut best = vec![(i128::MIN, 0u32)];
                let mut wipe = Vec::new();
                let mut triple = Vec::<[i32; 3]>::new();
                let val = |z: i32| m.sides[z.unsigned_abs() as usize][usize::from(z < 0)];
                loop {
                    let first = count.fetch_add(128, Ordering::Relaxed);
                    if first >= NS {
                        break;
                    }
                    for i in first..NS.min(first + 128) {
                        let square = a.marked[i];
                        result.roots[square as usize] += 1;
                        if m.adj[2 * i].is_empty() || m.adj[2 * i + 1].is_empty() {
                            continue;
                        }
                        if !square {
                            for edge in &m.adj[2 * i + 1] {
                                let ix = edge.at as usize;
                                assert_eq!(cache[ix], 0);
                                cache[ix] = edge.score as u32;
                            }
                            triple.clear();
                            for x in &m.adj[2 * i] {
                                let j = (x.at / 96) as usize;
                                let g = (x.at % 96) as usize;
                                if j < i {
                                    continue;
                                }
                                let after = &m.adj[2 * j + usize::from(g >= 48)];
                                result.two[0] += after.len() as u64;
                                let f = &a.comp[g];
                                for y in after {
                                    let target = (y.at / 96) as usize;
                                    if target < i {
                                        continue;
                                    }
                                    let h = f[y.at as usize % 96] as usize;
                                    let pair = target * 96 + h;
                                    let z = cache[pair] as i32;
                                    if z == 0 {
                                        continue;
                                    }
                                    let mut ids = [x.score, y.score, z];
                                    ids.sort_unstable();
                                    triple.push(ids);
                                    result.offer(
                                        0,
                                        val(ids[0]) + val(ids[1]) + val(ids[2]),
                                        i,
                                        pair,
                                    );
                                }
                            }
                            result.visits += triple.len() as u64;
                            triple.sort_unstable();
                            triple.dedup();
                            result.unique += triple.len() as u64;
                            for edge in &m.adj[2 * i + 1] {
                                cache[edge.at as usize] = 0;
                            }
                        } else {
                            best.truncate(1);
                            wipe.clear();
                            for direction in [0, 1] {
                                for x in &m.adj[2 * i + direction] {
                                    let start = val(x.score);
                                    let j = (x.at / 96) as usize;
                                    let g = (x.at % 96) as usize;
                                    let after = &m.adj[2 * j + (direction ^ usize::from(g >= 48))];
                                    let f = &a.comp[g];
                                    result.two[1] += after.len() as u64;
                                    for y in after {
                                        let target = (y.at / 96) as usize;
                                        let h = f[y.at as usize % 96] as usize;
                                        let pair = target * 96 + h;
                                        let b = cache[pair] as usize;
                                        if direction == 0 {
                                            let amount = start + val(y.score);
                                            if b == 0 {
                                                cache[pair] = u32::try_from(best.len()).unwrap();
                                                wipe.push(pair);
                                                best.push((amount, 1));
                                            } else {
                                                best[b].0 = best[b].0.max(amount);
                                                best[b].1 += 1;
                                            }
                                        } else if b != 0 {
                                            result.joins += 1;
                                            result.pairs += u64::from(best[b].1);
                                            result.offer(
                                                1,
                                                best[b].0 + start + val(y.score),
                                                i,
                                                pair,
                                            );
                                        }
                                    }
                                }
                            }
                            for &q in &wipe {
                                cache[q] = 0;
                            }
                        }
                    }
                }
                result
            }));
        }
        all.into_iter()
            .map(|p| p.join().unwrap())
            .collect::<Vec<_>>()
    });
    let mut r = Totals::new();
    for m in sums {
        r.visits += m.visits;
        r.unique += m.unique;
        r.pairs += m.pairs;
        r.joins += m.joins;
        for h in [0, 1] {
            r.roots[h] += m.roots[h];
            r.two[h] += m.two[h];
            let (i, j) = m.witness[h];
            r.offer(h, m.high[h], i, j);
        }
    }
    r
}
fn main() {
    let v = std::env::args().collect::<Vec<_>>();
    let a = Star::read(&v[1]);
    assert!((0..NS).all(|i| a.prev[a.next[i]] == i));
    assert_eq!(v.len(), 3);
    assert_eq!(D * CONV, M);
    let (y, price) = sparse(&v[2]);
    let costs = rows(&a, &v[1], y);
    let edges = a.contacts();
    println!("raw {}", edges.len() - 1);
    let raw = ledger::evaluate(&v[1], &a.rows, &edges, THREADS);
    let m = directed(&a, &v[1], price, &costs, &edges, &raw);
    drop(raw);
    drop(edges);
    let r = walk(&a, &m);
    println!(
        "roots {:?} two steps {:?} triangle visits {} distinct {} Q second joined {} paired {}",
        r.roots, r.two, r.visits, r.unique, r.joins, r.pairs
    );
    println!("maxima {:?} attained {:?}", r.high, r.witness);
    assert_eq!(
        (r.visits, r.unique, r.pairs),
        (66855559, 66831018, 1134916871)
    );
    assert!(r.high.into_iter().all(|score| score <= 0));
    println!("PASS");
}
