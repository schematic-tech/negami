// Verify the physical domain directly from the six rim labels.
// Independent residual-target construction and comparison to the production
// contact grammar. No prices or bounds loaded. Labels x and x^1 are opposite.
#[allow(dead_code)]
#[path = "../../lib/quads/pricer.rs"]
mod four;
#[path = "../../lib/turns/support.rs"]
mod support;
use std::collections::{HashMap, HashSet};
use support::{Dict, Word, pricer};
type Map = [u8; 6];
type Step = (u8, u8);
const RAW: &str = include_str!("../../generated/dictionary.tsv");

fn perms() -> Vec<Map> {
    fn next(k: usize, a: &mut Map, out: &mut Vec<Map>) {
        if k == 6 {
            out.push(*a);
            return;
        }
        for i in k..6 {
            a.swap(i, k);
            next(k + 1, a, out);
            a.swap(i, k);
        }
    }
    let mut out = vec![];
    next(0, &mut [0, 1, 2, 3, 4, 5], &mut out);
    assert_eq!(out.len(), 720);
    out.sort_unstable();
    out
}
fn valid(a: u8, b: u8) -> bool {
    a / 2 != b / 2
}
fn bit(a: u8, b: u8) -> u64 {
    1u64 << (6 * a + b)
}
fn pair(a: u8, b: u8) -> u64 {
    bit(a, b) | bit(b, a)
}
fn wiremask(p: &[Step]) -> u64 {
    p.iter().map(|&(a, b)| bit(a, b)).sum()
}
fn nbr(a: u8) -> u8 {
    (0..6).filter(|&b| valid(a, b)).map(|b| 1 << b).sum()
}

// Test strings of ordered crossings directly, without a path encoding.
fn projection(w: &[Step]) -> Option<u64> {
    let mut runs = Vec::<(u8, u8)>::new(); // leaf, set of targets
    for &(x, y) in w {
        if runs.last().is_none_or(|&(z, _)| z != x) {
            if runs.iter().any(|&(z, _)| z == x) {
                return None;
            }
            runs.push((x, 0))
        }
        runs.last_mut().unwrap().1 |= 1 << y;
    }
    if runs.len() < 3 {
        return Some(0);
    }
    assert_eq!(runs.len(), 3);
    let (x, y, z) = (runs[0].0, runs[1].0, runs[2].0);
    let darts = runs[1].1;
    if darts.count_ones() != 2 || ((1 << x) | (1 << z) | darts) != nbr(y) {
        return None;
    }
    Some(pair(x, y) | pair(y, z))
}
fn generate(w: &mut Word, out: &mut HashMap<Word, [u64; 2]>) {
    if !w.is_empty() {
        let flip = w.iter().map(|&(a, b)| (b, a)).collect::<Word>();
        let (Some(l), Some(r)) = (projection(w), projection(&flip)) else {
            return;
        };
        assert!(out.insert(w.clone(), [l, r]).is_none());
    }
    if w.len() == 5 {
        return;
    }
    for a in 0..6 {
        for b in 0..6 {
            if !valid(a, b) || w.contains(&(a, b)) {
                continue;
            }
            let n = w.len();
            if n >= 2 {
                let (x, y) = w[n - 2];
                let (u, v) = w[n - 1];
                if (x != u && u != a) || (y != v && v != b) {
                    continue;
                }
            }
            w.push((a, b));
            generate(w, out);
            w.pop();
        }
    }
}
fn undirected(m: u16) -> u64 {
    let mut p = 0;
    let mut b = 1u16;
    for a in 0..6 {
        for c in a + 1..6 {
            if b & m != 0 {
                p |= pair(a, c)
            }
            b *= 2
        }
    }
    p
}
fn dictionary(d: &Dict, p: &pricer::Pricer, maps: &[Map]) -> Vec<u64> {
    let mut expected = HashMap::new();
    generate(&mut vec![], &mut expected);
    let mut forces = vec![];
    let mut nums = [0; 6];
    assert_eq!(maps.len(), 48);
    assert_eq!(p.actions().len(), 96);
    for (i, line) in RAW.lines().enumerate() {
        let w = &d.words[i];
        assert!(i < 1296);
        let n: Vec<u16> = line
            .split(|x: char| !x.is_ascii_digit())
            .filter(|s| !s.is_empty())
            .map(|s| s.parse().unwrap())
            .collect();
        assert_eq!(n.len(), 5 + 2 * w.len());
        assert!(
            w.iter()
                .enumerate()
                .all(|(k, &(x, y))| n[2 + 2 * k] == x as u16 && n[3 + 2 * k] == y as u16)
        );
        assert_eq!(n[0] as usize, i);
        assert_eq!(n[1], d.inv[i]);
        assert_eq!(
            d.words[d.inv[i] as usize],
            w.iter().rev().map(|&(x, y)| (y, x)).collect::<Word>()
        );
        assert_eq!(
            d.words[d.swp[i] as usize],
            w.iter().map(|&(x, y)| (y, x)).collect::<Word>()
        );
        assert_eq!(
            d.words[d.rev[i] as usize],
            w.iter().copied().rev().collect::<Word>()
        );
        let f = expected.remove(w).unwrap();
        assert_eq!(f, [undirected(n[n.len() - 3]), undirected(n[n.len() - 2])]);
        assert_eq!(wiremask(w), p.tile_slots(i));
        nums[w.len()] += 1;
        for (g, a) in maps.iter().enumerate() {
            let image = w
                .iter()
                .map(|&(x, y)| (a[x as usize], a[y as usize]))
                .collect::<Word>();
            let t = d.maps[g][i] as usize;
            assert_eq!(d.words[t], image);
            assert_eq!(p.actions()[g][i] as usize, t);
            assert_eq!(p.actions()[g + 48][i], d.rev[t]);
        }
        forces.push(f[0])
    }
    assert!(expected.is_empty());
    assert_eq!(forces.len(), 1296);
    println!("vocabulary by length {:?}, 96 verified actions", &nums[1..]);
    forces
}

fn own(a: Map, m: u8) -> Option<u64> {
    let mut v = 0;
    for i in 0..6 {
        if m >> i & 1 == 1 {
            let (x, y) = (a[i], a[(i + 1) % 6]);
            if !valid(x, y) {
                return None;
            }
            v |= pair(x, y)
        }
    }
    Some(v)
}
fn scaffolds(p: &pricer::Pricer, maps: &[Map]) {
    let mut all = HashSet::new();
    for a in perms() {
        if a[0] == 0 {
            for m in 0..64 {
                if let Some(v) = own(a, m) {
                    assert!(all.insert((a, v)))
                }
            }
        }
    }
    let total = all.len();
    for o in p.orbits() {
        let (a, m) = p.scaffold(o.scaffold);
        let mut orbit = HashSet::new();
        for g in maps {
            let b = a.map(|x| g[x as usize]);
            let v = own(b, m).unwrap();
            for mut z in [b, {
                let mut y = b;
                y.reverse();
                y
            }] {
                let h = b_index(&z);
                z.rotate_left(h);
                orbit.insert((z, v));
            }
        }
        assert_eq!(orbit.len(), o.multiplicity);
        for x in orbit {
            assert!(all.remove(&x))
        }
    }
    assert!(all.is_empty());
    println!(
        "scaffolds {total}, representative partition {}",
        p.orbits().len()
    );
}
fn b_index(z: &Map) -> usize {
    z.iter().position(|&x| x == 0).unwrap()
}
fn canonical<const N: usize>(w: [u16; N], actions: &[Vec<u16>]) -> [u16; N] {
    let mut v = [u16::MAX; N];
    for (j, a) in actions.iter().enumerate() {
        let mut dst = w.map(|i| a[i as usize]);
        if j >= 48 {
            dst.reverse()
        }
        v = v.min(dst)
    }
    v
}

type Node = (u8, u8); // leaf label and remaining target set
struct Tiles {
    total: usize,
    next: Map,
    masks: [u8; 6],
    start: [usize; 6],
    legal: HashMap<Node, Vec<(u16, Node)>>,
}
impl Tiles {
    fn new(a: Map, own: u64, d: &Dict, forces: &[u64]) -> Self {
        let mut h = Self {
            total: 0,
            next: [0; 6],
            masks: [0; 6],
            start: [0; 6],
            legal: HashMap::new(),
        };
        for k in 0..6 {
            let x = a[k];
            let j = x as usize;
            h.next[j] = a[(k + 1) % 6];
            let set = nbr(x) & !((own >> (6 * x)) as u8);
            h.masks[j] = set;
            h.start[j] = h.total;
            h.total += set.count_ones() as usize;
        }
        for x in 0..6u8 {
            for s in 1..64u8 {
                if s & !h.masks[x as usize] != 0 {
                    continue;
                }
                let mut list = vec![];
                for (id, w) in d.words.iter().enumerate() {
                    if w[0].0 != x || forces[id] & !own != 0 {
                        continue;
                    }
                    if let Some(dest) = h.apply((x, s), w) {
                        list.push((id as u16, dest))
                    }
                }
                assert!(!list.is_empty());
                h.legal.insert((x, s), list);
            }
        }
        h
    }
    fn apply(&self, (mut x, mut left): Node, w: &[Step]) -> Option<Node> {
        for &(a, b) in w {
            if a != x || left >> b & 1 == 0 {
                return None;
            }
            left ^= 1 << b;
            if left == 0 {
                x = self.next[x as usize];
                left = self.masks[x as usize]
            }
        }
        Some((x, left))
    }
    fn start_at(&self, (x, s): Node) -> usize {
        self.start[x as usize] + (self.masks[x as usize] ^ s).count_ones() as usize
    }
}
#[derive(Default)]
struct Count {
    starts: usize,
    singles: usize,
    doubles: usize,
    triples: usize,
    fours: usize,
    roots: usize,
    runs3: usize,
}
fn orbit(
    h: &Tiles,
    o: &pricer::Orbit,
    p: &pricer::Pricer,
    d: &Dict,
    c: &mut Count,
    seen: &mut HashSet<[u16; 4]>,
) {
    let mut keys = vec![];
    let mut rows = HashMap::new();
    let mut cut: Vec<_> = (0..h.total).collect();
    // Recover forgotten target information from the output states themselves.
    for i in 0..o.states.len() - 1 {
        let a = o.states[i].tile;
        let b = o.second_tile(i);
        let w = &d.words[a as usize];
        let x = w[0].0;
        let mut left = 0;
        let mut inside = true;
        for &(v, y) in w.iter().chain(&d.words[b as usize]) {
            if x != v {
                inside = false;
                break;
            }
            left |= 1 << y;
        }
        if inside {
            for &e in o.next(i) {
                let t = o.second_tile(e.dst as usize);
                let l = &d.words[t as usize];
                if l.len() == 1 && l[0].0 == x {
                    left |= 1 << l[0].1
                }
            }
        }
        let key = ((x, left), a, b);
        let pos = h.start_at(key.0);
        assert_eq!(pos, o.states[i].start as usize);
        cut.retain(|&k| ((h.total + k - pos) % h.total < w.len()) == (i < o.roots));
        assert!(rows.insert(key, i).is_none());
        keys.push(key)
    }
    assert!(!cut.is_empty());
    c.roots += o.roots;
    c.starts += h.legal.len();
    for (&root, steps) in &h.legal {
        c.singles += steps.len();
        for &(a, u) in steps {
            let aa = &d.words[a as usize];
            for &(b, v) in &h.legal[&u] {
                c.doubles += 1;
                let key = (root, a, b);
                let i = rows.remove(&key).unwrap();
                let sug = o.next(i);
                assert_eq!(sug.len(), h.legal[&v].len());
                for (&(t, r), &e) in h.legal[&v].iter().zip(sug) {
                    c.triples += 1;
                    if root == r {
                        c.runs3 += 1
                    }
                    let j = e.dst as usize;
                    assert_eq!(keys[j], (u, b, t));
                    assert!(j < o.roots || j > i);
                    let w = [a, b, t];
                    assert_eq!(p.terms()[e.term as usize], canonical(w, p.actions()));
                    assert_eq!(aa[0].0, root.0);
                    let k = p.tile_slots(a as usize)
                        | p.tile_slots(b as usize)
                        | p.tile_slots(t as usize);
                    if k.count_ones() as usize
                        != w.into_iter()
                            .map(|s| d.words[s as usize].len())
                            .sum::<usize>()
                    {
                        continue;
                    }
                    for &(z, _) in &h.legal[&r] {
                        if k & p.tile_slots(z as usize) != 0 {
                            continue;
                        }
                        seen.insert([a, b, t, z]);
                        c.fours += 1;
                    }
                }
            }
        }
    }
    assert!(rows.is_empty());
}
fn main() {
    let d = Dict::new();
    let p = pricer::prepare();
    let maps = perms()
        .into_iter()
        .filter(|a| (0..6).all(|x| a[x ^ 1] == (a[x] ^ 1)))
        .collect::<Vec<_>>();
    let forces = dictionary(&d, &p, &maps);
    scaffolds(&p, &maps);
    let mut seen = HashSet::new();
    let mut c = Count::default();
    for o in p.orbits() {
        let (a, m) = p.scaffold(o.scaffold);
        orbit(
            &Tiles::new(a, own(a, m).unwrap(), &d, &forces),
            o,
            &p,
            &d,
            &mut c,
            &mut seen,
        )
    }
    println!(
        "residual nodes {} single steps {} two-step states {} three-step transitions {} roots {} three-step returns {}",
        c.starts, c.singles, c.doubles, c.triples, c.roots, c.runs3
    );
    assert_eq!(c.runs3, 0);
    assert_eq!(
        p.terms().len(),
        p.terms().iter().collect::<HashSet<_>>().len()
    );
    let mut two = HashSet::new();
    let mut three = HashSet::new();
    for &row in p.terms() {
        for (j, a) in p.actions().iter().enumerate() {
            let mut v = row.map(|x| a[x as usize]);
            if j >= 48 {
                v.reverse()
            }
            three.insert(v);
            let [x, y, _] = v;
            two.insert((x, d.inv[y as usize]));
        }
    }
    assert_eq!(two.len(), d.arcs.iter().map(|a| a.len()).sum::<usize>());
    for (i, a) in d.arcs.iter().enumerate() {
        for &v in a {
            assert!(two.contains(&(i as u16, v)))
        }
    }
    println!(
        "raw arcs {} signed triples {} normalized triples {}",
        two.len(),
        three.len(),
        p.terms().len()
    );
    let four = four::prepare();
    assert_eq!(four.actions(), p.actions());
    let norm: HashSet<_> = seen.iter().map(|&v| canonical(v, p.actions())).collect();
    assert_eq!(norm.len(), four.terms().len());
    assert_eq!(norm, four.terms().iter().copied().collect::<HashSet<_>>());
    for v in four.terms() {
        assert!(norm.contains(v))
    }
    assert_eq!(c.fours, four.stats().5);
    println!(
        "eligible four-step occurrences {} distinct before symmetries {} normalized {}",
        c.fours,
        seen.len(),
        norm.len()
    );
    let files: Vec<_> = std::env::args().skip(1).collect();
    if !files.is_empty() {
        assert_eq!(files.len(), 2);
        for i in 0..2 {
            literal(
                &files[i],
                [104290, 542030][i],
                &d,
                p.actions(),
                &forces,
                &three,
                &norm,
            )
        }
    }
    println!("PASS")
}

// Check the printed local data as words in their own right. This is separate
// from completeness of the threshold search and all pricing arguments.
fn literal(
    file: &str,
    expected: usize,
    d: &Dict,
    actions: &[Vec<u16>],
    forces: &[u64],
    fit3: &HashSet<[u16; 3]>,
    fit4: &HashSet<[u16; 4]>,
) {
    use std::io::BufRead;
    let mut rows = 0;
    let mut slots = 0;
    let mut marks = 0;
    let mut full = 0;
    let mut hist = [0; 25];
    let bl = d.words.len() as u16;
    let star = |x: u16| if x == bl { bl } else { d.inv[x as usize] };
    let bar = |x: u16| if x == bl { bl } else { d.rev[x as usize] };
    for row in std::io::BufReader::new(std::fs::File::open(file).unwrap()).lines() {
        let row = row.unwrap();
        let data = row
            .split_ascii_whitespace()
            .skip(5)
            .map(|x| x.parse::<u16>().unwrap())
            .collect::<Vec<_>>();
        let n = data.len() / 2;
        assert_eq!(data.len(), 2 * n);
        assert!((4..=24).contains(&n));
        rows += 1;
        slots += n;
        hist[n] += 1;
        let t = |i: usize| data[2 * (i % n)];
        let y = |i: usize| data[2 * (i % n) + 1];
        let mut pairs = vec![];
        let mut forced = 0;
        for i in 0..n {
            let a = t(i) as usize;
            pairs.extend_from_slice(&d.words[a]);
            forced |= forces[a]
        }
        let k = pairs.len();
        assert!((12..=24).contains(&k));
        // Recover precisely the own edges from missing ordered crossings.
        let mut own = 0;
        let mut adj = 0;
        let mut count = [0; 6];
        let mut jumps = [0; 6];
        for j in 0..k {
            let (x, b) = pairs[j];
            let nxt = pairs[(j + 1) % k].0;
            let flag = 1 << b;
            assert_eq!(count[x as usize] & flag, 0);
            count[x as usize] |= flag;
            if nxt != x {
                adj |= pair(x, nxt);
                jumps[x as usize] += 1
            }
        }
        assert_eq!(jumps, [1; 6]);
        for i in 0..6u8 {
            let l: u8 = count[i as usize];
            assert!((2..=4).contains(&l.count_ones()));
            assert_eq!(l & !nbr(i), 0);
            let missing = nbr(i) ^ l;
            for j in 0..6u8 {
                if missing >> j & 1 != 0 {
                    assert_eq!(count[j as usize] >> i & 1, 0);
                    assert_ne!(adj & pair(i, j), 0);
                    own |= pair(i, j)
                }
            }
        }
        assert_eq!(forced & !own, 0);
        let e = |a: u16, b: u16, c: u16, l: u16, r: u16| {
            [
                if l == bl { bl } else { a },
                b,
                if r == bl { bl } else { c },
                r,
                star(b),
                star(l),
            ]
        };
        for i in 0..n {
            let [a, b, c, v] = [t(i + n - 1), t(i), t(i + 1), t(i + 2)];
            let (l, r) = (y(i + n - 1), y(i));
            assert!(fit4.contains(&canonical([a, b, c, v], actions)));
            assert!(fit3.contains(&[a, b, c]));
            assert!(d.has[b as usize * d.words.len() + star(c) as usize]);
            if r == bl {
                marks += 1
            } else {
                assert!(d.has[star(c) as usize * d.words.len() + r as usize]);
                assert!(d.has[r as usize * d.words.len() + b as usize])
            }
            if l != bl && r != bl {
                assert!(fit3.contains(&[r, star(b), star(l)]));
                full += 1
            }
            // Reflection reverses owner order and replaces each preceding
            // third word by its coordinate swap. Check in the literal frame.
            let [h, j, k, m, z, q] = e(a, b, c, l, r);
            assert_eq!(
                e(bar(c), bar(b), bar(a), star(bar(r)), star(bar(l))),
                [k, j, h, q, z, m].map(bar)
            );
        }
    }
    assert_eq!(rows, expected);
    println!(
        "literal rows {rows} slots {slots} marked {marks} full {full} degree histogram {:?}",
        &hist[4..]
    );
}
