//! Enumerate the transitions required by the conditional triangle claims in §8.
use std::{
    collections::{BTreeMap, HashMap},
    fs::File,
    io::{BufRead, BufReader, BufWriter, Write},
};
#[allow(dead_code)]
#[path = "../../lib/turns/support.rs"]
mod support;
use support::{Dict, N};
type E = [u16; 6];

const BL: u16 = N as u16;

fn x([a, b, c, d, e, f]: E) -> E {
    [d, e, f, a, b, c]
}
fn lines(dir: &str, p: &str) -> impl Iterator<Item = String> {
    BufReader::new(File::open(format!("{dir}/{p}")).unwrap())
        .lines()
        .map(Result::unwrap)
}
struct Charts {
    d: Dict,
    inv: [u8; 96],
    comp: [[u8; 96]; 96],
}
impl Charts {
    fn new() -> Self {
        let mut d = Dict::new();
        let mut inv = [0; 96];
        let mut comp = [[0; 96]; 96];
        for g in 0..48 {
            for h in 0..48 {
                let q = (0..48)
                    .find(|&j| (0..N).all(|t| d.maps[j][t] == d.maps[g][d.maps[h][t] as usize]))
                    .unwrap();
                for i in 0..2 {
                    for k in 0..2 {
                        comp[g + 48 * i][h + 48 * k] = (q + 48 * (i ^ k)) as u8;
                    }
                }
                if q == 0 {
                    inv[g] = h as u8;
                    inv[g + 48] = (h + 48) as u8;
                }
            }
        }
        d.inv.push(BL);
        d.rev.push(BL);
        for row in &mut d.maps {
            row.push(BL);
        }
        Self { d, inv, comp }
    }
    fn act(&self, [a, b, c, d, e, f]: E, g: u8) -> E {
        let z = if g >= 48 {
            [c, b, a, f, e, d].map(|v| self.d.rev[v as usize])
        } else {
            [a, b, c, d, e, f]
        };
        z.map(|v| self.d.maps[(g % 48) as usize][v as usize])
    }
}
fn record(d: &Charts, data: &[u16], j: usize) -> E {
    let n = data.len() / 2;
    let l = (j + n - 1) % n;
    let r = (j + 1) % n;
    let before = data[2 * l + 1];
    let after = data[2 * j + 1];
    [
        if before == BL { BL } else { data[2 * l] },
        data[2 * j],
        if after == BL { BL } else { data[2 * r] },
        after,
        d.d.inv[data[2 * j] as usize],
        d.d.inv[before as usize],
    ]
}

fn input(name: &str) -> impl Iterator<Item = Vec<i64>> {
    BufReader::new(File::open(name).unwrap()).lines().map(|s| {
        s.unwrap()
            .split_ascii_whitespace()
            .map(|v| v.parse().unwrap())
            .collect()
    })
}
struct Nat {
    prev: Vec<usize>,
    next: Vec<usize>,
    q: Vec<bool>,
}
fn pair(c: &Charts, row: &[E], k: usize, g: u8) -> [E; 2] {
    let mut p = [
        row[(k + 1) % row.len()],
        row[(k + row.len() - 1) % row.len()],
    ]
    .map(|r| c.act(r, g));
    if g >= 48 {
        p.swap(0, 1);
    }
    p
}
fn main() {
    let argv = std::env::args().collect::<Vec<_>>();
    let args = &argv[1];
    let dir = args;
    let c = Charts::new();
    let mut a = Nat {
        prev: vec![],
        next: vec![],
        q: vec![],
    };
    let wire = std::fs::read(format!("{dir}/wide.edges")).unwrap();
    assert_eq!(wire.len(), 12 * 28997080);
    let edges = wire
        .chunks_exact(12)
        .map(|b| {
            std::array::from_fn::<_, 3, _>(|i| {
                u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap())
            })
        })
        .collect::<Vec<_>>();
    assert_eq!(edges[0], [104290, 654907, 28997079]);
    let edges = &edges[1..];
    let mut low = vec![];
    for row in input(&format!("{dir}/low.txt")) {
        let v = row[5..].iter().map(|&x| x as u16).collect::<Vec<_>>();
        let base = low.len();
        let n = v.len() / 2;
        for j in 0..n {
            a.prev.push(base + (j + n - 1) % n);
            a.next.push(base + (j + 1) % n);
            a.q.push(v[2 * j + 1] == BL);
            low.push(record(&c, &v, j));
        }
    }
    assert_eq!(low.len(), 654907);
    let mut high = vec![];
    for row in input(&format!("{dir}/high.txt")) {
        let v = row[5..].iter().map(|&x| x as u16).collect::<Vec<_>>();
        high.push(
            (0..v.len() / 2)
                .map(|j| record(&c, &v, j))
                .collect::<Vec<_>>(),
        );
    }
    let mut items = BTreeMap::<usize, Vec<(usize, usize, u8)>>::new();
    let mut occupied = std::collections::HashSet::new();
    for line in lines(dir, "active.links") {
        let mut s = line.split_ascii_whitespace();
        let id = s.next().unwrap().parse::<usize>().unwrap();
        let role = s.next().unwrap().as_bytes()[0];
        let idx = s.next().unwrap().parse::<usize>().unwrap();
        let j = s.next().unwrap().parse::<usize>().unwrap();
        assert!((730000000..740000000).contains(&id) && [b'I', b'P'].contains(&role));
        assert!(s.next().is_none());
        assert!(occupied.insert((j, role, idx)));
        items.entry(j).or_default().push((id, idx, role));
    }
    let mut names = HashMap::new();
    let mut only = HashMap::<(usize, [E; 2]), Option<usize>>::new();
    for (ix, file) in ["levels.txt", "literal.txt"].into_iter().enumerate() {
        for s in input(&format!("{args}/{file}")) {
            assert_eq!(s.len(), 5);
            let [j, u, h, k, b] = std::array::from_fn(|i| s[i] as usize);
            let g = b as u8;
            assert!(b < 96);
            let r = &high[h];
            assert_eq!(c.act(r[k], g), x(low[u]));
            let t = pair(&c, r, k, g);
            if items.contains_key(&j) {
                assert!(names.insert(j, (ix, u, h, k, g, t)).is_none());
            }
            if ix == 0 {
                only.entry((u, t))
                    .and_modify(|v| *v = None)
                    .or_insert(Some(j));
            }
        }
    }
    assert_eq!(items.len(), names.len());
    let mut seen = std::collections::HashSet::new();
    let mut queries = HashMap::<E, Vec<(usize, u8)>>::new();
    for &(_, u, _, _, _, _) in names.values() {
        if seen.insert(u) {
            for g in 0..96u8 {
                queries
                    .entry(c.act(x(low[u]), c.inv[g as usize]))
                    .or_default()
                    .push((u, g));
            }
        }
    }
    let mut cases = HashMap::<(usize, [E; 2]), Vec<(usize, usize, u8)>>::new();
    for (h, v) in high.iter().enumerate() {
        for (k, r) in v.iter().enumerate() {
            if let Some(list) = queries.get(r) {
                for &(u, g) in list {
                    cases
                        .entry((u, pair(&c, v, k, g)))
                        .or_default()
                        .push((h, k, g));
                }
            }
        }
    }
    // Use the ordered transition, including both charts, as key. Several
    // claims may entail the same transition but must then agree on its duty.
    let mut arms = BTreeMap::new();
    let mut counters = [0usize; 9];
    for (j, ls) in items {
        let (src, u, h, k, g, t) = names[&j];
        let opts = if src == 0 && only[&(u, t)].is_some() {
            &cases[&(u, t)][..]
        } else {
            &[(h, k, g)][..]
        };
        let typ = if src == 1 {
            0
        } else if only[&(u, t)].is_some() {
            1
        } else {
            2
        };
        counters[typ] += 1;
        for (id, idx, role) in ls {
            counters[3 + typ] += 1;
            let mut occurrences = 0usize;
            let mut turns = vec![];
            if role == b'I' {
                assert_eq!(idx / 2, u);
                assert!(!a.q[if idx % 2 == 1 { u } else { a.prev[u] }]);
                turns.push((idx % 2 == 1, 654907usize, 0u8));
            } else {
                let [l, r, bits] = edges[idx / 2].map(|v| v as usize);
                let motion = bits / 8;
                for bit in [0, 1] {
                    if bit != idx % 2 && bits & 4 == 0 {
                        continue;
                    }
                    assert_eq!(bits & (2 >> bit), 0);
                    let left = bit == 1;
                    let right = left == (motion >= 48);
                    let f = if left { a.prev[l] } else { a.next[l] };
                    let s = if right { a.prev[r] } else { a.next[r] };
                    if f == u {
                        turns.push((left, s, motion as u8));
                    }
                    if s == u {
                        turns.push((right, f, c.inv[motion]));
                    }
                }
            }
            assert!(!turns.is_empty());
            turns.sort();
            turns.dedup();
            for &(h, k, g) in opts {
                let v = &high[h];
                for &(positive, other, rel) in &turns {
                    let before = positive == (g < 48);
                    let at = if before {
                        (k + v.len() - 1) % v.len()
                    } else {
                        (k + 1) % v.len()
                    };
                    let z = if other == 654907 {
                        0
                    } else {
                        let chart = c.comp[c.inv[rel as usize] as usize][g as usize];
                        if c.act(v[at], chart) != x(low[other]) {
                            continue;
                        }
                        chart as usize
                    };
                    let sig = if before {
                        [h, at, other, z, u, g as usize]
                    } else {
                        [h, k, u, g as usize, other, z]
                    };
                    if let Some(previous) = arms.insert(sig, id) {
                        assert_eq!(previous, id, "inconsistent duties on {sig:?}");
                    }
                    occurrences += 1;
                    counters[6 + typ] += 1;
                }
            }
            assert!(occurrences > 0);
        }
    }
    assert_eq!(arms.len(), 8051);
    let mut out = BufWriter::new(File::create(format!("{dir}/active.arms")).unwrap());
    for (&[h, j, u, g, v, f], &id) in &arms {
        writeln!(out, "{id} {h} {j} {u} {g} {v} {f}").unwrap();
    }
    out.flush().unwrap();
    println!("coverage {counters:?} arms {}", arms.len());
}
