// The contact map. Generate the four finite tables from the label set alone.
// The single command-line argument names an output directory.
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    env,
    fs::{File, create_dir_all},
    io::{BufWriter, Write},
    path::PathBuf,
};
type Labels = [u8; 6];
type Word = Vec<(u8, u8)>;
type Site = (u8, u8); // Current leaf, nonempty set of targets still available
type Id = u16;

fn permutations() -> Vec<Labels> {
    fn fill(a: &mut Labels, k: usize, list: &mut Vec<Labels>) {
        if k == 6 {
            list.push(*a);
            return;
        }
        for i in k..6 {
            a.swap(k, i);
            fill(a, k + 1, list);
            a.swap(k, i)
        }
    }
    let mut list = vec![];
    fill(&mut [0, 1, 2, 3, 4, 5], 0, &mut list);
    list.sort_unstable();
    list
}
fn rim(x: u8, y: u8) -> bool {
    x / 2 != y / 2
}
// The fifteen unordered pairs in lexicographic order.
fn edge(a: u8, b: u8) -> u16 {
    let (x, y) = (a.min(b), a.max(b));
    assert_ne!(x, y);
    1 << (x * (11 - x) / 2 + (y - x - 1))
}
fn reverse(w: &Word) -> Word {
    w.iter().rev().map(|&(a, b)| (b, a)).collect()
}

fn force(w: &Word) -> Option<u16> {
    let mut runs = vec![];
    for &(x, _) in w {
        if runs.last() != Some(&x) {
            if runs.contains(&x) {
                return None;
            }
            runs.push(x)
        }
    }
    if runs.len() <= 2 {
        return Some(0);
    }
    let &[x, y, z] = runs.as_slice() else {
        return None;
    };
    let mut set = vec![x, z];
    set.extend(w.iter().filter_map(|&(a, b)| (a == y).then_some(b)));
    set.sort_unstable();
    let ok = set.into_iter().eq((0..6).filter(|&b| rim(y, b)));
    ok.then(|| edge(x, y) | edge(y, z))
}

fn letters() -> Vec<Word> {
    fn extend(w: &mut Word, out: &mut Vec<Word>) {
        if !w.is_empty() {
            if force(w).is_none() || force(&reverse(w)).is_none() {
                return;
            }
            out.push(w.clone())
        }
        if w.len() == 5 {
            return;
        }
        for a in 0..6 {
            for b in 0..6 {
                if !rim(a, b) || w.contains(&(a, b)) {
                    continue;
                }
                if let [.., (x, y), (u, v)] = w.as_slice() {
                    if x != u && *u != a || y != v && *v != b {
                        continue;
                    }
                }
                w.push((a, b));
                extend(w, out);
                w.pop();
            }
        }
    }
    let mut out = vec![];
    extend(&mut vec![], &mut out);
    out.sort_by_cached_key(|w| {
        (
            w.iter().map(|t| t.0).collect::<Vec<_>>(),
            w.iter().map(|t| t.1).collect::<Vec<_>>(),
        )
    });
    out
}
fn kind(w: &Word) -> usize {
    match w.len() {
        1 => 0,
        2 => {
            if w[0].0 == w[1].0 {
                1
            } else if w[0].1 == w[1].1 {
                2
            } else {
                3
            }
        }
        3 => 4,
        4 => {
            if w[0].0 != w[1].0 {
                5
            } else {
                6
            }
        }
        5 => 7,
        _ => unreachable!(),
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Scaffold {
    a: Labels,
    own: u16,
}
fn representatives(perms: &[Labels], sym: &[Labels]) -> (usize, BTreeSet<Scaffold>) {
    let mut n = 0;
    let mut reps = BTreeSet::new();
    for &a in perms.iter().filter(|a| a[0] == 0) {
        'mask: for m in 0..64 {
            for i in 0..6 {
                if m >> i & 1 != 0 && !rim(a[i], a[(i + 1) % 6]) {
                    continue 'mask;
                }
            }
            n += 1;
            let mut orbit = vec![];
            for g in sym {
                let z = a.map(|x| g[x as usize]);
                let own = (0..6)
                    .filter(|&i| m >> i & 1 != 0)
                    .map(|i| edge(z[i], z[(i + 1) % 6]))
                    .sum();
                for dir in [1, 5] {
                    let first = z.iter().position(|&w| w == 0).unwrap();
                    orbit.push(Scaffold {
                        a: std::array::from_fn(|i| z[(first + dir * i) % 6]),
                        own,
                    });
                }
            }
            reps.insert(*orbit.iter().min().unwrap());
        }
    }
    (n, reps)
}

fn transitions(s: Scaffold, words: &[Word]) -> BTreeMap<Site, Vec<(Id, Site)>> {
    let mut next = [0; 6];
    let mut targets = [0u8; 6];
    for i in 0..6 {
        let a = s.a[i];
        next[a as usize] = s.a[(i + 1) % 6];
        for b in 0..6 {
            if rim(a, b) && s.own & edge(a, b) == 0 {
                targets[a as usize] |= 1 << b
            }
        }
    }
    let mut graph = BTreeMap::new();
    for a in 0..6 {
        for m in 1..64 {
            if m & !targets[a as usize] != 0 {
                continue;
            }
            let mut arcs = vec![];
            'word: for (i, w) in words.iter().enumerate() {
                if w[0].0 != a || force(w).unwrap() & !s.own != 0 {
                    continue;
                }
                let (mut x, mut left) = (a, m);
                for &(b, c) in w {
                    if b != x || left >> c & 1 == 0 {
                        continue 'word;
                    }
                    left ^= 1 << c;
                    if left == 0 {
                        x = next[x as usize];
                        left = targets[x as usize]
                    }
                }
                arcs.push((Id::try_from(i).unwrap(), (x, left)))
            }
            graph.insert((a, m), arcs);
        }
    }
    graph
}
fn canonical<const N: usize>(row: [Id; N], maps: &[Vec<Id>]) -> [Id; N] {
    let mut z = [Id::MAX; N];
    for (i, m) in maps.iter().enumerate() {
        let mut v = row.map(|x| m[x as usize]);
        if i >= 48 {
            v.reverse()
        }
        z = z.min(v)
    }
    z
}

fn main() {
    let path = PathBuf::from(env::args().nth(1).expect("output directory"));
    create_dir_all(&path).unwrap();
    let output = |name: &str| BufWriter::new(File::create(path.join(name)).unwrap());
    let perms = permutations();
    let sym = perms
        .iter()
        .copied()
        .filter(|g| (0..6).all(|i| g[i ^ 1] == (g[i] ^ 1)))
        .collect::<Vec<_>>();
    let words = letters();
    let idx = words
        .iter()
        .enumerate()
        .map(|(i, w)| (w.clone(), Id::try_from(i).unwrap()))
        .collect::<HashMap<_, _>>();
    let mut dictionary = output("dictionary.tsv");
    let mut star = vec![];
    let mut mask = vec![];
    let mut count = [0; 5];
    for (i, w) in words.iter().enumerate() {
        let v = reverse(w);
        let j = idx[&v];
        star.push(j);
        mask.push(w.iter().fold(0u64, |r, &(x, y)| r | 1 << (6 * x + y)));
        count[w.len() - 1] += 1;
        writeln!(
            dictionary,
            "{i}\t{j}\tTileKey {{ pairs: {w:?}, force_x: {}, force_y: {}, kind: {} }}",
            force(w).unwrap(),
            force(&v).unwrap(),
            kind(w)
        )
        .unwrap();
    }
    dictionary.flush().unwrap();
    let mut maps = vec![];
    for reflect in [false, true] {
        for g in &sym {
            maps.push(
                words
                    .iter()
                    .map(|w| {
                        let mut v = w
                            .iter()
                            .map(|&(a, b)| (g[a as usize], g[b as usize]))
                            .collect::<Word>();
                        if reflect {
                            v.reverse()
                        }
                        idx[&v]
                    })
                    .collect::<Vec<_>>(),
            );
        }
    }
    assert_eq!(maps.len(), 96);
    let (total, reps) = representatives(&perms, &sym);
    println!(
        "words {:?}, scaffolds {total} in {} classes",
        count,
        reps.len()
    );

    let mut pairs = HashSet::new();
    let mut triples = HashSet::new();
    let mut four = HashSet::new();
    for &s in &reps {
        let graph = transitions(s, &words);
        for arcs in graph.values() {
            for &(a, i) in arcs {
                for &(b, j) in &graph[&i] {
                    pairs.insert([a, b]);
                    for &(c, k) in &graph[&j] {
                        triples.insert([a, b, c]);
                        for &(d, _) in &graph[&k] {
                            let w = [a, b, c, d];
                            let mut used = 0u64;
                            if w.iter().all(|&id| {
                                let h = mask[id as usize];
                                let ok = h & used == 0;
                                used |= h;
                                ok
                            }) {
                                four.insert(w);
                            }
                        }
                    }
                }
            }
        }
    }
    let fit3 = triples
        .into_iter()
        .map(|w| canonical(w, &maps))
        .collect::<BTreeSet<_>>();
    let fit4 = four
        .into_iter()
        .map(|w| canonical(w, &maps))
        .collect::<BTreeSet<_>>();
    fn size<const N: usize>(s: &BTreeSet<[u16; N]>, maps: &[Vec<u16>]) -> usize {
        s.iter()
            .map(|&w| {
                96 / maps
                    .iter()
                    .enumerate()
                    .filter(|(i, m)| {
                        let mut q = w.map(|v| m[v as usize]);
                        if *i >= 48 {
                            q.reverse()
                        }
                        q == w
                    })
                    .count()
            })
            .sum()
    }
    assert_eq!(size(&fit3, &maps), 1_200_816);
    assert_eq!(size(&fit4, &maps), 22_711_152);
    let mut f3 = output("fit3.tsv");
    let mut f4 = output("fit4.tsv");
    for [a, b, c] in &fit3 {
        writeln!(f3, "{a} {b} {c}").unwrap()
    }
    for [a, b, c, d] in &fit4 {
        writeln!(f4, "{a} {b} {c} {d}").unwrap()
    }
    f3.flush().unwrap();
    f4.flush().unwrap();
    let mut arcs = BTreeSet::new();
    for [a, b] in pairs {
        for (j, g) in maps.iter().enumerate() {
            let [x, y] = if j < 48 { [a, b] } else { [b, a] };
            arcs.insert((g[x as usize], star[g[y as usize] as usize]));
        }
    }
    let mut groups = 0;
    let mut stream = output("arc-orbits.tsv");
    writeln!(stream, "# x y orbit").unwrap();
    let count = arcs.len();
    while let Some(&(x, y)) = arcs.first() {
        let block = maps[..48]
            .iter()
            .map(|g| (g[x as usize], g[y as usize]))
            .collect::<BTreeSet<_>>();
        for w in block {
            assert!(arcs.remove(&w));
            writeln!(stream, "{} {} {groups}", w.0, w.1).unwrap();
        }
        groups += 1;
    }
    stream.flush().unwrap();
    println!(
        "arcs {count} in {groups} direct orbits, fit3 {} fit4 {}",
        fit3.len(),
        fit4.len()
    );
}
