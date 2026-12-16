// Reconstruct all local high bills from the word dictionary and low requests.
#![allow(dead_code)]
#[path = "../../lib/turns/support.rs"]
mod support;
use support::{Dict, N};
include!("../../lib/rings/ring.rs");
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::{BufRead, BufReader, Read};
const NL: usize = 654907;
const LOW: usize = 104290;
fn lines(d: &str, k: &str) -> impl Iterator<Item = String> {
    BufReader::new(std::fs::File::open(format!("{d}/{k}")).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn readrow<const K: usize>(s: &str) -> [usize; K] {
    let mut f = s.split_ascii_whitespace();
    let v = std::array::from_fn(|_| f.next().unwrap().parse().unwrap());
    assert!(f.next().is_none());
    v
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    let dir = &args[1];
    let mut ask = HashMap::<usize, Vec<(usize, bool, usize)>>::new();
    let mut occupied = HashSet::new();
    let mut raw = BTreeMap::new();
    for line in lines(dir, "active.links") {
        let mut f = line.split_ascii_whitespace();
        let v = f.next().unwrap().parse::<usize>().unwrap();
        let single = match f.next() {
            Some("I") => true,
            Some("P") => false,
            _ => panic!(),
        };
        let slot = f.next().unwrap().parse::<usize>().unwrap();
        let j = f.next().unwrap().parse::<usize>().unwrap();
        assert!(f.next().is_none() && (730000000..740000000).contains(&v));
        if !single {
            assert!((1..=28997078).contains(&(slot / 2)));
            raw.insert(slot / 2, [0usize; 3]);
        }
        assert!(occupied.insert((j, single, slot)));
        ask.entry(j).or_default().push((v, single, slot));
    }
    let mut answers = HashMap::new();
    for line in lines(dir, "active.arms") {
        let [id, h, r, u, p, v, q] = readrow::<7>(&line);
        assert!(answers.insert([h, r, u, p, v, q], id).is_none());
    }
    let sy = Sym::new();
    let mut names = vec![];
    for source in ["low.txt", "high.txt"] {
        if source == "high.txt" {
            assert_eq!(names.len(), LOW);
        }
        for line in lines(dir, source) {
            let mut row = "0".to_string();
            for token in line.split_ascii_whitespace().skip(5) {
                row.push(' ');
                row.push_str(token);
            }
            names.push(row);
        }
    }
    let d = Data::read(&sy, &names);
    drop(names);
    assert_eq!(d.lo[LOW], NL);
    // Compare all eligible low-low rows, including their raw indices.
    // The closed-face traversal sorts by slot and relative chart.
    // The independent high traversal first collects normalizing charts.
    let e = std::fs::read(format!("{dir}/wide.edges")).unwrap();
    let sides = std::fs::read(format!("{dir}/wide.sides")).unwrap();
    let grants = std::fs::read(format!("{dir}/wide.grants")).unwrap();
    assert_eq!(e.len(), 12 * 28997080);
    assert_eq!(sides.len(), 16 * 28997079);
    assert_eq!(grants.len(), 8 * 28997079);
    let contact = |j: usize| &e[12 * (j + 1)..12 * (j + 2)];
    for (&j, r) in raw.iter_mut() {
        let b = contact(j);
        *r = std::array::from_fn(|i| {
            u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap()) as usize
        });
        let [a, b, g] = *r;
        assert_eq!(d.p[a], sy.port(exch(d.p[b]), g / 8));
        assert_eq!(
            g % 4,
            usize::from(d.p[a][0] == Z) + 2 * usize::from(d.p[a][2] == Z)
        );
        assert_eq!(g % 8 >= 4, a == b && g / 8 < 48 && sy.inv[g / 8] == g / 8);
    }
    let mut compare = HashSet::new();
    let mut tape = BufReader::with_capacity(1 << 22, std::fs::File::open(&args[2]).unwrap());
    let mut b = [0u8; 40];
    let mut eligible = sides
        .chunks_exact(16)
        .enumerate()
        .skip(1)
        .filter(|(_, x)| i64::from_le_bytes(x[..8].try_into().unwrap()) != i64::MAX);
    let mut count = 0usize;
    for _ in 0..155341586 {
        tape.read_exact(&mut b).unwrap();
        let k = u32::from_le_bytes(b[12..16].try_into().unwrap()) as usize;
        if k == 0 {
            assert!(u32::from_le_bytes(b[4..8].try_into().unwrap()) >= NL as u32);
            continue;
        }
        let (index, amounts) = eligible.next().unwrap();
        assert_eq!(k, index);
        assert_eq!(&b[..12], contact(k));
        assert_eq!(&b[16..32], amounts);
        assert_eq!(b[32..], grants[8 * k..8 * (k + 1)]);
        count += 1;
        if let Some(v) = raw.get(&k) {
            assert_eq!(
                *v,
                std::array::from_fn(
                    |i| u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap()) as usize
                )
            );
            assert!(compare.insert(k));
        }
    }
    assert_eq!(count, 19354374);
    assert!(eligible.next().is_none());
    assert_eq!(tape.read(&mut [0]).unwrap(), 0);
    assert_eq!(compare.len(), raw.len());
    let window = |k: usize| [d.p[d.nx[k][0]], d.p[k], d.p[d.nx[k][1]]];
    let move_to = |mut w: [Port; 3], g: usize| {
        if g >= 48 {
            w.swap(0, 2);
        }
        w.map(|p| sy.port(p, g))
    };
    let mut grouped = HashMap::new();
    let mut named = BTreeMap::new();
    for (kind, path) in ["levels.txt", "literal.txt"].into_iter().enumerate() {
        for line in lines(dir, path) {
            let [id, u, h, k, g] = readrow::<5>(&line);
            let k = d.lo[LOW + h] + k;
            assert!(k < d.lo[LOW + h + 1] && u < NL);
            let local = move_to(window(k), g);
            assert_eq!(local[1], exch(d.p[u]));
            if kind == 0 {
                *grouped.entry((u, local)).or_insert(0usize) += 1;
            }
            if ask.contains_key(&id) {
                assert!(named.insert(id, (kind, u, h, k, g, local)).is_none());
            }
        }
    }
    assert_eq!(named.len(), ask.len());
    let mut reverse = HashMap::<[Port; 3], Vec<(usize, usize)>>::new();
    let mut options = HashMap::new();
    for (&id, &(kind, u, h, k, g, r)) in &named {
        if kind == 0 && grouped[&(u, r)] == 1 {
            for t in 0..96 {
                reverse
                    .entry(move_to(r, sy.inv[t]))
                    .or_default()
                    .push((id, t));
            }
        } else {
            options.insert(id, vec![(h, k, g)]);
        }
    }
    let fixed = options.len();
    for owner in LOW..d.words.len() {
        for k in d.lo[owner]..d.lo[owner + 1] {
            if let Some(list) = reverse.get(&window(k)) {
                for &(j, g) in list {
                    assert_eq!(move_to(window(k), g), named[&j].5);
                    options.entry(j).or_default().push((owner - LOW, k, g));
                }
            }
        }
    }
    assert_eq!(options.len(), named.len());
    let mut reached = HashSet::new();
    let mut roles = 0;
    let mut utter = 0;
    let mut cnt = [0usize; 2];
    let mut flags = HashMap::<[usize; 6], u8>::new();
    for (id, terms) in ask {
        let (_, u, _, _, _, _) = named[&id];
        for (key, single, code) in terms {
            roles += 1;
            let mut count = 0;
            for &(h, k, g) in &options[&id] {
                let mut sigs = HashSet::new();
                for side in 0..2 {
                    // u is the radial slot at low, k at high. Determine which
                    // second radial slot and which low-low slot border this side.
                    let z = usize::from((g >= 48) ^ (side == 1));
                    let other = d.nx[u][z];
                    let t = if side == 0 { k } else { d.nx[k][0] };
                    if d.p[t][2] == Z {
                        continue;
                    }
                    let mut add = |v: usize, chart: usize| {
                        let (x, a, y, b) = if side == 0 {
                            (u, g, v, chart)
                        } else {
                            (v, chart, u, g)
                        };
                        sigs.insert(([h, t - d.lo[LOW + h], x, a, y, b], side));
                    };
                    if single {
                        if 2 * u + z == code {
                            add(NL, 0);
                        }
                        continue;
                    }
                    let [l, r, bits] = raw[&(code / 2)];
                    let a = bits / 8;
                    let mate = d.nx[k][1 - side];
                    for rev in [false, true] {
                        let (from, to, rel) = if rev { (r, l, sy.inv[a]) } else { (l, r, a) };
                        if from != other {
                            continue;
                        }
                        let before = z ^ usize::from(rev && rel < 48);
                        if bits & 4 == 0 && before != code % 2 {
                            continue;
                        }
                        assert_eq!(bits & (2 >> before), 0);
                        let far = z ^ usize::from(rel < 48);
                        let v = d.nx[to][1 - far];
                        let chart = sy.mul[sy.inv[rel]][g];
                        if sy.port(d.p[mate], chart) == exch(d.p[v]) {
                            add(v, chart);
                        }
                    }
                }
                for (q, side) in sigs {
                    assert_eq!(
                        answers.get(&q),
                        Some(&key),
                        "missing {id} {key} {single} {code} {q:?}"
                    );
                    reached.insert(q);
                    *flags.entry(q).or_default() |= 1 << side;
                    count += 1;
                    cnt[usize::from(single)] += 1;
                }
            }
            assert!(count > 0, "unreachable {id} {code} {key}");
            utter += count;
        }
    }
    assert_eq!(reached.len(), answers.len());
    println!(
        "classes {} exact {} grouped {} LL {}",
        named.len(),
        fixed,
        named.len() - fixed,
        raw.len()
    );
    println!(
        "requests {roles} visits {utter} by P,I {cnt:?} billed {} from both {}",
        reached.len(),
        flags.values().filter(|&&x| x == 3).count()
    );
    println!("PASS");
}
