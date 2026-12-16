//! All marked two-contact paths among the selected low declarations.
use std::fs::{read, File};
use std::io::{BufRead, BufReader, BufWriter, Write};
fn inverse() -> [usize; 96] {
    let mut charts = Vec::new();
    for a in 0..6 {
        for b in 0..6 {
            for c in 0..6 {
                if a / 2 != b / 2 && b / 2 != c / 2 && c / 2 != a / 2 {
                    charts.push([a, a ^ 1, b, b ^ 1, c, c ^ 1]);
                }
            }
        }
    }
    assert_eq!(charts.len(), 48);
    std::array::from_fn(|k| {
        charts
            .iter()
            .position(|p| (0..6).all(|i| p[charts[k % 48][i]] == i))
            .unwrap()
            + 48 * (k / 48)
    })
}
fn main() {
    let dir = std::env::args()
        .nth(1)
        .expect("directory containing wide.rows, wide.edges, selected.mask");
    let mut prev = vec![];
    let mut next = vec![];
    let mut marked = vec![];
    for l in BufReader::new(File::open(format!("{dir}/wide.rows")).unwrap()).lines() {
        let fields = l
            .unwrap()
            .split_ascii_whitespace()
            .skip(5)
            .map(|x| x.parse::<usize>().unwrap())
            .collect::<Vec<_>>();
        let d = fields.len() / 2;
        assert_eq!(fields.len(), 2 * d);
        let first = marked.len();
        for j in 0..d {
            prev.push(first + (j + d - 1) % d);
            next.push(first + (j + 1) % d);
            marked.push(fields[2 * j + 1] == 1296);
        }
    }
    let n = marked.len();
    assert_eq!(n, 654907);
    let inv = inverse();
    let mut left = vec![vec![]; n];
    let mut right = left.clone();
    let mut live = 0;
    let slots = read(format!("{dir}/wide.edges")).unwrap();
    let use_it = read(format!("{dir}/selected.mask")).unwrap();
    assert_eq!(slots.len(), 12 * (use_it.len() + 1));
    assert_eq!(use_it[0], 0);
    for (k, t) in slots.chunks_exact(12).skip(1).enumerate() {
        if use_it[k] == 0 {
            continue;
        }
        assert_eq!(use_it[k], 1);
        live += 1;
        let [i, j, h]: [usize; 3] = std::array::from_fn(|r| {
            u32::from_le_bytes(t[4 * r..4 * r + 4].try_into().unwrap()) as usize
        });
        let g = h / 8;
        for (u, v, h, p) in [(i, j, g, 2 * k), (j, i, inv[g], 2 * k + 1)] {
            if p % 2 == 1 && u == v && inv[g] == g {
                continue;
            }
            if marked[u] {
                left[u].push((p, if h < 48 { prev[v] } else { next[v] }, h));
            }
            if marked[prev[u]] {
                right[prev[u]].push((p, if h < 48 { next[v] } else { prev[v] }, h));
            }
        }
    }
    assert_eq!(live, 1159587);
    let mut f = BufWriter::new(File::create(format!("{dir}/mkeys.all")).unwrap());
    let mut ct = 0;
    for i in 0..n {
        for &(p, j, g) in &left[i] {
            for &(q, k, h) in &right[i] {
                writeln!(f, "{i} {p} {q} {j} {g} {k} {h}").unwrap();
                ct += 1;
            }
        }
    }
    f.flush().unwrap();
    assert_eq!(ct, 10055267);
    println!("selected contacts {live}, marked paths {ct}");
}
