//! All marked two-contact paths over the entire low roster.
use std::fs::{File, read};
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
        .expect("directory containing wide.rows, wide.edges, wide.sides");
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
    let mut right = vec![vec![]; n];
    let slots = read(format!("{dir}/wide.edges")).unwrap();
    let side = read(format!("{dir}/wide.sides")).unwrap();
    assert_eq!(slots.len(), 12 * 28997080);
    assert_eq!(side.len(), 16 * 28997079);
    let mut arms = vec![];
    for (k, r) in slots.chunks_exact(12).skip(1).enumerate().skip(1) {
        let [u, v, h] = std::array::from_fn(|j| {
            u32::from_le_bytes(r[4 * j..4 * j + 4].try_into().unwrap()) as usize
        });
        if h & 3 == 0
            || i64::from_le_bytes(side[16 * k..16 * k + 8].try_into().unwrap()) == i64::MAX
        {
            continue;
        }
        let g = h / 8;
        for (z, (i, j, f)) in [(u, v, g), (v, u, inv[g])].into_iter().enumerate() {
            if z == 1 && i == j && g == f {
                continue;
            }
            let c = 2 * k + z;
            if marked[i] {
                left[i].push((c, if f < 48 { prev[j] } else { next[j] }, f));
                arms.push([i as u32, c as u32, 0]);
            }
            if marked[prev[i]] {
                right[prev[i]].push((c, if f < 48 { next[j] } else { prev[j] }, f));
                arms.push([prev[i] as u32, c as u32, 1]);
            }
        }
    }
    arms.sort_unstable();
    assert!(arms.windows(2).all(|x| x[0] != x[1]));
    let mut out = BufWriter::new(File::create(format!("{dir}/w248.arms")).unwrap());
    for r in &arms {
        for &x in r {
            out.write_all(&x.to_le_bytes()).unwrap();
        }
    }
    out.flush().unwrap();
    assert_eq!(arms.len(), 13811017);
    let count = (0..n)
        .map(|j| left[j].len() * right[j].len())
        .sum::<usize>();
    assert_eq!(count, 1444721040);
    println!("arms {} paths {count}", arms.len());
}
