//! Synthetic level addresses on triangles with one selected and one other low.
#![allow(dead_code)]
include!("../lib/geometry.rs");
use std::io::{BufWriter, Write};
fn main() {
    let n = Nat::make();
    let c = Charts::new();
    let low: Vec<_> = input("below").flat_map(|r| records(&c, &r)).collect();
    let mut selected = vec![false; low.len()];
    for &u in &n.selected {
        selected[u] = true;
    }
    let sides = bytes("wide.sides");
    let edges = bytes("wide.edges");
    let high = bytes("minhighfull.bin");
    assert_eq!(high.len(), sides.len());
    let mut seen = HashSet::new();
    let mut visited = 0;
    let mut out = BufWriter::new(File::create(path("synthetic.txt")).unwrap());
    for (k, raw) in edges.chunks_exact(12).skip(1).enumerate().skip(1) {
        let [i, j, bits] = row::<3>(raw).map(|z| usize::try_from(z).unwrap());
        if selected[i] == selected[j] || sides[16 * k..16 * k + 8] == i64::MAX.to_le_bytes() {
            continue;
        }
        let g = bits / 8;
        for t in [0, 1] {
            if bits & (2 >> t) != 0
                || high[16 * k + 8 * t..16 * k + 8 * t + 8] == (1i64 << 59).to_le_bytes()
            {
                continue;
            }
            let b = t ^ usize::from(g < 48);
            let u = if t == 1 { n.prev[i] } else { n.next[i] };
            let v = if b == 1 { n.prev[j] } else { n.next[j] };
            let (slot, side, e) = if selected[u] {
                (u, t, c.act(x(low[v]), g as u8))
            } else {
                (v, b, c.act(x(low[u]), c.inv[g]))
            };
            visited += 1;
            let id = 2_000_000 + seen.len();
            if seen.insert((slot, side, e)) {
                writeln!(out, "{id} {slot} {side} {e:?}").unwrap();
            }
        }
    }
    assert_eq!((visited, seen.len()), (6_404_592, 563_803));
    out.flush().unwrap();
    println!("Synthetic levels: {visited} sides, {} classes", seen.len());
}
