//! Verify the side and slot coordinates of the marked requests in obs.bin.
use std::{env, fs, path::PathBuf};
fn u(x: &[u8]) -> usize {
    u32::from_le_bytes(x[..4].try_into().unwrap()) as usize
}
fn main() {
    let d = PathBuf::from(env::args().nth(1).unwrap());
    let mut prev = Vec::new();
    let mut mark = Vec::new();
    for line in fs::read_to_string(d.join("wide.rows")).unwrap().lines() {
        let a: Vec<_> = line.split_ascii_whitespace().skip(5).collect();
        assert_eq!(a.len() % 2, 0);
        let n = a.len() / 2;
        let start = prev.len();
        for j in 0..n {
            prev.push(start + (n + j - 1) % n);
            mark.push(a[2 * j + 1] == "1296");
        }
    }
    assert_eq!(prev.len(), 654907);
    let contacts = fs::read(d.join("wide.edges")).unwrap();
    let obs = fs::read(d.join("obs.bin")).unwrap();
    assert_eq!(obs.len(), 5_552_512 * 28);
    let mut checked = 0;
    for r in obs.chunks_exact(28) {
        if u(r) != b'P' as usize || u(&r[16..]) != 0 {
            continue;
        }
        let p = u(&r[8..]);
        if !mark[p] {
            continue;
        }
        let k = u(&r[4..]);
        let s = u(&r[12..]);
        let e = &contacts[(k + 1) * 12..];
        let i = u(e);
        let j = u(&e[4..]);
        let h = u(&e[8..]);
        let before = i != p;
        let other = before ^ (h / 8 < 48);
        assert_eq!(p, if before { prev[i] } else { i });
        assert_eq!(s, if other { prev[j] } else { j });
        assert!(mark[s]);
        checked += 1;
    }
    assert_eq!(checked, 1285490);
    println!("Marked HH contact side coordinates checked {checked}");
}
