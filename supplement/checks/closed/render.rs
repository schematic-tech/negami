//! Emit dense views of the sparse closed prices and the 14004-owner contact mask.
use std::{
    env,
    fs::{self, File},
    io::{BufRead, BufReader, BufWriter, Write},
};
fn lines(path: &str) -> impl Iterator<Item = String> {
    BufReader::new(File::open(path).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn main() {
    env::set_current_dir(env::args().nth(1).unwrap()).unwrap();
    let mut y = vec![0i128; 654907];
    let mut p = vec![0i128; 28997079];
    let mut low = lines("closed.txt");
    assert_eq!(low.next().unwrap(), "179625600000");
    for s in low {
        let mut t = s.split_ascii_whitespace();
        let c = t.next().unwrap();
        let i = t.next().unwrap().parse::<usize>().unwrap();
        let n = t.next().unwrap().parse::<i128>().unwrap();
        assert!(n != 0 && t.next().is_none());
        let target = match c {
            "y" => &mut y[i],
            "p" => &mut p[i],
            _ => panic!(),
        };
        assert_eq!(std::mem::replace(target, n), 0);
    }
    assert_eq!(p[0], 0);
    for (name, values) in [("prices.Y", y), ("prices.P", p)] {
        let mut f = BufWriter::new(File::create(name).unwrap());
        for value in values {
            f.write_all(&value.to_le_bytes()).unwrap();
        }
        f.flush().unwrap();
    }
    let mut chosen = vec![false; 104290];
    for s in lines("selected.txt") {
        let id = s.parse::<usize>().unwrap();
        assert!(!std::mem::replace(&mut chosen[id], true));
    }
    assert_eq!(chosen.iter().filter(|&&t| t).count(), 14004);
    let mut slots = Vec::new();
    for (i, s) in lines("below").enumerate() {
        let n = s.split_ascii_whitespace().count() - 5;
        assert!(n % 2 == 0 && (4..=24).contains(&(n / 2)));
        slots.extend(std::iter::repeat_n(chosen[i], n / 2));
    }
    assert_eq!(slots.len(), 654907);
    assert_eq!(slots.iter().filter(|&&t| t).count(), 87243);
    let edges = fs::read("wide.edges").unwrap();
    let sides = fs::read("wide.sides").unwrap();
    let num = |slice: &[u8]| u32::from_le_bytes(slice.try_into().unwrap()) as usize;
    assert_eq!(num(&edges[8..12]), 28997079);
    assert_eq!(edges.len(), 12 * (1 + 28997079));
    assert_eq!(sides.len(), 16 * 28997079);
    let mut mask = vec![0u8; 28997079];
    for (k, row) in edges[12..].chunks_exact(12).enumerate().skip(1) {
        if i64::from_le_bytes(sides[16 * k..16 * k + 8].try_into().unwrap()) != i64::MAX {
            mask[k] = u8::from(slots[num(&row[..4])] && slots[num(&row[4..8])]);
        }
    }
    assert_eq!(mask.iter().filter(|&&v| v != 0).count(), 1159587);
    fs::write("selected.mask", mask).unwrap();
}
