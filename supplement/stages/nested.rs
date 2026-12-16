//! Recompute strict membership directly from the restored S0 and degree.
//! Compare both emitted subsequences line by line, including score and order.
use std::{
    env,
    fs::File,
    io::{BufRead, BufReader},
};

const D0: i128 = 199_584_000_000_000;
const CUTOFFS: [i128; 4] = [85, 95, 125, 140];

fn verify(
    mut register: impl BufRead,
    mut low: impl BufRead,
    mut wider: impl BufRead,
) -> (usize, [usize; 4]) {
    let mut counts = [0; 4];
    let mut n = 0;
    let mut line = String::new();
    let mut copy = String::new();
    loop {
        line.clear();
        if register.read_line(&mut line).unwrap() == 0 {
            break;
        }
        n += 1;
        let (raw, words) = line.split_once(' ').unwrap();
        let s0: i128 = raw.parse().unwrap();
        let len = words.split_ascii_whitespace().count();
        assert!((8..=48).contains(&len) && len % 2 == 0, "row {n}");
        let d = (len / 2) as i128;
        let take = CUTOFFS.map(|r| 1000 * s0 < D0 * d * r);
        for (sum, included) in counts.iter_mut().zip(take) {
            *sum += usize::from(included);
        }
        if take[0] {
            copy.clear();
            low.read_line(&mut copy).unwrap();
            assert_eq!(copy, line, "strict85 mismatch at register row {n}");
        }
        if take[3] {
            copy.clear();
            wider.read_line(&mut copy).unwrap();
            assert_eq!(copy, line, "strict mismatch at register row {n}");
        }
    }
    assert!(low.fill_buf().unwrap().is_empty(), "extra strict85 input");
    assert!(wider.fill_buf().unwrap().is_empty(), "extra strict input");
    (n, counts)
}

fn main() {
    let mut args = env::args_os().skip(1);
    let mut next = || BufReader::new(File::open(args.next().unwrap()).unwrap());
    let (n, counts) = verify(next(), next(), next());
    assert!(args.next().is_none());
    assert_eq!(n, 15_655_409);
    assert_eq!(counts, [3_193_929, 4_404_885, 10_441_830, 15_578_986]);
    println!("Strict cutoffs {CUTOFFS:?} on {n} rows give {counts:?}");
}
