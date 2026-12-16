//! Recover both declaration lists from the weighted register and the D4 prices.
//! The independent checks in one.sh still read and verify the resulting lists.
mod angular;
#[allow(dead_code)]
#[path = "../checks/register/model.rs"]
mod model;

use model::{Book, Price, D, U};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs::File;
use std::io::{BufWriter, Write};

fn main() {
    let dir = std::env::args().nth(1).expect("work directory");
    let book = Book::new();
    let mut active = HashMap::new();
    let mut tags = HashSet::new();
    // The witness chooses tags at addresses in R_85. Look up the score
    // and words in the fresh enumeration, never in a saved declaration.
    for (id, line) in model::lines(&dir, "activation").enumerate() {
        let (rank, tag) = line.split_once(' ').unwrap();
        let rank = rank.parse::<usize>().unwrap();
        let tag = tag.parse::<i32>().unwrap();
        assert!(tag >= 0 && active.insert(rank, (id as i32, tag)).is_none());
        tags.insert(tag);
    }
    assert_eq!((active.len(), tags.len()), (176942, 14487));
    let mut tagged = BufWriter::new(File::create(format!("{dir}/active")).unwrap());
    angular::expand(&book, &dir, &active);
    let prices = Price::new(&dir, &book, &tags);

    // Index proposed blocks by the declaration's rank in R_95. Neither the
    // order of the price records nor the order of equal scores defines an ID.
    let mut turns = HashMap::new();
    for line in model::lines(&dir, "turns.txt") {
        let mut fields = line.split_ascii_whitespace();
        let rank = fields.next().unwrap().parse::<usize>().unwrap();
        let start = fields.next().unwrap().parse::<usize>().unwrap();
        let prices = fields
            .map(|s| s.parse::<i64>().unwrap())
            .collect::<Vec<_>>();
        assert!(turns.insert(rank, (start, prices)).is_none());
    }
    assert_eq!(turns.len(), 104_290);
    let mut low = std::collections::BTreeMap::new();
    let mut high = BufWriter::new(File::create(format!("{dir}/high.txt")).unwrap());
    let (mut n85, mut n95, mut n125, mut n_high) = (0usize, 0usize, 0usize, 0usize);
    let mut next_id = 0;
    for row in model::lines(&dir, "register") {
        let (s0, words) = model::read(&row);
        let d = (words.len() / 2) as i128;
        let (id, tag) = if s0 < 85 * (D / 1000) * d {
            let entry = active.remove(&n85);
            n85 += 1;
            entry.unwrap_or((-1, -1))
        } else {
            (-1, -1)
        };
        if tag >= 0 {
            assert_eq!(id, next_id);
            next_id += 1;
            writeln!(tagged, "{tag} {row}").unwrap();
        }
        // The fourth header field indexes the filtered register in Appendix C.
        let fee = prices.assess(&book, &words, s0, tag).fee;
        let in95 = s0 < 95 * (D / 1000) * d;
        let in125 = s0 < 125 * (D / 1000) * d;
        if fee < 9_650_000 * U * d {
            assert!(in95);
            let (start, prices) = turns.remove(&n95).expect("missing low price block");
            assert_eq!(prices.len(), words.len());
            let owner = format!("{fee} {tag} {id} {n95} {row}");
            assert!(low.insert(start, (owner, prices)).is_none());
        } else if fee < 39_000_000 * U * d {
            assert!(in125);
            writeln!(high, "{fee} {tag} {id} {n125} {row}").unwrap();
            n_high += 1;
        }
        n95 += usize::from(in95);
        n125 += usize::from(in125);
    }
    assert!(active.is_empty());
    assert_eq!(n85, 3_193_929);
    tagged.flush().unwrap();
    assert_eq!((n95, n125), (4_404_885, 10_441_830));
    assert_eq!((low.len(), n_high), (104_290, 542_030));
    high.flush().unwrap();
    assert!(turns.is_empty());
    let mut below = BufWriter::new(File::create(format!("{dir}/below")).unwrap());
    let mut slots = BufWriter::new(File::create(format!("{dir}/slots.txt")).unwrap());
    let mut cursor = 0;
    for (start, (row, prices)) in low {
        assert_eq!(start, cursor, "gap or overlap in slot addresses");
        writeln!(below, "{row}").unwrap();
        for pair in prices.chunks_exact(2) {
            writeln!(slots, "{} {}", pair[0], pair[1]).unwrap();
            cursor += 1;
        }
    }
    assert_eq!(cursor, 654_907);
    below.flush().unwrap();
    slots.flush().unwrap();
    selection(&dir);
}

// For this certificate the selected class consists exactly of owners
// with equality in the low balance. Use integers in units of Lambda.
fn selection(dir: &str) {
    const SCALE: i128 = 179_625_600_000;
    let mut y = vec![0i128; 654907];
    let mut corrections = model::lines(dir, "closed.txt");
    assert_eq!(corrections.next().unwrap().parse::<i128>().unwrap(), SCALE);
    for row in corrections {
        let mut fields = row.split_ascii_whitespace();
        if fields.next() == Some("y") {
            let i = fields.next().unwrap().parse::<usize>().unwrap();
            let v = fields.next().unwrap().parse::<i128>().unwrap();
            assert!(v != 0 && std::mem::replace(&mut y[i], v) == 0);
        }
    }
    let mut slots = model::lines(dir, "slots.txt");
    let mut selected = BufWriter::new(File::create(format!("{dir}/selected.txt")).unwrap());
    let mut slot_owners = Vec::with_capacity(y.len());
    let mut offset = 0;
    let mut count = 0;
    for (i, row) in model::lines(dir, "below").enumerate() {
        let mut fields = row.split_ascii_whitespace();
        let score = fields.next().unwrap().parse::<i128>().unwrap();
        let words = fields.skip(4).collect::<Vec<_>>();
        let d = words.len() / 2;
        let m = words
            .iter()
            .skip(1)
            .step_by(2)
            .filter(|&&w| w == "1296")
            .count();
        let defect = 12 - (2 * d + m) as i128;
        let mut balance = score * (SCALE / U) + 209000 * defect * SCALE;
        for &correction in &y[offset..offset + d] {
            let row = slots.next().unwrap();
            let default = row
                .split_ascii_whitespace()
                .next()
                .unwrap()
                .parse::<i128>()
                .unwrap();
            balance += default * SCALE + correction;
        }
        offset += d;
        slot_owners.extend(std::iter::repeat_n(i, d));
        assert!(balance >= 0);
        if balance == 0 {
            writeln!(selected, "{i}").unwrap();
            count += 1;
        }
    }
    selected.flush().unwrap();
    assert!(slots.next().is_none());
    assert_eq!((offset, count), (654907, 14004));
    // The support of the donor price vector determines both index lists.
    let mut owners = BTreeSet::new();
    let mut direct = BufWriter::new(File::create(format!("{dir}/active.direct")).unwrap());
    let mut duty = model::lines(dir, "duty.txt");
    assert_eq!(duty.next().unwrap(), "28800000");
    for line in duty {
        let mut fields = line.split_ascii_whitespace();
        if fields.next() != Some("b") {
            continue;
        }
        let j = fields.next().unwrap().parse::<usize>().unwrap();
        let amount = fields.next().unwrap().parse::<i128>().unwrap();
        if j < slot_owners.len() {
            owners.insert(slot_owners[j]);
        } else if (710_000_000..711_000_000).contains(&j) && amount != 0 {
            writeln!(direct, "{}", j - 710_000_000).unwrap();
        }
    }
    direct.flush().unwrap();
    assert_eq!(owners.len(), 877);
    let mut stat = BufWriter::new(File::create(format!("{dir}/statall")).unwrap());
    for i in owners {
        writeln!(stat, "{i}").unwrap();
    }
    stat.flush().unwrap();
}
