//! Recover the D4 price keys after the initial search, before scoring D4.
//! Slot addresses are in the order of the tagged R_85 list. The chart is
//! applied to the entire neighbourhood, including both adjacent turns.
use super::model::{self, x, Book, D, E};
use std::collections::HashMap;
use std::fs::File;
use std::io::{BufWriter, Write};

struct Slot {
    tag: i32,
    around: [E; 5],
}
struct Frame {
    tag: i32,
    prev: E,
    at: E,
    next: E,
    far: E,
}
fn frame(book: &Book, slots: &[Slot], key: i64) -> Frame {
    let code = usize::try_from(key).unwrap();
    let slot = &slots[code / 96];
    let g = code % 96;
    let mut r = slot.around;
    if g >= 48 {
        r.reverse();
    }
    let [_, prev, at, next, far] = r.map(|e| {
        let a = if g >= 48 { book.mirror(e) } else { e };
        a.map(|w| book.signed[g % 48][w as usize])
    });
    Frame {
        tag: slot.tag,
        prev,
        at,
        next,
        far,
    }
}

fn fields<const N: usize>(dir: &str, name: &str) -> impl Iterator<Item = [i64; N]> {
    model::lines(dir, name).map(|row| {
        let mut items = row.split_ascii_whitespace();
        let v = std::array::from_fn(|_| items.next().unwrap().parse().unwrap());
        assert!(items.next().is_none());
        v
    })
}
fn records(out: &mut impl Write, rows: &[E]) {
    for r in rows {
        for w in r {
            write!(out, " {w}").unwrap();
        }
    }
    writeln!(out).unwrap();
}
fn render(book: &Book, slots: &[Slot], dir: &str) {
    let mut angles = BufWriter::new(File::create(format!("{dir}/angles")).unwrap());
    for [price, key] in fields(dir, "turns") {
        let f = frame(book, slots, key);
        write!(angles, "H {price} {}", f.tag).unwrap();
        records(&mut angles, &[f.prev, x(f.at), f.next, f.far]);
    }
    // A Y step has two shared words. Exchange determines the other
    // dependent positions, including the missing-word sentinel.
    for [price, a, b, c, d, e, f, g] in fields(dir, "steps") {
        let [a, b, c, d, e, f, g] = [a, b, c, d, e, f, g].map(|v| u16::try_from(v).unwrap());
        let inv = |w: u16| book.inv[w as usize];
        let u = [a, b, c, d, inv(b), e];
        let v = [inv(b), e, f, g, inv(e), inv(a)];
        write!(angles, "Y {price}").unwrap();
        records(&mut angles, &[u, v]);
    }
    angles.flush().unwrap();
    let mut skew = BufWriter::new(File::create(format!("{dir}/skew")).unwrap());
    for [price, left, right] in fields(dir, "joins") {
        let l = frame(book, slots, left);
        let r = frame(book, slots, right);
        assert_eq!(x(l.at), r.at);
        write!(skew, "P {price} {} {}", l.tag, r.tag).unwrap();
        records(&mut skew, &[r.at, l.next, x(r.prev), l.prev, r.next]);
    }
    skew.flush().unwrap();
}

pub fn expand(book: &Book, dir: &str, active: &HashMap<usize, (i32, i32)>) {
    let mut slots = Vec::new();
    let mut rank = 0;
    let mut emitted = 0;
    for line in model::lines(dir, "register") {
        let (s0, words) = model::read(&line);
        let d = words.len() / 2;
        if s0 >= 85 * (D / 1000) * d as i128 {
            continue;
        }
        let chosen = active.get(&rank);
        rank += 1;
        if let Some(&(id, tag)) = chosen {
            assert_eq!(emitted, id as usize);
            let ring: Vec<_> = (0..d).map(|i| book.record(&words, i)).collect();
            for i in 0..d {
                let around = std::array::from_fn(|k| ring[(i + d + k - 2) % d]);
                slots.push(Slot { tag, around });
            }
            emitted += 1;
            if emitted == active.len() {
                break;
            }
        }
    }
    assert_eq!((emitted, slots.len()), (176_942, 1_100_695));
    render(book, &slots, dir);
}
