//! Verify the two transpositions across adjacent high owners.
#[allow(dead_code)]
#[path = "../../lib/turns/support.rs"]
mod support;
use std::{
    collections::HashMap,
    fs::File,
    io::{BufRead, BufReader},
};
use support::{Dict, N};
type E = [u16; 6];

const BL: u16 = N as u16;

fn x([a, b, c, d, e, f]: E) -> E {
    [d, e, f, a, b, c]
}
fn lines(dir: &str, p: &str) -> impl Iterator<Item = String> {
    BufReader::new(File::open(format!("{dir}/{p}")).unwrap())
        .lines()
        .map(Result::unwrap)
}
struct Charts {
    d: Dict,
    inv: [u8; 96],
    comp: [[u8; 96]; 96],
}
impl Charts {
    fn new() -> Self {
        let mut d = Dict::new();
        let mut inv = [0; 96];
        let mut comp = [[0; 96]; 96];
        for g in 0..48 {
            for h in 0..48 {
                let q = (0..48)
                    .find(|&j| (0..N).all(|t| d.maps[j][t] == d.maps[g][d.maps[h][t] as usize]))
                    .unwrap();
                for i in 0..2 {
                    for k in 0..2 {
                        comp[g + 48 * i][h + 48 * k] = (q + 48 * (i ^ k)) as u8;
                    }
                }
                if q == 0 {
                    inv[g] = h as u8;
                    inv[g + 48] = (h + 48) as u8;
                }
            }
        }
        d.inv.push(BL);
        d.rev.push(BL);
        for row in &mut d.maps {
            row.push(BL);
        }
        Self { d, inv, comp }
    }
    fn act(&self, [a, b, c, d, e, f]: E, g: u8) -> E {
        let z = if g >= 48 {
            [c, b, a, f, e, d].map(|v| self.d.rev[v as usize])
        } else {
            [a, b, c, d, e, f]
        };
        z.map(|v| self.d.maps[(g % 48) as usize][v as usize])
    }
}
fn record(d: &Charts, data: &[u16], j: usize) -> E {
    let n = data.len() / 2;
    let l = (j + n - 1) % n;
    let r = (j + 1) % n;
    let before = data[2 * l + 1];
    let after = data[2 * j + 1];
    [
        if before == BL { BL } else { data[2 * l] },
        data[2 * j],
        if after == BL { BL } else { data[2 * r] },
        after,
        d.d.inv[data[2 * j] as usize],
        d.d.inv[before as usize],
    ]
}

fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    let d = &args[1];
    let c = Charts::new();
    let mut low = vec![];
    let mut high = vec![];
    for (i, l) in lines(d, "below").chain(lines(d, "high.txt")).enumerate() {
        let v = l
            .split_ascii_whitespace()
            .skip(5)
            .map(|x| x.parse::<u16>().unwrap())
            .collect::<Vec<_>>();
        if i < 104290 {
            for j in 0..v.len() / 2 {
                low.push((i, j, v.len() / 2, record(&c, &v, j)));
            }
        } else {
            high.push(v);
        }
    }
    let mut profiles = HashMap::<[E; 2], Vec<(usize, usize, usize, usize)>>::new();
    let mut observations = std::collections::BTreeSet::new();
    let mut nr = 0;
    for (idx, h, t, dir, rad, g) in [
        (0usize, 102471usize, 1usize, 0usize, 34371usize, 74u8),
        (0, 30506, 1, 0, 34371, 74),
        (0, 14549, 2, 1, 34371, 31),
        (1, 294983, 0, 0, 20866, 35),
    ] {
        let key = 700000000 + idx;
        let n = high[h].len() / 2;
        let hrow = &high[h];
        assert_ne!(hrow[2 * t + 1], BL);
        let edge = record(&c, hrow, (t + dir) % n);
        let other = record(&c, hrow, (t + 1 - dir) % n);
        let (v, b, m, r) = low[rad];
        assert_eq!(x(edge), c.act(r, g));
        let before = (dir == 0) == (g < 48);
        let j = rad - b + (b + if before { m - 1 } else { 1 }) % m;
        let turn = if before { j } else { rad };
        let s = x(other);
        let z = x(c.act(low[j].3, g));
        assert!(observations.insert((h, t, dir, rad, g as usize, -(key as i64))));
        println!(
            "TRADE {key} H{h} t{t} d{dir} L{v} slot{rad}g{g} pays I {turn} mask{}",
            if before { 1 } else { 2 }
        );
        if idx == 0 {
            assert_eq!(turn, 34371);
            assert!(!before);
        } else {
            assert_eq!(turn, 20865);
            assert!(before);
        }
        nr += 1;
        for y in 0..96 {
            let rev = c.inv[y as usize];
            let p = c.act(s, rev);
            let q = c.act(z, rev);
            let a = (1 - dir) ^ usize::from(y >= 48);
            let wanted = if a == 0 { [q, p] } else { [p, q] };
            let gg = c.comp[rev as usize][g as usize];
            profiles
                .entry(wanted)
                .or_default()
                .push((a, j, gg as usize, key));
        }
    }
    for (h, row) in high.iter().enumerate() {
        let n = row.len() / 2;
        for j in 0..n {
            if row[2 * j + 1] == BL {
                continue;
            }
            let u = record(&c, row, j);
            let v = record(&c, row, (j + 1) % n);
            for &(a, s, g, key) in profiles.get(&[u, v]).into_iter().flatten() {
                assert_eq!(x(if a == 0 { u } else { v }), c.act(low[s].3, g as u8));
                observations.insert((h, j, a, s, g, key as i64));
            }
        }
    }
    let mut out = String::new();
    for (h, t, side, s, g, key) in &observations {
        out.push_str(&format!("{h} {t} {side} {s} {g} {key}\n"));
    }
    assert_eq!(out, include_str!("../../certificate/grants/pw24.trade"));
    println!("traded {nr} pay {}", observations.len() - nr);
}
