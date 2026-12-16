// Marked donor increments and the test for a low opposite corner.
// First argument holds the shared inputs and q139.{allow,he,hh}.
use std::io::{BufWriter, Write};
fn q1floor(x: i64) -> i64 {
    547 + (x.max(0) + 1) / 2
}
fn main() {
    let a = Nat::make();
    let c = Charts::new();
    let n = a.who.len();
    let mut low = vec![];
    for row in input("below") {
        let w = row[5..].iter().map(|&u| u as u16).collect::<Vec<_>>();
        for i in 0..w.len() / 2 {
            low.push(record(&c, &w, i));
        }
    }
    let chosen = input("q139.allow")
        .map(|v| v[0] as usize)
        .collect::<HashSet<_>>();
    let mut hazard = HashSet::new();
    for (h, row) in input("high.txt").enumerate() {
        if !chosen.contains(&h) {
            continue;
        }
        let w = row[5..].iter().map(|&u| u as u16).collect::<Vec<_>>();
        for i in 0..w.len() / 2 {
            let e = record(&c, &w, i);
            if e[0] == BL || e[2] == BL {
                hazard.insert(c.frames(x(e)).0);
            }
        }
    }
    let affected = low
        .iter()
        .map(|&e| (e[0] == BL || e[2] == BL) && hazard.contains(&c.frames(e).0))
        .collect::<Vec<_>>();
    println!(
        "Restricted owners {} classes {} slots {}",
        chosen.len(),
        hazard.len(),
        affected.iter().filter(|&&q| q).count()
    );
    let he = bytes("q139.he");
    let hh = bytes("q139.hh");
    let se = bytes("wide.edges");
    let data = bytes("q2expanded.bin");
    assert_eq!(hh.len() * 5, data.len() * 2);
    assert_eq!(he.len(), 8 * n);
    let slots = input("slots.txt").map(|v| v[0]).collect::<Vec<_>>();
    let price = input("pairs.txt")
        .map(|v| ([v[0] as u32, v[1] as u32, v[2] as u32], v[3]))
        .collect::<HashMap<_, _>>();
    let mut basic = vec![0; 2 * n];
    let mut opp = HashSet::new();
    for (i, &marked) in a.q.iter().enumerate() {
        if !marked {
            continue;
        }
        let j = a.next[i];
        let min = (q1floor(slots[i]) - 2060000).max(0);
        basic[2 * i + 1] = min;
        basic[2 * j] = min;
        for g in 0..96 {
            let mut e = [j, i].map(|u| c.act(x(low[u]), g));
            if g >= 48 {
                e.swap(0, 1);
            }
            opp.insert(e);
        }
    }
    let mut need = basic.clone();
    let mut pair = vec![false; 2 * n];
    let endpoint = |raw: usize| {
        let k = raw / 2;
        let bit = raw % 2;
        let [u, v, h] = row::<3>(&se[12 * (1 + k)..]).map(|t| t as usize);
        let g = h / 8;
        let side = [bit, bit ^ usize::from(g < 48)];
        let [i, j] = std::array::from_fn(|l| {
            let pos = [u, v][l];
            if side[l] == 0 { pos } else { a.prev[pos] }
        });
        assert!(a.q[i] && a.q[j] && h & (2 >> bit) != 0);
        let idx: [usize; 2] = std::array::from_fn(|l| {
            let pos = [i, j][l];
            if side[l] == 0 {
                2 * a.next[pos]
            } else {
                2 * pos + 1
            }
        });
        let p = price
            .get(&[u as u32, v as u32, g as u32])
            .copied()
            .unwrap_or(0);
        let y = (slots[i] + slots[j] + if bit == 0 { p } else { -p }).max(0);
        (idx, y, q1floor(y).min(9100000), h & 4 != 0)
    };
    for r in data.chunks_exact(20) {
        let (k, _, q, _) = endpoint(row::<1>(r)[0] as usize);
        for t in k {
            pair[t] = true;
            need[t] = need[t].max(q);
        }
    }
    let hcost = |k: usize| need[k].min(row::<1>(&he[4 * k..])[0] as i64);
    let mut out = BufWriter::new(File::create(path("q139.bin")).unwrap());
    let mut cases = 0;
    for (r, donor) in data.chunks_exact(20).zip(hh.chunks_exact(8)) {
        let raw = row::<1>(r)[0];
        let (k, y, q, self_edge) = endpoint(raw as usize);
        let mut h = row::<2>(donor).map(i64::from);
        // On a fixed reflected reversal the two low endpoints put
        // their high requests in the same donor column. Pool both
        // columns whenever the two radial sides agree, including
        // nonfixed readings for which pooling only weakens the bound.
        if k[0] == k[1] {
            h = [h[0].min(h[1]); 2];
        }
        let mut extra = false;
        for t in 0..2 {
            let s = k[t];
            h[t] = h[t].min(need[s]);
            assert!(h[t] >= q);
            if self_edge {
                let budget = if affected[s / 2] { basic[s] } else { need[s] };
                extra |= budget > h[t];
                h[t] = h[t].max(budget);
            }
        }
        cases += usize::from(extra);
        let sum = h[0] + h[1] - 547 - y;
        assert!(sum >= 0);
        for v in [raw as i64, sum, hcost(k[1]), hcost(k[0])] {
            out.write_all(&i32::try_from(v).unwrap().to_le_bytes())
                .unwrap();
        }
    }
    out.flush().unwrap();
    println!("Pairs {} self-contact changes {cases}", data.len() / 20);
    let data = bytes("q1exact.bin");
    let mut count = 0;
    let mut out = BufWriter::new(File::create(path("q145.bin")).unwrap());
    for r in data.chunks_exact(32) {
        let i = row::<1>(r)[0] as usize;
        let j = a.next[i];
        assert!(a.q[i]);
        let amt = row::<1>(&r[28..])[0];
        let e = [word::<6>(&r[4..]), word::<6>(&r[16..])];
        let mut v = 0i64;
        if opp.contains(&e) {
            count += 1;
        } else {
            v = amt as i64 - slots[i].max(0);
            for s in [2 * i + 1, 2 * j] {
                let floor = q1floor(slots[i]);
                v += if pair[s] {
                    floor.max(2060000 + hcost(s))
                } else {
                    floor
                };
            }
        }
        assert!(v >= 0);
        out.write_all(&i32::try_from(v).unwrap().to_le_bytes())
            .unwrap();
    }
    out.flush().unwrap();
    println!(
        "Opposite pairs {} marks {} matches {}",
        opp.len(),
        data.len() / 32,
        count
    );
}
