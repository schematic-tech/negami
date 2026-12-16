use std::io::{BufWriter, Write};
fn fitset(c: &Group, path: &str) -> HashSet<[u16; 4]> {
    let mut raw = HashSet::with_capacity(25_300_000);
    for n in [3, 4] {
        for l in lines(&format!("{path}/fit{n}.tsv")) {
            let a = row(&l);
            let x: Vec<u16> = a.into_iter().map(|j| j as u16).collect();
            for g in 0..96 {
                let f = |i: usize| c.layer[g][x[if g >= 48 { n - i - 1 } else { i }] as usize];
                if n == 3 {
                    raw.insert([B, f(0), f(1), f(2)]);
                    raw.insert([f(0), f(1), f(2), B]);
                } else {
                    raw.insert([f(0), f(1), f(2), f(3)]);
                }
            }
        }
    }
    assert_eq!(raw.len(), 2 * 1_200_816 + 22_711_152);
    raw
}
#[inline]
fn fits(raw: &HashSet<[u16; 4]>, triple: [Rec; 3]) -> bool {
    for k in 0..3 {
        let [_, _, _, a, b, c] = triple[k];
        let x = triple[(k + 1) % 3][2];
        assert!(b != B && c != B);
        if (a != B || x != B) && !raw.contains(&[a, b, c, x]) {
            return false;
        }
    }
    true
}
fn domain(d: &Data, arg: &Paths) {
    let fl = fitset(&d.c, &arg.windows);
    let mut slots = d.l.clone();
    for v in &d.h {
        slots.push(Slot {
            pre: v.pre + L,
            nex: v.nex + L,
            ..*v
        });
    }
    let mut query = HashMap::<Rec, Vec<u32>>::new();
    for (j, v) in slots.iter().enumerate() {
        query.entry(v.r).or_default().push(j as u32);
    }
    let ed = fs::read("wide.edges").unwrap();
    let sc = fs::read("wide.sides").unwrap();
    let mut base = vec![0; L + 1];
    for i in 1..NE {
        base[u32at(&ed, 3 * (i + 1)) as usize + 1] += 1;
    }
    base[0] = 1;
    for i in 1..=L {
        base[i] += base[i - 1];
    }
    let results = std::thread::scope(|scope| {
        let mut handles = vec![];
        for lane in 0..arg.lanes() {
            let (fl, slots, query, ed, sc, base) = (&fl, &slots, &query, &ed, &sc, &base);
            handles.push(scope.spawn(move || {
                let mut out = BufWriter::new(
                    fs::File::create(format!("{}/expected-{lane}.bin", arg.work)).unwrap(),
                );
                let mut tick = [0u64; 8];
                let mut buf = vec![];
                let mut labels = vec![];
                for u in L * lane / arg.lanes()..L * (lane + 1) / arg.lanes() {
                    let l = d.l[u];
                    buf.clear();
                    for g in 0..96 {
                        let target = d.c.act(d.c.inv[g], exchange(l.r));
                        let Some(list) = query.get(&target) else {
                            continue;
                        };
                        for &n in list {
                            let j = n as usize;
                            let v = slots[j];
                            if (u, g) > (j, d.c.inv[g]) {
                                continue;
                            }
                            let high = j >= L;
                            tick[high as usize] += 1;
                            let left = d.c.act(g, slots[if g < 48 { v.pre } else { v.nex }].r);
                            let right = d.c.act(g, slots[if g < 48 { v.nex } else { v.pre }].r);
                            let yes = (l.marked
                                || fits(fl, [exchange(l.r), d.l[l.nex].r, exchange(left)]))
                                && (d.l[l.pre].marked
                                    || fits(fl, [l.r, right, exchange(d.l[l.pre].r)]));
                            if yes {
                                tick[2 + high as usize] += 1;
                                tick[4 + high as usize + (g / 48) * 2] += 1;
                            }
                            buf.push((n * 128 + g as u32, yes));
                        }
                    }
                    buf.sort_unstable();
                    labels.clear();
                    let mut id = base[u];
                    for &(key, yes) in &buf {
                        let j = key >> 7;
                        let g = key & 127;
                        if j < L as u32 {
                            assert!(id < base[u + 1]);
                            assert_eq!(
                                (j, g),
                                (u32at(ed, 3 * (id + 1) + 1), u32at(ed, 3 * (id + 1) + 2) / 8)
                            );
                            assert_eq!(yes, i64at(sc, 2 * id) != I::MAX);
                            id += 1;
                        } else if yes {
                            labels.push(key);
                        }
                    }
                    assert_eq!(id, base[u + 1]);
                    out.write_all(&(labels.len() as u32).to_le_bytes()).unwrap();
                    for v in &labels {
                        out.write_all(&v.to_le_bytes()).unwrap();
                    }
                }
                out.flush().unwrap();
                tick
            }));
        }
        let mut total = [0; 8];
        for h in handles {
            let v = h.join().unwrap();
            for i in 0..8 {
                total[i] += v[i];
            }
        }
        total
    });
    println!("domain raw LL/LH, eligible LL/LH, direct LL/LH, reflected LL/LH {results:?}");
    assert_eq!(
        &results[..4],
        &[28_997_078, 201_925_326, 19_354_374, 135_987_212]
    );
}
