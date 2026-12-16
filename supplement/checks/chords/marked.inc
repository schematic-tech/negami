pub fn compute() {
    use std::io::{BufWriter, Write};
    let d = std::env::args().nth(1).unwrap();
    let dir = d.as_str();
    let m = &Map::new();
    let q = &Terms::read(
        m,
        "supplement/certificate/initial/prices.txt",
        &format!("{dir}/initial.txt"),
    );
    let path = &Path::build(m, q);
    let f = &Offers::read(m, dir);
    let (left, right, _, low) = load(dir, m);
    let mut price = Rooms {
        m,
        q,
        path,
        f,
        base: HashMap::new(),
        r: HashMap::new(),
    };
    let atlas = super::Atlas::new(dir);
    let mut parts = levels(dir);
    for row in getrows(&format!("{dir}/updates.txt")) {
        if !row.starts_with("Q ") {
            continue;
        }
        let (j, v) = row[2..].split_once(' ').unwrap();
        let x = parts[&v.parse::<usize>().unwrap()];
        assert!(
            parts
                .insert(20000000 + j.parse::<usize>().unwrap(), x)
                .is_none()
        );
    }
    let words = |name: &str| {
        std::fs::read(format!("{dir}/{name}"))
            .unwrap()
            .chunks_exact(4)
            .map(|s| u32::from_le_bytes(s.try_into().unwrap()))
            .collect::<Vec<_>>()
    };
    let raw = words("wide.edges");
    assert_eq!(&raw[..3], &[104290, 654907, 28997079]);
    let all = words("q2expanded.bin");
    let mut fees = vec![0i32; 2 * 28997079];
    for v in all.chunks_exact(5) {
        fees[v[0] as usize] = v[1] as i32;
    }
    drop(all);
    let mut output = BufWriter::new(File::create(format!("{dir}/extra.bin")).unwrap());
    let mut counts = [0usize; 7];
    let mut peak = 0;
    visit(dir, |n, [letter, k, p, s, mask, ls, rs]| {
        if letter != i32::from(b'P') || mask != 0 || atlas.slots[p as K].e[2] != BL {
            return;
        }
        counts[0] += 1;
        let k = k as usize;
        let data = &raw[3 + 3 * k..6 + 3 * k];
        let i = data[0] as K;
        let j = data[1] as K;
        let g = data[2] as K / 8;
        let before = i != p as usize;
        let other = j != s as usize;
        let base = fees[2 * k + usize::from(before)];
        if base == 0 {
            counts[1] += 1;
            return;
        }
        let target = if before {
            atlas.slots[i].prev
        } else {
            atlas.slots[i].next
        } as K;
        let far = if other {
            atlas.slots[j].prev
        } else {
            atlas.slots[j].next
        } as K;
        let (u, v, t, a, b) = if !before {
            let ([e, _, w], hot) = low[i];
            let ([_, l, r], z) = low[j];
            (
                ex(e),
                w,
                ex(relabel(m, if g < 48 { l } else { r }, g)),
                hot,
                z,
            )
        } else {
            let ([e, w, _], hot) = low[i];
            let ([_, l, r], z) = low[j];
            (e, relabel(m, if g < 48 { r } else { l }, g), ex(w), z, hot)
        };
        let mut first = None;
        let mut last = None;
        for id in [ls, rs] {
            if id == 0 {
                continue;
            }
            let &(slot, sign, z) = parts.get(&(id.unsigned_abs() as usize - 1)).unwrap();
            assert_eq!(id > 0, sign);
            if z == [BL; 6] {
                continue;
            }
            if slot == target && sign == before {
                first = Some(if before { ex(z) } else { z });
            }
            if slot == far && sign == other {
                let image = relabel(m, z, g);
                last = Some(if before { image } else { ex(image) });
            }
        }
        if let (Some(x), Some(y)) = (first, last) {
            if x != y {
                counts[2] += 1;
                return;
            }
        }
        let Some(edge) = first.or(last) else {
            counts[3] += 1;
            return;
        };
        let x = left
            .get(&ex(v))
            .and_then(|p| p.iter().find(|t| t.0 == edge))
            .map(|p| p.1);
        let y = right
            .get(&t)
            .and_then(|p| p.iter().find(|r| r.0 == edge))
            .map(|p| p.1);
        let mut best = i32::MAX;
        if let (Some(x), Some(y)) = (x, y) {
            for w in 0..2 {
                for z in 0..2 {
                    if (x >> w) & 1 == 0 || (y >> z) & 1 == 0 {
                        continue;
                    }
                    let worth = price.price([u, v, edge, t], [u8::from(a), w, z, u8::from(b)]);
                    assert!(worth >= 0);
                    best = best.min((worth / UNIT).min(1_000_000_000) as i32);
                }
            }
        }
        if best == i32::MAX {
            counts[4] += 1;
            return;
        }
        let value = best - base;
        assert!(value >= 0);
        counts[5] += 1;
        if value > 0 {
            peak = peak.max(value);
            counts[6] += 1;
            output.write_all(&(n as u32).to_le_bytes()).unwrap();
            output.write_all(&value.to_le_bytes()).unwrap();
        }
        if price.r.len() > 8_000_000 {
            price.r.clear();
        }
    });
    output.flush().unwrap();
    println!("HH square classifications {counts:?} maximum increase {peak}");
}
