// Independent mixed endpoint table. The initial ledger provides the amount
// function at a specified face with four fixed activity bits.
#[allow(dead_code)]
struct Owner {
    tag: i32,
    shift: i64,
    data: Vec<u16>,
}
/* LEDGER */
fn integers<const K: usize>(v: &[u8]) -> [usize; K] {
    std::array::from_fn(|j| u32::from_le_bytes(v[4 * j..4 * j + 4].try_into().unwrap()) as usize)
}
fn main() {
    let dir = std::fs::canonicalize(std::env::args().nth(1).unwrap()).unwrap();
    let old = ledger::Prices::new(dir.to_str().unwrap());
    std::env::set_current_dir(&dir).unwrap();
    let r = Reading::new();
    let selected = r.selected.iter().copied().collect::<HashSet<_>>();
    let hi = file("high.txt")
        .map(|l| numbers(&l)[1] >= 0)
        .collect::<Vec<_>>();
    let mut lo = Vec::new();
    for row in file("below") {
        let v = numbers(&row);
        lo.extend(std::iter::repeat_n(v[1] >= 0, (v.len() - 5) / 2));
    }
    let mut requested = file("mq.select")
        .map(|s| s.parse::<usize>().unwrap())
        .collect::<HashSet<_>>();
    let edge = std::fs::read("wide.edges").unwrap();
    let amounts = std::fs::read("q2expanded.bin").unwrap();
    let mut out = file("mqprice");
    let mut cache = HashMap::<(usize, usize), HashMap<E, u8>>::new();
    let mut count = [0usize; 3];
    for terms in amounts.chunks_exact(20) {
        let [which, base, _, _, _] = integers::<5>(terms);
        if !requested.remove(&which) {
            continue;
        }
        let idx = which / 2;
        let pre = which % 2;
        let [a, b, flags] = integers::<3>(&edge[12 * (idx + 1)..]);
        let g = flags / 8;
        let second = pre ^ usize::from(g < 48);
        let read = |i: usize, side: usize| if side == 0 { r.next[i] } else { r.prev[i] };
        let (l, h) = (read(a, pre), read(b, second));
        assert_ne!(selected.contains(&l), selected.contains(&h));
        for &(u, t) in &[(l, pre), (h, second)] {
            cache.entry((u, t)).or_insert_with(|| {
                let mut profile = HashMap::<E, u8>::new();
                for k in 0..96 {
                    let e = r.view(r.inv[k], exch(r.low[u]));
                    for &(v, j) in r.by_native.get(&e).into_iter().flatten() {
                        let q = r.adjacent(v as usize, j as usize, k)[t];
                        *profile.entry(q).or_default() |= 1 << usize::from(hi[v as usize]);
                    }
                }
                profile
            });
        }
        let mut minima = BTreeMap::new();
        for (&w, &mask) in &cache[&(l, pre)] {
            let y = r.view(r.inv[g], exch(w));
            let Some(&other) = cache[&(h, second)].get(&y) else {
                continue;
            };
            let active = if selected.contains(&l) { w } else { y };
            let near = r.low[l];
            let far = r.view(g, r.low[h]);
            let words = if pre == 1 {
                [exch(near), r.low[a], far, exch(w)]
            } else {
                [exch(r.low[a]), near, w, exch(far)]
            };
            for i in [0, 1] {
                for j in [0, 1] {
                    if mask & (1 << i) == 0 || other & (1 << j) == 0 {
                        continue;
                    }
                    let status = if pre == 1 {
                        [lo[a], lo[b], j == 1, i == 1]
                    } else {
                        [lo[a], i == 1, j == 1, lo[b]]
                    };
                    let raw = old.amount(words, status);
                    let q = (raw / 2395008).min(1_000_000_000);
                    let z = minima.entry(active).or_insert(i64::MAX);
                    *z = (*z).min(q);
                    count[1] += 1;
                }
            }
        }
        assert_eq!(minima.values().copied().min().unwrap(), base as i64);
        count[0] += 1;
        for (e, v) in minima {
            let line = numbers(&out.next().unwrap());
            assert_eq!(
                (line[0] as usize, plain(&line[1..7]), line[7]),
                (which, e, v)
            );
            count[2] += 1;
        }
    }
    assert!(requested.is_empty() && out.next().is_none());
    println!("Selected arms, allowed activity combinations, prices {count:?}");
    println!("PASS");
}
