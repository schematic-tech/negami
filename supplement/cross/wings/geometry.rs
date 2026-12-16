type R = [usize; 6];
const B: Id = 1296;
const NIL: R = [B; 6];
fn vecnums(s: &str) -> Vec<usize> {
    s.split(|c: char| !c.is_ascii_digit())
        .filter(|v| !v.is_empty())
        .map(|v| v.parse().unwrap())
        .collect()
}
struct Data {
    map: Vec<Vec<Id>>,
    star: Vec<Id>,
    inv: [Id; 96],
    prod: [[Id; 96]; 96],
    words: Vec<Vec<(Id, Id)>>,
    row: Vec<Id>,
    facing: Vec<R>,
}
impl Data {
    fn read(a: &Model) -> Self {
        let mut words = vec![];
        let mut declared = vec![];
        for l in
            include_str!("../../generated/dictionary.tsv").lines()
        {
            let (p, s) = l.split_once('[').unwrap();
            let nums = vecnums(p);
            assert_eq!(nums[0], words.len());
            declared.push(nums[1]);
            let v = vecnums(s.split(']').next().unwrap());
            let seq = v.chunks_exact(2).map(|p| (p[0], p[1])).collect::<Vec<_>>();
            words.push(seq);
        }
        assert_eq!(words.len(), B);
        let dictid = words
            .iter()
            .enumerate()
            .map(|(i, w)| (w.clone(), i))
            .collect::<Map<_, _>>();
        assert_eq!(dictid.len(), B);
        let mut star = vec![];
        for w in &words {
            star.push(dictid[&w.iter().rev().map(|&(x, y)| (y, x)).collect::<Vec<_>>()]);
        }
        assert_eq!(declared, star);
        star.push(B);
        let mut charts = vec![];
        for x in 0..6 {
            for y in 0..6 {
                for z in 0..6 {
                    if (x / 2 != y / 2) && (x / 2 != z / 2) && (y / 2 != z / 2) {
                        charts.push([x, x ^ 1, y, y ^ 1, z, z ^ 1]);
                    }
                }
            }
        }
        let mut map = vec![];
        for f in 0..96 {
            let m = charts[f % 48];
            let mut words2 = vec![];
            for w in &words {
                let mut b = w.iter().map(|&(x, y)| (m[x], m[y])).collect::<Vec<_>>();
                if f >= 48 {
                    b.reverse();
                }
                words2.push(dictid[&b]);
            }
            words2.push(B);
            map.push(words2);
        }
        let prod: [[Id; 96]; 96] = std::array::from_fn(|i| {
            std::array::from_fn(|j| {
                let perm = charts[j % 48].map(|x| charts[i % 48][x]);
                charts.binary_search(&perm).unwrap() + 48 * ((i / 48) ^ (j / 48))
            })
        });
        let inv = std::array::from_fn(|i| prod[i].iter().position(|&j| j == 0).unwrap());
        let mut row = vec![];
        let mut t = vec![];
        let mut y = vec![];
        for (r, v) in rows("wide.rows").enumerate() {
            for pair in v[5..].chunks_exact(2) {
                row.push(r);
                t.push(pair[0] as usize);
                y.push(pair[1] as usize);
            }
        }
        let mut facing = vec![];
        for i in 0..row.len() {
            let l = a.prev[i];
            let h = a.next[i];
            facing.push([
                y[i],
                star[t[i]],
                star[y[l]],
                if y[l] == B { B } else { t[l] },
                t[i],
                if y[i] == B { B } else { t[h] },
            ]);
        }
        Self {
            map,
            star,
            words,
            prod,
            inv,
            row,
            facing,
        }
    }
    fn relabel(&self, g: usize, r: R) -> R {
        std::array::from_fn(|i| self.map[g][r[if g >= 48 { (i / 3) * 3 + 2 - i % 3 } else { i }]])
    }
    fn relative_chart(&self, id: Addr, a: &Model) -> usize {
        if id[2] == 0 {
            return a.raw(id[1] / 2)[2] / 8;
        }
        let [g, h] = [id[1], id[2]].map(|p| {
            let e = a.raw(p / 2);
            let z = e[2] / 8;
            if p & 1 != 0 { self.inv[z] } else { z }
        });
        self.prod[self.inv[g]][h]
    }
    fn repeated(&self, records: &[R]) -> bool {
        let mut table = [B; 36];
        for e in records {
            for &k in &e[..3] {
                if k == B {
                    continue;
                }
                for &(x, y) in &self.words[k] {
                    let idx = x * 6 + y;
                    if table[idx] != B && table[idx] != k {
                        return true;
                    }
                    table[idx] = k;
                }
            }
        }
        false
    }
}
// Direct necessary conditions for a sequence of consecutive slot words.
// A period shorter than the input is a complete circuit, of length >= 4.
// Otherwise the words occupy distinct slots. Return zero if some possible
// period survives. Reasons 1..4 correspond to crossing, order, interior
// width and internal-edge contradictions.
fn reject_reason(data: &Data, seq: &[Id]) -> usize {
    assert!((2..=6).contains(&seq.len()));
    let mut best = 0;
    for period in 4.min(seq.len())..=seq.len() {
        if seq[period..] != seq[..seq.len() - period] {
            continue;
        }
        let mut seen = [false; 36];
        let mut dup = false;
        let mut list = vec![];
        let mut width = vec![];
        for &w in &seq[..period] {
            for &(x, y) in &data.words[w] {
                if seen[6 * x + y] {
                    dup = true;
                }
                seen[6 * x + y] = true;
                if list.last().copied() != Some(x) {
                    list.push(x);
                    width.push(0);
                }
                *width.last_mut().unwrap() += 1;
            }
        }
        let n = list.len();
        let full = period < seq.len();
        let reason = if dup {
            1
        } else if n > 7
            || ((1..n).any(|p| list[..p].contains(&list[p]) && !(p == 6 && list[p] == list[0])))
            || full && n < 6
        {
            2
        } else if (1..n.saturating_sub(1)).any(|p| width[p] < 2) {
            3
        } else {
            let mut possible = false;
            // Rotate the unknown six-leaf order to start with list[0].
            // Bit p places an internal edge after its p-th leaf. Only
            // enforce endpoint restrictions where both leaves are seen.
            for mask in 0..64 {
                let mut ok = true;
                for p in 0..n {
                    let x = list[p];
                    let before = (p + 5) % 6;
                    let after = p % 6;
                    if (mask >> after) & 1 == 1 && (p + 1 < n || n >= 6) {
                        let y = list[(p + 1) % 6];
                        if x / 2 == y / 2 || seen[6 * x + y] || seen[6 * y + x] {
                            ok = false;
                            break;
                        }
                    }
                    let len = 4 - ((mask >> before) & 1) - ((mask >> after) & 1);
                    let count = seen[6 * x..6 * x + 6].iter().filter(|&&q| q).count();
                    // A split leaf appears at both ends. Its observed
                    // crossings are counted together in the same row.
                    let entire = (p > 0 && p + 1 < n) || full;
                    if count > len || entire && count != len {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    possible = true;
                    break;
                }
            }
            if possible { return 0 } else { 4 }
        };
        best = best.max(reason);
    }
    best
}
fn exchange([a, b, c, d, e, f]: R) -> R {
    [d, e, f, a, b, c]
}
fn third_owner_allows(data: &Data, p: R, h: R, reverse: bool) -> bool {
    let (l, r) = if reverse { (h, p) } else { (p, h) };
    assert_eq!(l[2], r[1]);
    assert_eq!(r[0], l[1]);
    let block = [l[0], l[1], r[1], r[2]];
    let start = usize::from(l[0] == B);
    let end = 4 - usize::from(r[2] == B);
    reject_reason(data, &block[start..end]) == 0
}
fn audit_contacts(a: &Model, data: &Data, live: &[bool]) {
    let selected = read("selected.mask").unwrap();
    assert_eq!(live.len(), selected.len());
    let mut count = 0;
    for k in 1..selected.len() {
        let [u, v, r] = a.raw(k);
        let g = r / 8;
        assert_eq!(data.facing[u], exchange(data.relabel(g, data.facing[v])));
        assert_eq!(r & 4 != 0, g < 48 && g == data.inv[g] && u == v);
        assert_eq!(r & 1 != 0, a.mark[a.prev[u]]);
        assert_eq!(r & 2 != 0, a.mark[u]);
        let mut pass = true;
        for bit in 0..2 {
            if r & (2 >> bit) != 0 {
                continue;
            }
            let id = tri(2 * k + bit);
            let [(s, j), (t, _)] = a.shape(id);
            let p = data.facing[s];
            let h = data.relabel(g, data.facing[t]);
            if !third_owner_allows(data, p, h, j == 1) {
                pass = false;
            }
        }
        assert_eq!(pass, live[k], "eligibility of contact {k}");
        assert_eq!(
            selected[k],
            u8::from(pass && a.selected[u] && a.selected[v])
        );
        if pass {
            count += 1;
        }
    }
    println!(
        "Contact flags and selected mask agree on {} raw contacts, {count} eligible",
        live.len() - 1
    );
}
