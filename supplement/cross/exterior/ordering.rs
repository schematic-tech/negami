//! Compare the donor index order with the sorted wide register and test
//! antisymmetric side amounts against ordinary payments in that register.
include!("records.rs");
const D: i64 = 28_800_000;
const CAP: i64 = 34_969_000;
const BASE: i64 = 1_657_500;
impl Group {
    fn norm(&self, e: Rec) -> (Rec, Vec<usize>) {
        let mut q = [BL; 6];
        let mut opts = vec![];
        for a in 0..96 {
            let v = self.act(a, e);
            if v < q {
                q = v;
                opts.clear();
            }
            if v == q {
                opts.push(a);
            }
        }
        (q, opts)
    }
}
#[derive(Clone, Copy)]
struct Node {
    prev: usize,
    next: usize,
    set: bool,
    rec: Rec,
}
fn main() {
    let dict = std::env::args().nth(2).unwrap();
    let g = Group::new(&dict);
    std::env::set_current_dir(std::env::args().nth(1).unwrap()).unwrap();
    let selected: Set<_> = rows("statall").map(|v| v[0] as usize).collect();
    assert_eq!(selected.len(), 877);
    let mut nodes = vec![];
    for (id, z) in rows("below").enumerate() {
        let ws = readrow(&z, &g);
        let n = ws.len();
        let base = nodes.len();
        for (i, &rec) in ws.iter().enumerate() {
            let p = (i + n - 1) % n;
            let j = (i + 1) % n;
            nodes.push(Node {
                prev: base + p,
                next: base + j,
                set: selected.contains(&id),
                rec,
            });
        }
    }
    assert_eq!(nodes.len(), 654907);
    let edge = read("wide.edges").unwrap();
    // Preserve the insertion order of the chart lists. A sort here
    // would mask a disagreement with unsorted donor price indices.
    let mut grouped = Map::<Rec, Vec<(usize, usize)>>::new();
    let mut stabs = [0usize; 5];
    for (i, a) in nodes.iter().enumerate() {
        let (r, opts) = g.norm(a.rec);
        stabs[opts.len()] += 1;
        for h in opts {
            grouped.entry(r).or_default().push((i, h));
        }
    }
    let mut rawid = 0;
    let mut ties = [0usize; 4];
    let mut old = [usize::MAX; 3];
    for (i, n) in nodes.iter().enumerate() {
        let (r, t) = g.norm(exch(n.rec));
        for &(j, b) in grouped.get(&r).iter().flat_map(|v| v.iter()) {
            let h = g.comp[g.inv[t[0]]][b];
            if (i, h) > (j, g.inv[h]) {
                continue;
            }
            assert_eq!(g.act(h, nodes[j].rec), exch(n.rec));
            rawid += 1;
            let mask = (n.rec[0] == BL) as usize + 2 * (n.rec[2] == BL) as usize;
            let key = [
                i,
                j,
                h * 8 + mask + 4 * (i == j && h < 48 && h == g.inv[h]) as usize,
            ];
            if i == old[0] && j == old[1] {
                ties[mask] += 1;
            }
            let pos = 12 * (rawid + 1);
            let stored = std::array::from_fn(|k| {
                u32::from_le_bytes(edge[pos + 4 * k..pos + 4 * k + 4].try_into().unwrap()) as usize
            });
            assert_eq!(key, stored, "rawid={rawid}");
            if rawid > 1 {
                assert!(old < key);
            }
            old = key;
        }
    }
    assert_eq!(rawid, 28_997_078);
    println!(
        "Contact indices {rawid} extra charts by mark mask {ties:?} slots by stabilizer order {stabs:?}"
    );
    assert_eq!(edge.len(), 12 * (rawid + 2));
    drop(grouped);
    let xs = rows("slots.txt").map(|v| v[0]).collect::<Vec<_>>();
    let mut e = Map::new();
    let mut it = lines("duty.txt");
    assert_eq!(it.next().unwrap(), "28800000");
    for line in it {
        let mut p = line.split_whitespace();
        if p.next().unwrap() != "e" {
            continue;
        }
        let key = p.next().unwrap().parse::<usize>().unwrap();
        let value = p.next().unwrap().parse::<i64>().unwrap();
        assert_eq!(e.insert(key, value), None);
    }
    let fee = |j: usize| e.get(&j).copied().unwrap_or(0);
    let tape = ints("ee85.bin");
    let rad = ints("e37single.bin");
    assert_eq!(tape.len(), 58_000_000 + 2 * nodes.len());
    assert_eq!(rad.len(), 2 * nodes.len());
    // lo[s] is the lower bound on D times (lambda_s - CAP)
    // forced by a mark or a triangle with one low.
    let mut lo = Vec::new();
    let mut setmark = vec![];
    let mut extra = [0usize; 4];
    let delta = |j: usize| if nodes[j].set { fee(j) - D * BASE } else { 0 };
    for (j, a) in nodes.iter().enumerate() {
        for c in [a.prev, j] {
            let side = lo.len();
            let mark = nodes[c].rec[3] == BL;
            if rad[side] != 0 {
                extra[mark as usize + 2 * (a.set as usize)] += 1;
            }
            let credit = if a.set {
                fee(210000000 + side)
            } else {
                D * tape[58000000 + side]
            };
            let p = (103 + xs[c].max(0) + rad[side]) * D + credit;
            lo.push(delta(j) + if mark { 0 } else { 2 * (p - CAP * D) });
            setmark.push(mark);
        }
    }
    println!("Radial support by mark plus twice the membership bit {extra:?}");
    assert_eq!(extra, [64314, 0, 0, 0]);
    let mut pair = Map::new();
    for q in rows("pairs.txt") {
        let key = [q[0], q[1], q[2]].map(|k| k as usize);
        assert_eq!(pair.insert(key, (q[3], q[4])), None);
    }
    let mut tag = Map::new();
    for q in rows("gamma.txt") {
        assert_eq!(tag.insert([q[0], q[1], q[2]], q[3]), None);
    }
    let mut xtra = vec![];
    let mut skip = 0;
    let mut count = 0;
    let mut bind = [0usize; 3];
    let mut same = [0usize; 4];
    let valid = read("wide.sides").unwrap();
    for (n, row) in edge.chunks_exact(12).skip(2).enumerate() {
        let k = n + 1;
        let [i, j, u] = std::array::from_fn(|z| {
            u32::from_le_bytes(row[4 * z..4 * z + 4].try_into().unwrap()) as usize
        });
        if i64::from_le_bytes(valid[16 * k..16 * k + 8].try_into().unwrap()) == i64::MAX {
            continue;
        }
        let (p, l) = pair.get(&[i, j, u / 8]).copied().unwrap_or((0, 0));
        if u & 4 != 0 {
            assert_eq!(p, 0);
        }
        for side in 0..2 {
            if (u & (2 >> side)) != 0 {
                continue;
            }
            let raw = 2 * k + (if (u & 4) != 0 { 0 } else { side });
            let n_hot = nodes[i].set as usize + nodes[j].set as usize;
            let add = if n_hot == 2 {
                fee(300000000 + raw)
            } else {
                D * (tape[raw] - ((n_hot == 1) as i64))
            };
            let term = |v: usize, b: usize| {
                let a = nodes[v];
                let turn = if b == 1 { a.prev } else { v };
                let radial = if b == 1 { 2 * a.prev + 1 } else { 2 * a.next };
                assert!(!setmark[radial]);
                let mut look = [turn as i64, 0, 0];
                look[b + 1] = l;
                (radial, if l == 0 { xs[turn] } else { tag[&look] })
            };
            let (s, price1) = term(i, side);
            let (t, price2) = term(j, side ^ ((u < 384) as usize));
            let tagged = price1 + price2 + if side == 0 { p } else { -p };
            let ordinary = D * (103 + tagged.max(0) + rad[s] + rad[t]) + add;
            let req = 2 * (ordinary - D * CAP) + delta(s / 2) + delta(t / 2);
            if s == t {
                same[(u >= 384) as usize + 2 * (i == j) as usize] += 1;
            }
            if req > lo[s] + lo[t] {
                bind[n_hot] += 1;
                xtra.push((s, t, req));
            } else {
                skip += 1;
            }
            count += 1;
        }
    }
    assert_eq!(count, 31_800_119);
    println!(
        "Dominated {skip} of {count} retained by membership {bind:?} coincident radial codes {same:?}"
    );
    // Work only with constraints not automatically implied by the initial side lower bounds.
    let mut lb = lo.clone();
    let mut changes = vec![];
    for _ in 0..100 {
        let mut updates = 0;
        for &(s, t, w) in xtra.iter().rev() {
            for (i, j) in [(s, t), (t, s)] {
                let next = w + lb[j ^ 1];
                if lb[i] < next {
                    lb[i] = next;
                    updates += 1;
                    assert!(lb[i] + lb[i ^ 1] <= 0);
                }
            }
        }
        changes.push(updates);
        if updates == 0 {
            break;
        }
    }
    // The proof uses only the following direct inequalities. Each witness
    // entry is twice the signed deviation in the same integer units.
    let witness = lb
        .iter()
        .enumerate()
        .map(|(s, &x)| x - lb[s ^ 1])
        .collect::<Vec<_>>();
    let mut min = [i64::MAX; 3];
    let mut tight = [0usize; 3];
    let mut nonzero = 0;
    for (j, &w) in witness.iter().enumerate() {
        assert_eq!(w + witness[j ^ 1], 0);
        if w != 0 {
            nonzero += 1;
        }
        let margin = w - 2 * lo[j];
        let key = setmark[j] as usize;
        min[key] = min[key].min(margin);
        tight[key] += usize::from(margin == 0);
    }
    for &(s, t, w) in &xtra {
        let margin = witness[s] + witness[t] - 2 * w;
        min[2] = min[2].min(margin);
        tight[2] += usize::from(margin == 0);
    }
    assert!(min.iter().all(|&q| q >= 0));
    println!("Reverse relaxation changes {changes:?} nonzero witness entries {nonzero}");
    println!(
        "PASS least doubled margins by singleton, mark and retained pair {min:?} tight {tight:?}"
    );
}
