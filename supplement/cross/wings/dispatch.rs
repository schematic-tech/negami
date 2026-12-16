const CONVERT: Price = 179_625_600_000 / 28_800_000;
const ANY: Addr = [0; 3];
struct Lookup {
    has_fee: Vec<bool>,
    fees: Map<(Pos, Addr), Price>,
    xz: Vec<bool>,
    pr: Costs,
}
impl Lookup {
    fn load() -> Self {
        let mut has_fee = vec![false; 654907];
        let mut fees = Map::new();
        for r in rows("angle.fees") {
            let i = r[0] as usize;
            let dir = r[1] as usize;
            let k = std::array::from_fn(|x| r[x + 2] as usize);
            has_fee[i] = true;
            assert!(fees.insert(((i, dir), k), r[5]).is_none());
        }
        let pr = Costs::read();
        let mut xz = vec![false; 654907];
        for &(p, _) in pr.x.keys() {
            xz[p.0] = true;
        }
        for &(p, _) in pr.z.keys() {
            xz[p.0] = true;
        }
        Self {
            has_fee,
            fees,
            xz,
            pr,
        }
    }
    #[inline]
    fn at(&self, p: Pos, k: Addr) -> Price {
        if !self.has_fee[p.0] {
            return 0;
        }
        self.fees
            .get(&(p, k))
            .or_else(|| self.fees.get(&(p, ANY)))
            .copied()
            .unwrap_or_default()
    }
    #[inline]
    fn wing(&self, p: Pos, k: Tag, ext: Option<R>) -> Price {
        if !self.xz[p.0] {
            return 0;
        }
        let z = self.pr.z.get(&(p, k)).copied().unwrap_or_default();
        let x = ext
            .and_then(|e| self.pr.x.get(&(p, e)).copied())
            .unwrap_or_default();
        (z + x) * CONVERT
    }
    #[inline]
    fn receipt(&self, k: Tag) -> Price {
        (self.pr.center.get(&(k, true)).copied().unwrap_or_default()
            + self.pr.center.get(&(k, false)).copied().unwrap_or_default())
            * CONVERT
    }
}
pub fn run() {
    let args = std::env::args().collect::<Vec<_>>();
    std::env::set_current_dir(&args[1]).unwrap();
    let a = Model::new();
    let data = Data::read(&a);
    let mut trial = literal::Trial::load();
    let b = Lookup::load();
    let arr = read("reach.bin").unwrap();
    let reached = |r| {
        std::array::from_fn(|i| {
            let a = 12 * r + 2 * i;
            u16::from_le_bytes([arr[a], arr[a + 1]]) as usize
        })
    };
    let mut tally = [[0usize; 3]; 6];
    let mut record = |idx: usize, x: Price| tally[idx][(1 + x.signum()) as usize] += 1;
    let mut single = |i: usize, m: usize, r: usize, trial: &mut literal::Trial, idx: usize| {
        let tag = [73, data.row[i], i, m, 0];
        let mut direct = 0;
        for (j, p) in [(i, 1), (a.next[i], 0)].into_iter().enumerate() {
            let e = m & (1 << j) != 0;
            if e {
                direct += b.at(p, ANY);
            }
            if !a.mark[i] && a.selected[i] {
                direct += b.wing(p, tag, e.then(|| reached(r)));
            }
        }
        let actual = trial.single(i, m, r);
        assert_eq!(actual, direct, "I {i} {m} {r}");
        record(idx, direct);
    };
    for i in 0..a.selected.len() {
        for m in 0..4 {
            single(i, m, 0, &mut trial, 0);
        }
    }
    for r in read("radial.iq").unwrap().chunks_exact(32) {
        if le32(r) == 73
            && le32(&r[12..]) != 0
            && i128::from_le_bytes(r[16..].try_into().unwrap()) != -(1i128 << 120)
        {
            single(le32(&r[4..]), le32(&r[8..]), le32(&r[12..]), &mut trial, 1);
        }
    }
    for i in 0..a.selected.len() {
        if !a.mark[i] {
            continue;
        }
        for p in [(i, 1), (a.next[i], 0)] {
            let actual = trial.long(p.0, p.1);
            let val = b.at(p, ANY);
            assert_eq!(actual, val, "long {p:?}");
            record(5, val);
        }
    }
    for r in read("obs.bin").unwrap().chunks_exact(28) {
        if le32(r) != 87 || le32(&r[16..]) != 1 {
            continue;
        }
        let id = std::array::from_fn(|i| le32(&r[4 + 4 * i..]));
        let direct =
            a.shape(id).iter().map(|&p| b.at(p, id)).sum::<Price>() - b.receipt(key(&a, id, 1));
        let actual = trial.quad(id);
        assert_eq!(actual, direct, "W {id:?}");
        record(4, direct);
    }
    let sides = read("wide.sides").unwrap();
    for k in 1..sides.len() / 16 {
        if i64::from_le_bytes(sides[16 * k..16 * k + 8].try_into().unwrap()) == i64::MAX {
            continue;
        }
        let [u, v, r] = a.raw(k);
        let g = r / 8;
        for bit in 0..2 {
            let marked = r & (2 >> bit) != 0;
            if marked {
                let signs = [bit, bit ^ usize::from(g < 48)];
                let loc = [u, v];
                let ends: [Pos; 2] = std::array::from_fn(|j| {
                    let t = loc[j];
                    let up = signs[j];
                    (if up == 1 { a.prev[t] } else { a.next[t] }, up)
                });
                for m in 0..4 {
                    let mut direct = 0;
                    for (j, p) in ends.into_iter().enumerate() {
                        if m & (1 << j) != 0 {
                            direct += b.at(p, ANY);
                        }
                    }
                    let actual = trial.pair(k, bit, m);
                    assert_eq!(actual, direct, "P4 {k} {bit} {m}");
                    record(3, direct);
                }
            } else {
                let id = tri(2 * k + bit);
                let ends = a.shape(id);
                let selected = a.selected[u] && a.selected[v];
                for m in [0, 3] {
                    let ext = m == 3;
                    let tag = key(&a, id, m);
                    let mut direct = 0;
                    for (j, p) in ends.into_iter().enumerate() {
                        if ext {
                            direct += b.at(p, id);
                        }
                        if a.selected[p.0] {
                            if selected {
                                let chart = if j == 0 { g } else { data.inv[g] };
                                let seen =
                                    ext.then(|| data.relabel(chart, data.facing[ends[1 - j].0]));
                                direct += b.wing(p, tag, seen);
                            } else {
                                let turn = if p.1 == 1 { p.0 } else { a.prev[p.0] };
                                let singleton = [73, data.row[p.0], turn, m, 0];
                                direct += b.wing(p, singleton, ext.then_some(NIL));
                            }
                        }
                    }
                    if selected {
                        direct -= b.receipt(tag);
                    }
                    let actual = trial.pair(k, bit, m);
                    assert_eq!(actual, direct, "P3 {k} {bit} {m}");
                    record(2, direct);
                }
            }
        }
    }
    println!("Signed transfers with negative, zero and positive costs");
    for (name, row) in [
        "I default",
        "I observed",
        "P3",
        "P4",
        "W selected exterior",
        "Long",
    ]
    .into_iter()
    .zip(tally)
    {
        println!("{name} {row:?}");
    }
    println!("{} comparisons", tally.iter().flatten().sum::<usize>());
    println!("PASS");
}
