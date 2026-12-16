use std::sync::atomic::{AtomicUsize, Ordering};
const UNIT: i64 = sch::U;
const CAP: i64 = sch::BUDGET;
const HIDDEN: i64 = 38_000_000;

#[derive(Clone, Copy, Debug)]
struct View {
    u: Key,
    v: Key,
    l: Key,
    r: Key,
    tag: i32,
    id: usize,
}
impl View {
    fn reflect(mut self, m: &Map) -> Self {
        [self.u, self.v] = refl(m, [self.u, self.v]);
        [self.l, self.r] = [self.r, self.l].map(|p| flip(&m.d, p));
        self
    }
    fn map(mut self, m: &Map, g: usize) -> Self {
        [self.u, self.v, self.l, self.r] = [self.u, self.v, self.l, self.r].map(|p| act(m, p, g));
        self
    }
}

fn roster(m: &Map, dir: &str, name: &str) -> Vec<View> {
    let mut ans = Vec::new();
    for line in sch::input(dir, name) {
        let (header, v) = sch::record(&line);
        let tag = i32::try_from(header[1]).unwrap();
        let t = v.iter().step_by(2).copied().collect::<Vec<_>>();
        let y = v[1..].iter().step_by(2).copied().collect::<Vec<_>>();
        let ports = wings(&m.d, &t, &y);
        let n = ports.len();
        assert_eq!(n, t.len());
        for (i, &[e, l, p]) in ports.iter().enumerate() {
            ans.push(View {
                u: ex(e),
                v: p,
                l,
                r: ports[(i + 1) % n][2],
                tag,
                id: ans.len(),
            });
        }
    }
    ans
}

struct InitialLedger<'a> {
    m: &'a Map,
    q: &'a Terms,
    path: &'a Path,
    f: &'a Offers,
    slots: SlotMap,
}
impl InitialLedger<'_> {
    fn corner(&self, h: View) -> i64 {
        let View {
            u, v, l, r, tag, ..
        } = h;
        let m = self.m;
        let k = rbill(m, [l, u, v, r]);
        let u0 = if tag >= 0 {
            get(&self.f.h, (k, tag as u32))
        } else {
            -get(&self.f.y, angle(m, [u, v]))
        };
        base_step(m, self.q, self.path, u, v) - get(&self.q.owe, k) + u0
    }
    // Minus twice the side charge on the triangle. The ordered pair
    // means the side preceding A in the face walk comes from B.
    fn edge(&self, a: View, b: View) -> Option<i64> {
        let [u, v, w, l, c] = [a.u, a.v, b.u, a.l, b.r];
        assert_eq!(u, b.v);
        let m = self.m;
        let q = self.q;
        let price = get(&q.ff, roleq(m, [u, v, w]))
            + get(&q.alpha, armkey(m, [u, v, w, l]))
            + get(
                &q.alpha,
                armkey(m, [rev(m, u), rev(m, w), rev(m, v), flip(&m.d, c)]),
            );
        let joint = [u, v, w, l, c];
        let beta = self.slots.reserve(m, q, joint)?;
        let hot = a.tag >= 0 && b.tag >= 0;
        let credit = if u[2] == BL {
            let z = if hot {
                get(&self.f.r, roleq(m, [ex(u), c, ex(l)]))
            } else {
                0
            };
            2 * (beta + z)
        } else {
            beta + 2 * if hot {
                get(&self.f.p, richer(m, joint, a.tag as u32, b.tag as u32))
            } else {
                0
            }
        };
        Some(credit - 2 * price)
    }
}

#[derive(Default)]
struct Catalog {
    at: HashMap<Angle, Vec<View>>,
    forward: HashMap<Key, Vec<Key>>,
    amount: Vec<i64>,
    cost: Vec<i64>,
}
impl Catalog {
    // With a single low site, normalize that site up to reversal.
    // For high sites keep every literal symmetry of a direct angle.
    fn make(old: &InitialLedger, corners: &[View], amount: &[i64], high: bool) -> Self {
        let m = old.m;
        let mut cat = Self::default();
        let mut classes = HashMap::<(Bill, i32), usize>::new();
        for (mut t, &value) in corners.iter().copied().zip(amount) {
            if t.u[0] == BL {
                continue;
            }
            let key = (rbill(m, [t.l, t.u, t.v, t.r]), t.tag);
            if let Some(&i) = classes.get(&key) {
                let x = &mut cat.amount[i];
                *x = if high {
                    (*x).min(value)
                } else {
                    (*x).max(value)
                };
                continue;
            }
            t.id = classes.len();
            classes.insert(key, t.id);
            cat.amount.push(value);
            cat.cost.push(old.corner(t));
            for h in [t, t.reflect(m)] {
                let k = if high {
                    directangle(m, [h.u, h.v])
                } else {
                    angle(m, [h.u, h.v])
                };
                for &g in &m.best[first(h.u)] {
                    let b = h.map(m, g);
                    if [b.u, b.v] == k {
                        cat.at.entry(k).or_default().push(b);
                    }
                    if high {
                        cat.forward.entry(b.u).or_default().push(b.v);
                    }
                }
            }
        }
        for row in cat.at.values_mut() {
            row.sort_unstable_by_key(|x| (x.l, x.r, x.tag, x.id));
            row.dedup_by_key(|x| (x.l, x.r, x.tag, x.id));
        }
        for row in cat.forward.values_mut() {
            row.sort_unstable();
            row.dedup();
        }
        println!(
            "high {high} input {} classes {} angles {} extensions {}",
            corners.len(),
            classes.len(),
            cat.at.len(),
            cat.at.values().map(Vec::len).sum::<usize>()
        );
        cat
    }
    fn options(&self, m: &Map, inv: &[usize], u: Key, v: Key) -> Vec<View> {
        let k = directangle(m, [u, v]);
        let Some(row) = self.at.get(&k) else {
            return vec![];
        };
        let g = *m.best[first(u)]
            .iter()
            .find(|&&j| [act(m, u, j), act(m, v, j)] == k)
            .unwrap();
        row.iter().map(|h| h.map(m, inv[g])).collect()
    }
}
#[derive(Copy, Clone)]
struct Bounds {
    trial: u64,
    valid: u64,
    margin: i64,
    slack: i64,
    arms: u64,
    outer: i64,
}
impl Default for Bounds {
    fn default() -> Self {
        Self {
            trial: 0,
            valid: 0,
            margin: i64::MAX,
            slack: i64::MAX,
            arms: 0,
            outer: i64::MAX,
        }
    }
}
impl Bounds {
    fn record(&mut self, twice: i64, charge: i64) {
        let margin = 6 * twice + UNIT * (CAP - charge);
        assert!(
            twice >= 0 && margin >= 0,
            "twice {twice}, charge {charge}, margin {margin}"
        );
        self.valid += 1;
        self.margin = self.margin.min(margin);
        self.slack = self.slack.min(twice);
    }
    fn merge(&mut self, x: Self) {
        self.trial += x.trial;
        self.valid += x.valid;
        self.margin = self.margin.min(x.margin);
        self.slack = self.slack.min(x.slack);
        self.arms += x.arms;
        self.outer = self.outer.min(x.outer);
    }
    fn print(&self, name: &str) {
        println!(
            "{name} tried {} valid {} least 12r3 {} least margin {}",
            self.trial,
            self.valid,
            self.slack * 6,
            self.margin
        );
        if self.arms > 0 {
            println!("outside sides {} least margin {}", self.arms, self.outer);
        }
    }
}
fn run_tasks(jobs: usize, n: usize, work: impl Fn(usize, &mut Bounds) + Sync) -> Bounds {
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        let mut handles = vec![];
        let mut answer = Bounds::default();
        for _ in 0..jobs {
            handles.push(scope.spawn(|| {
                let mut ans = Bounds::default();
                loop {
                    let j = next.fetch_add(1, Ordering::Relaxed);
                    if j >= n {
                        break;
                    }
                    work(j, &mut ans);
                }
                ans
            }));
        }
        for h in handles {
            answer.merge(h.join().unwrap());
        }
        answer
    })
}
fn two_high(old: &InitialLedger, low: &Catalog, high: &Catalog, jobs: usize) -> Bounds {
    let m = old.m;
    let inv = invmap(m);
    let mut plans = vec![];
    let mut count = 0u64;
    for (&[u, v], a) in &low.at {
        let k = sg(m, v);
        let Some(xs) = high.forward.get(&k) else {
            continue;
        };
        let g = *m.best[first(v)]
            .iter()
            .find(|&&i| act(m, v, i) == k)
            .unwrap();
        for &t in xs {
            let w = act(m, t, inv[g]);
            let Some(b) = high.at.get(&directangle(m, [w, u])) else {
                continue;
            };
            let c = &high.at[&directangle(m, [v, w])];
            let ways = (a.len() * b.len() * c.len()) as u64;
            plans.push((ways, [u, v, w]));
            count += ways;
        }
    }
    plans.sort_unstable_by(|a, b| b.cmp(a));
    println!("LHH plans {} combinations {count}", plans.len());
    let ans = run_tasks(jobs, plans.len(), |j, ans| {
        let [u, v, w] = plans[j].1;
        let a = &low.at[&[u, v]];
        let b = high.options(m, &inv, w, u);
        let c = high.options(m, &inv, v, w);
        ans.trial += plans[j].0;
        let bc = b
            .iter()
            .flat_map(|&b| c.iter().map(move |&c| old.edge(b, c).unwrap_or(INF)))
            .collect::<Vec<_>>();
        for &x in a {
            let ca = c
                .iter()
                .map(|&c| old.edge(c, x).unwrap_or(INF))
                .collect::<Vec<_>>();
            for (l, &y) in b.iter().enumerate() {
                let Some(xy) = old.edge(x, y) else {
                    continue;
                };
                let part = xy + 2 * (TLOSS - low.cost[x.id] - high.cost[y.id]);
                for (k, z) in c.iter().enumerate() {
                    let yz = bc[l * c.len() + k];
                    if yz == INF || ca[k] == INF {
                        continue;
                    }
                    let twice = part + yz + ca[k] - 2 * high.cost[z.id];
                    ans.record(
                        twice,
                        low.amount[x.id] - high.amount[y.id] - high.amount[z.id],
                    );
                }
            }
        }
    });
    assert_eq!(ans.trial, count);
    ans
}
fn one_high(old: &InitialLedger, low: &[View], book: &sch::Book, high: &Catalog, jobs: usize) -> Bounds {
    let m = old.m;
    let mut by = HashMap::<Key, Vec<(usize, bool)>>::new();
    let cost = low
        .iter()
        .map(|&x| if x.u[0] == BL { 0 } else { old.corner(x) })
        .collect::<Vec<_>>();
    for (j, t) in low.iter().enumerate() {
        for (k, reflected) in [(ex(t.u), false), (flip(&m.d, ex(t.u)), true)] {
            by.entry(sg(m, k)).or_default().push((j, reflected));
        }
    }
    let mut xx = 0;
    let mut gap = i64::MAX;
    for (i, t) in low.iter().enumerate() {
        if t.u[0] != BL {
            let needed = book.x[i] + (-book.z[i]).max(book.z[book.next[i]]);
            gap = gap.min(HIDDEN + CAP - needed);
            xx += 2;
        }
    }
    assert!(gap >= 0);
    println!("one exterior leg tests {xx} least margin {gap}");
    let width = 128;
    run_tasks(jobs, low.len().div_ceil(width), |block, ans| {
        let mut av = HashMap::new();
        let mut bv = HashMap::new();
        for i in block * width..low.len().min((block + 1) * width) {
            let Some(mates) = by.get(&sg(m, low[i].u)) else {
                continue;
            };
            for &(j, refl) in mates {
                if i > j {
                    continue;
                }
                for after in [true, false] {
                    let a = if after {
                        low[i]
                    } else {
                        low[book.prev[i]].reflect(m)
                    };
                    if a.u[0] == BL {
                        continue;
                    }
                    let second = after == refl;
                    let b0 = if second {
                        low[j].reflect(m)
                    } else {
                        low[book.prev[j]]
                    };
                    let (fee, tag) = book.side(i, j, refl, after);
                    let due = book.turn(a.id, tag, 0) + book.turn(b0.id, tag, 0) + fee;
                    let credit = |i: usize, side: bool| {
                        if side {
                            -book.z[book.next[i]]
                        } else {
                            book.z[book.prev[i]]
                        }
                    };
                    let room = CAP + HIDDEN + credit(i, after) + credit(j, second) - due;
                    assert!(
                        room >= 0,
                        "hidden {i} {j} reflected {refl} after {after}, room {room}"
                    );
                    ans.arms += 1;
                    ans.outer = ans.outer.min(room);
                    // In this orientation the low-low contact is incoming at A.
                    for g in 0..48 {
                        if m.d.maps[g][b0.v[1] as usize] != a.u[1] || act(m, b0.v, g) != a.u {
                            continue;
                        }
                        let b = b0.map(m, g);
                        let [u, v] = [a.v, b.u];
                        let key = directangle(m, [u, v]);
                        let Some(row) = high.at.get(&key) else {
                            continue;
                        };
                        ans.trial += row.len() as u64;
                        let Some(ab) = old.edge(a, b) else {
                            continue;
                        };
                        let w = ab + 2 * (TLOSS - cost[a.id] - cost[b.id]);
                        let y = *m.best[first(u)]
                            .iter()
                            .find(|&&g| [act(m, u, g), act(m, v, g)] == key)
                            .unwrap();
                        let aa = a.map(m, y);
                        let bb = b.map(m, y);
                        av.clear();
                        bv.clear();
                        for &t in row {
                            let Some(bc) =
                                *bv.entry((t.r, t.tag)).or_insert_with(|| old.edge(bb, t))
                            else {
                                continue;
                            };
                            let Some(ca) =
                                *av.entry((t.l, t.tag)).or_insert_with(|| old.edge(t, aa))
                            else {
                                continue;
                            };
                            ans.record(w + bc + ca - 2 * high.cost[t.id], due - high.amount[t.id]);
                        }
                    }
                }
            }
        }
    })
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    let dir = &args[1];
    let jobs: usize = args[4].parse().unwrap();
    assert!(jobs >= 1);
    let m = &Map::new();
    let book = &sch::Book::read(dir);
    let f = &Offers::read(m, dir);
    let q = &Terms::read(m, &args[2], &args[3]);
    let path = &Path::build(m, q);
    let old = &InitialLedger {
        m,
        q,
        path,
        f,
        slots: SlotMap {
            by: HashMap::new(),
            inv: invmap(m),
            fit: four::prepare().terms().iter().copied().collect(),
        },
    };
    let low = roster(m, dir, "low");
    let high = roster(m, dir, "high");
    let amounts = sch::input(dir, "donor")
        .map(|s| s.parse::<i64>().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(low.len(), book.x.len());
    assert_eq!(high.len(), amounts.len());
    let single = Catalog::make(old, &low, &book.x, false);
    let many = Catalog::make(old, &high, &amounts, true);
    drop(high);
    one_high(old, &low, book, &many, jobs).print("LLH");
    two_high(old, &single, &many, jobs).print("LHH");
    println!("PASS");
}
