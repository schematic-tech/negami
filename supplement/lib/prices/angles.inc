use sch::{Book, Plate};
use std::collections::BTreeMap;
const ENERGY: i64 = 640030;
const TILT: i64 = 209000;
const Q_BONUS: i64 = 547;
const T_BONUS: i64 = 103;
fn marked(v: View) -> bool {
    v.u[0] == BL
}
type Window = [usize; 3];
type Step = (usize, usize);

#[derive(Default)]
struct Profile {
    edges: BTreeMap<usize, Plate>,
    billed: HashMap<Window, i64>,
    allowed: HashMap<(usize, usize), usize>,
}
impl Profile {
    fn cross(&self, l: usize, r: usize) -> usize {
        if l == 0 || r == 0 {
            0
        } else {
            self.allowed[&(l, r)]
        }
    }
    // A positive label names the whole matched contact. The two
    // endpoint orders have consecutive codes, except for a fixed point.
    fn directed(book: &Book, p: Plate) -> usize {
        let inv = book.group.other(p);
        let label = book.pairs[&p.min(inv)].1;
        assert!(label != 0);
        2 * label + usize::from(inv < p)
    }
    fn charge(&self, p: Window) -> i64 {
        self.billed.get(&p).copied().unwrap_or(0)
    }
    fn inverse(&self, b: &Book, i: usize) -> usize {
        if i == 0 {
            0
        } else {
            Self::directed(b, b.group.other(self.edges[&i]))
        }
    }
    fn facing(&self, book: &Book, [p, q, r]: Window) -> Window {
        let left = self.inverse(book, self.cross(p, q));
        let right = self.cross(q, r);
        let middle = self.inverse(book, q);
        if self.edges[&q][2] < 48 {
            [right, middle, left]
        } else {
            [left, middle, right]
        }
    }
    fn verify(
        dir: &str,
        book: &Book,
        low: &[View],
        bracket: &[bool],
        groups: &[(usize, usize, i64)],
        active: &[bool],
    ) {
        let mut b = Profile::default();
        let mut keys = vec![vec![0]; low.len()];
        let mut tagged = 0;
        for (&plate, &(_, tag)) in &book.pairs {
            if tag == 0 {
                continue;
            }
            tagged += 1;
            assert!(tag <= book.pairs.len());
            let other = book.group.other(plate);
            for p in [plate, other] {
                assert!(bracket[p[0]]);
                let k = Self::directed(book, p);
                if b.edges.insert(k, p).is_none() {
                    keys[p[0]].push(k);
                } else {
                    assert_eq!(p, plate);
                    assert_eq!(plate, other);
                }
            }
        }
        // Different tags must describe different unordered contacts.
        assert_eq!(tagged, b.edges.keys().filter(|&&i| i % 2 == 0).count());
        for l in sch::input(dir, "bilateral") {
            let [p, q, r, v] = sch::row(&l);
            assert!(v != 0 && v.abs() <= 30_000_000 && q > 0);
            let k = [p, q, r].map(sch::idx);
            assert!(b.billed.insert(k, v).is_none());
        }
        let mut turns = vec![Vec::<Step>::new(); low.len()];
        let mut labels = 0;
        for i in 0..low.len() {
            if !bracket[i] {
                continue;
            }
            if marked(low[i]) {
                turns[i].push((0, 0));
                continue;
            }
            for &p in &keys[i] {
                for &q in &keys[book.next[i]] {
                    if p != 0 && q != 0 {
                        let [_, x, g] = b.edges[&p];
                        let [_, y, h] = b.edges[&q];
                        let u = if g < 48 { book.prev[x] } else { book.next[x] };
                        let v = if h < 48 { book.next[y] } else { book.prev[y] };
                        let plate = [u, v, book.group.mul[book.group.inv[g]][h]];
                        let cell = plate.min(book.group.other(plate));
                        let Some(&(_, tag)) = book.pairs.get(&cell) else {
                            continue;
                        };
                        if tag == 0 {
                            continue;
                        }
                        let bridge = Self::directed(book, plate);
                        assert!(b.allowed.insert((p, q), bridge).is_none());
                    }
                    turns[i].push((p, q));
                    let amount = book.turn(i, p / 2, q / 2);
                    assert!(amount <= 28_000_000);
                    labels += 1;
                }
            }
        }
        for (&[p, q, r], &v) in &b.billed {
            let [i, _, _] = b.edges[&q];
            let prev = book.prev[i];
            assert!(!marked(low[prev]) && !marked(low[i]));
            assert!(turns[prev].contains(&(p, q)) && turns[i].contains(&(q, r)));
            let mate = b.facing(book, [p, q, r]);
            assert_eq!(b.charge(mate), -v);
            assert_eq!(b.facing(book, mate), [p, q, r]);
        }
        println!(
            "tagged {tagged} directed {} states {labels} specified third contacts {} nonzero bilateral {}",
            b.edges.len(),
            b.allowed.len(),
            b.billed.len()
        );
        let mut least = [(i64::MAX, 0); 2];
        let mut cycles = 0;
        let mut transitions = 0;
        for (owner, &(l, e, base)) in groups.iter().enumerate() {
            let amount = if !active[owner] {
                book.x[l..e].iter().sum::<i64>()
            } else {
                let start = (l..e).min_by_key(|&i| turns[i].len()).unwrap();
                let mut best = i64::MAX;
                for root in 0..turns[start].len() {
                    let mut vals = vec![INF; turns[start].len()];
                    vals[root] = 0;
                    let mut prev = start;
                    for _ in l..e {
                        let i = book.next[prev];
                        let cut = marked(low[prev]) || marked(low[i]);
                        let mut dest = vec![INF; turns[i].len()];
                        for (v, &(r, s)) in turns[i].iter().enumerate() {
                            let x = book.turn(i, r / 2, s / 2);
                            for (k, &(p, q)) in turns[prev].iter().enumerate() {
                                if vals[k] == INF || !cut && q != r {
                                    continue;
                                }
                                let y = if cut { 0 } else { b.charge([p, q, s]) };
                                dest[v] = dest[v].min(vals[k] + x + y);
                                transitions += 1;
                            }
                        }
                        vals = dest;
                        prev = i;
                    }
                    best = best.min(vals[root]);
                    cycles += 1;
                }
                assert!(best < INF);
                best
            };
            let spare = base + UNIT * (ENERGY + amount);
            assert!(spare >= 0, "owner {owner} spare {spare}");
            let key = usize::from(active[owner]);
            least[key] = least[key].min((spare, owner));
            assert!(spare >= [25, 796][key] * UNIT);
        }
        println!(
            "anchors {cycles} transitions {transitions} low least margins including allowance (ordinary, activated) {least:?}"
        );
    }
}
fn base(h: i64, v: &[u16]) -> i64 {
    let d = (v.len() / 2) as i64;
    let m = v[1..].iter().step_by(2).filter(|&&y| y == BL).count() as i64;
    h + UNIT * TILT * (12 - 2 * d - m)
}
fn inventory(dir: &str, book: &Book, low: &[View]) -> Vec<bool> {
    let mut rows = vec![];
    let mut n = 0;
    for line in sch::input(dir, "low") {
        let (header, v) = sch::record(&line);
        let end = n + v.len() / 2;
        rows.push((n, end, base(header[0], &v)));
        n = end;
    }
    assert_eq!(rows.len(), 104290);
    assert_eq!(n, low.len());
    let mut active = vec![false; rows.len()];
    let mut bracket = vec![false; n];
    let mut count = 0;
    for line in sch::input(dir, "active") {
        let k = line.parse::<usize>().unwrap();
        assert!(!active[k]);
        active[k] = true;
        count += 1;
        bracket[rows[k].0..rows[k].1].fill(true);
    }
    let mut limit = [i64::MIN; 4];
    for (j, v) in low.iter().enumerate() {
        let q = usize::from(marked(*v));
        let h = 2 + usize::from(q == 1 || marked(low[book.prev[j]]));
        limit[q] = limit[q].max(book.x[j]);
        limit[h] = limit[h].max(book.z[j].abs());
    }
    assert!(
        limit[0] <= 18_200_000
            && limit[1] <= 7_499_259
            && limit[2] <= HIDDEN
            && limit[3] <= 750_000
    );
    println!(
        "activated {count} slots {n} X(T00,mark), |z|(TT,other) {limit:?} gamma {}",
        book.gamma.len()
    );
    Profile::verify(dir, book, low, &bracket, &rows, &active);
    bracket
}
fn donors(dir: &str, m: &Map) -> HashMap<Angle, [i64; 2]> {
    let mut ds = sch::input(dir, "donor").map(|s| s.parse::<i64>().unwrap());
    let mut min = (i64::MAX, 0);
    let mut floor = [i64::MAX; 2];
    let mut seen = 0;
    let mut n = 0;
    let mut table = HashMap::new();
    for (j, l) in sch::input(dir, "high").enumerate() {
        let (header, v) = sch::record(&l);
        let hot = usize::from(header[1] >= 0);
        let t = v.iter().step_by(2).copied().collect::<Vec<_>>();
        let y = v[1..].iter().step_by(2).copied().collect::<Vec<_>>();
        let mut remain = base(header[0], &v) + UNIT * ENERGY;
        let ports = wings(&m.d, &t, &y);
        for (i, &[e, _, z]) in ports.iter().enumerate() {
            let amount = ds.next().unwrap();
            assert!((0..=110_000_000).contains(&amount));
            n += 1;
            let q = usize::from(y[i] == BL);
            floor[q] = floor[q].min(amount);
            remain -= UNIT * amount;
            if q == 1 {
                let a = angle(m, [ex(e), z]);
                let v = table.entry(a).or_insert([INF; 2]);
                v[hot] = v[hot].min(amount);
            }
        }
        assert!(remain >= 1935 * UNIT, "high {j}");
        min = min.min((remain, j));
        seen += 1;
    }
    assert!(ds.next().is_none() && seen == 542030 && n == 3463089);
    assert!(floor[0] >= 4_100_000 && floor[1] >= 9_100_000);
    println!(
        "high {seen} slots {n} donor floors {floor:?} least margin {min:?} marked classes {}",
        table.len()
    );
    table
}
// Key for a neighbor at one end of a three-low run. The other end of
// that neighbor contributes one facing contact and its active status.
type Tip = (Key, usize);
fn contacts(old: &InitialLedger, book: &Book, low: &[View], active: &[bool]) -> Vec<Vec<(Tip, i64)>> {
    let m = old.m;
    let mut by = HashMap::<Key, Vec<(usize, bool)>>::new();
    for (j, t) in low.iter().enumerate() {
        for (e, r) in [(ex(t.u), false), (flip(&m.d, ex(t.u)), true)] {
            by.entry(sg(m, e)).or_default().push((j, r));
        }
    }
    let mut out = vec![vec![]; 2 * low.len()];
    let mut count = [0_usize; 4];
    let mut arm = i64::MIN;
    let mut two = i64::MIN;
    let mut maxp = [0_i64; 2];
    for (i, a) in low.iter().enumerate() {
        if !marked(*a) && !marked(low[book.prev[i]]) && !active[i] {
            continue;
        }
        let Some(row) = by.get(&sg(m, a.u)) else {
            continue;
        };
        for &(j, neg) in row {
            for g in 0..48 {
                let h = g + 48 * usize::from(neg);
                let tr = |e| act(m, if neg { flip(&m.d, e) } else { e }, g);
                let v = low[j];
                if tr(ex(v.u)) != a.u {
                    continue;
                }
                let [l, r] = if neg {
                    [tr(v.v), tr(v.l)]
                } else {
                    [tr(v.l), tr(v.v)]
                };
                let after = [a.u, a.v, ex(l)];
                let before = [ex(a.u), r, ex(a.l)];
                let valid = |[a, b, c]: WK| {
                    a[0] == BL
                        || [(a, b), (b, c), (c, a)]
                            .into_iter()
                            .all(|(u, v)| possible(m, &old.slots.fit, u, v))
                };
                if !valid(after) || !valid(before) {
                    continue;
                }
                let plate = [i, j, h];
                let (fee, k) = book.side(plate, true);
                let both = after[0][0] == BL && before[0][0] == BL;
                let tagged = active[i] && active[j] && !both;
                assert_eq!(k != 0, tagged, "tag at {plate:?}");
                count[0] += 1;
                count[1] += usize::from(tagged);
                let t = usize::from(after[0][0] == BL || before[0][0] == BL);
                maxp[t] = maxp[t].max(fee.abs());
                for (a, z, e) in [(true, after, l), (false, before, r)] {
                    if z[0][0] != BL {
                        continue;
                    }
                    let middle = if a { i } else { book.prev[i] };
                    let remote = if a == neg { j } else { book.prev[j] };
                    assert!(marked(low[middle]) && marked(low[remote]));
                    let amount = book.x[remote] + if a { fee } else { -fee };
                    two = two.max(book.x[middle] + amount);
                    arm = arm.max(amount);
                    out[2 * middle + usize::from(!a)].push(((e, usize::from(v.tag >= 0)), amount));
                    count[2] += 1;
                }
            }
        }
    }
    assert!(maxp[0] <= 50_000_000 && maxp[1] <= 11_558_373);
    assert!(arm <= 14_499_714 && two <= 18_200_000 - Q_BONUS);
    for row in &mut out {
        row.sort_unstable_by_key(|&(k, a)| (k, -a));
        row.dedup_by_key(|t| t.0);
        count[3] += row.len();
    }
    println!("tested oriented {count:?} |p| by TT,other {maxp:?} arm {arm} adjacent {two}");
    out
}
fn mixed_marks(
    old: &InitialLedger,
    book: &Book,
    low: &[View],
    tips: &[Vec<(Tip, i64)>],
    high: &HashMap<Angle, [i64; 2]>,
) {
    let m = old.m;
    let mut attempts = 0usize;
    let mut closed = 0usize;
    let mut peak = i64::MIN;
    let mut min = i64::MAX;
    for (j, c) in low.iter().enumerate() {
        if !marked(*c) {
            continue;
        }
        for &((p, sp), yp) in &tips[2 * j] {
            for &((q, sq), yq) in &tips[2 * j + 1] {
                attempts += 1;
                let Some(amount) = high.get(&angle(m, [q, ex(p)])) else {
                    continue;
                };
                let a = [ex(p), c.u, c.v, q];
                for (hs, &fee) in amount.iter().enumerate() {
                    if fee == INF {
                        continue;
                    }
                    let status = [sp, usize::from(c.tag >= 0), sq, hs];
                    let mut price = 0;
                    for i in 0..4 {
                        let u = a[i];
                        let v = a[(i + 1) % 4];
                        let w = a[(i + 3) % 4];
                        let key = angle(m, [u, v]);
                        let hit = roleq(m, [u, v, w]);
                        price += base_step(m, old.q, old.path, u, v) + get(&old.q.zz, hit);
                        price += if status[i] == 1 {
                            get(&old.f.q, key)
                        } else {
                            -TOLL - get(&old.f.b1, key)
                        };
                        if status[i] == 1 && status[(i + 3) % 4] == 1 {
                            price += get(&old.f.r, hit);
                        }
                    }
                    let slack = 12 * (QLOSS - price);
                    let cost = UNIT * (book.x[j] + yp + yq - fee) - slack;
                    min = min.min(slack);
                    peak = peak.max(cost);
                    closed += 1;
                    assert!(slack >= 0 && cost <= -Q_BONUS * UNIT);
                }
            }
        }
    }
    println!("three low raw {attempts} high options {closed} least 12r4 {min} peak excess {peak}");
}

fn account() {
    let u = i128::from(UNIT);
    let c = 1_000_000_000 - i128::from(TILT);
    let energy = i128::from(ENERGY) - 25;
    let t = i128::from(T_BONUS);
    let q = i128::from(Q_BONUS);
    // Further numerical maxima come from the two companion replays.
    assert!(t * u <= 247938468 && q * u <= 1310326764);
    assert!(36_500_000 - 7_499_259 - 2 * 14_499_714 >= q);
    let den = energy - 2 * t;
    let constant = 24 * c - 4 * t;
    let quad = q - 2 * t;
    let per = 7_499_259 + 11_558_373;
    let activation = 796 - 25;
    let high = 1935 - 25;
    let exterior = 4_000_000 + energy;
    let global = |k: i128| {
        let cap = if k == 5 {
            12 * 389897680506708_i128
        } else {
            k * 12 * i128::from(D) * 9 / 16
        };
        u * (3 * c * (k - 4) - k * (123_000_000 + per) - (k - 2) * t) + 3 * k * i128::from(QLOSS)
            - cap
    };
    let (p5, p6, step) = (global(5) / u, global(6) / u, (global(7) - global(6)) / u);
    assert!(quad >= 0 && p5 > 0 && p6 > 0 && step > 0);
    let least = constant + 71 * quad + high;
    let fold = |y: i128| 6 * ((y + 6 * den - 1) / (6 * den));
    let n = fold(least);
    let spare = den * n - least;
    println!(
        "denominator {den} base {constant} quadrangle {quad} pentagon {p5} hexagon {p6} slope {step}"
    );
    println!("activation {activation} high {high} exterior {exterior} long ceiling {per}");
    println!(
        "fold {n} vertices {} deficit at {} = {} margin {spare} pentagon {} hexagon {} exterior {}",
        7 * n,
        n - 6,
        least - den * (n - 6),
        fold(least + p5),
        fold(least + p6),
        fold(least + exterior - high)
    );
    println!(
        "limits at {n} activated {} high {} quadrangles {}",
        spare / activation,
        1 + spare / high,
        71 + spare / quad
    );
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    let dir = &args[1];
    match args[2].as_str() {
        "mixed" => mixed(),
        "owners" => {
            let m = &Map::new();
            let book = sch::Book::read(dir);
            let low = roster(m, dir, "low");
            let active = inventory(dir, &book, &low);
            let high = donors(dir, m);
            let f = &Offers::read(m, dir);
            let q = &Terms::read(
                m,
                "supplement/certificate/initial/prices.txt",
                &format!("{dir}/initial.txt"),
            );
            let path = &Path::build(m, q);
            let old = InitialLedger {
                m,
                q,
                path,
                f,
                slots: SlotMap {
                    fit: four::prepare().terms().iter().copied().collect(),
                },
            };
            let tips = contacts(&old, &book, &low, &active);
            mixed_marks(&old, &book, &low, &tips, &high);
            account();
            println!("PASS");
        }
        _ => panic!("use mixed or owners"),
    }
}
