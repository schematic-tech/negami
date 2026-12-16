use std::collections::{HashMap, HashSet};
use std::io::{BufRead, BufReader};
use std::sync::atomic::{AtomicUsize, Ordering};
use support::{Dict, N};
type Key = [u16; 6];
const BL: u16 = N as u16;
const UNIT: i64 = 2395008;
const SCALE: i128 = 359251200000;
const LOW: usize = 654907;
const TURNS: usize = 104290;
const PRIME: i64 = 2_060_000;
const INF: i64 = i64::MAX;
fn x([a, b, c, d, e, f]: Key) -> Key {
    [d, e, f, a, b, c]
}
fn rows(d: &str, file: &str) -> impl Iterator<Item = String> {
    BufReader::new(std::fs::File::open(format!("{d}/{file}")).unwrap())
        .lines()
        .map(Result::unwrap)
}
fn vals(l: &str) -> Vec<i64> {
    l.split_ascii_whitespace()
        .map(|x| x.parse::<i64>().unwrap())
        .collect()
}
struct Maps {
    d: Dict,
    inv: [usize; 96],
    comp: [[usize; 96]; 96],
}
impl Maps {
    fn new() -> Self {
        let mut d = Dict::new();
        let comp = std::array::from_fn::<_, 96, _>(|i| {
            std::array::from_fn::<usize, 96, _>(|j| {
                let g = d
                    .maps
                    .iter()
                    .position(|p| {
                        d.maps[j % 48]
                            .iter()
                            .enumerate()
                            .all(|(z, &t)| d.maps[i % 48][t as usize] == p[z])
                    })
                    .unwrap();
                g + 48 * ((i / 48) ^ (j / 48))
            })
        });
        let inv = std::array::from_fn(|i| comp[i].iter().position(|&x| x == 0).unwrap());
        d.inv.push(BL);
        d.rev.push(BL);
        for p in &mut d.maps {
            p.push(BL);
        }
        Self { d, inv, comp }
    }
    #[inline]
    fn act(&self, mut x: Key, g: usize) -> Key {
        if g >= 48 {
            x.swap(0, 2);
            x.swap(3, 5);
            x = x.map(|u| self.d.rev[u as usize]);
        }
        x.map(|u| self.d.maps[g % 48][u as usize])
    }
}
struct Owner {
    shift: i64,
    tag: i32,
    data: Vec<u16>,
}
#[derive(Clone, Copy)]
struct Slot {
    e: Key,
    prev: usize,
    next: usize,
    owner: usize,
}
impl Slot {
    fn marked(self) -> bool {
        self.e[2] == BL
    }
}
fn catalogue(chart: &Maps, dir: &str) -> (Vec<Owner>, Vec<Slot>) {
    let mut owners = Vec::new();
    let mut slots = vec![];
    for (i, s) in rows(dir, "below").chain(rows(dir, "high.txt")).enumerate() {
        let l = vals(&s);
        let data = l[5..].iter().map(|&x| x as u16).collect::<Vec<_>>();
        let n = data.len() / 2;
        let base = slots.len();
        if i == TURNS {
            assert_eq!(base, LOW);
        }
        assert_eq!(2 * n, data.len());
        let t = |j: usize| data[2 * (j % n)];
        let y = |j: usize| data[2 * (j % n) + 1];
        for j in 0..n {
            let r = j + n - 1;
            let e = [
                if y(r) == BL { BL } else { t(r) },
                t(j),
                if y(j) == BL { BL } else { t(j + 1) },
                y(j),
                chart.d.inv[t(j) as usize],
                chart.d.inv[y(r) as usize],
            ];
            slots.push(Slot {
                e,
                prev: base + r % n,
                next: base + (j + 1) % n,
                owner: i,
            });
        }
        owners.push(Owner {
            data,
            tag: l[1] as i32,
            shift: l[0],
        });
    }
    assert_eq!((slots.len(), owners.len()), (LOW + 3463089, TURNS + 542030));
    (owners, slots)
}
fn contacts(profile: &str, slots: &[Slot], maps: &Maps) -> (Vec<[u32; 3]>, usize) {
    let data = std::fs::read(format!("{profile}/wide.edges")).unwrap();
    let mut edges = data
        .chunks_exact(12)
        .skip(1)
        .map(|r| {
            std::array::from_fn(|i| u32::from_le_bytes(r[4 * i..4 * i + 4].try_into().unwrap()))
        })
        .collect::<Vec<_>>();
    drop(data);
    assert_eq!(edges.len(), 28997079);
    assert_eq!(edges[0], [0; 3]);
    let ll = edges.len();
    // Generate all compatible low/high contacts directly by expanding
    // every high slot in all 96 charts. No stored match table is used.
    let mut want = HashMap::<Key, Vec<u32>>::new();
    for (i, s) in slots[..LOW].iter().enumerate() {
        if s.e[0] == BL || s.e[2] == BL {
            want.entry(x(s.e)).or_default().push(i as u32);
        }
    }
    for j in LOW..slots.len() {
        let b = slots[j].e;
        if b[0] != BL && b[2] != BL {
            continue;
        }
        for h in 0..96 {
            if let Some(v) = want.get(&maps.act(b, h)) {
                for &i in v {
                    let e = slots[i as usize].e;
                    let flags = u32::from(e[0] == BL) + 2 * u32::from(e[2] == BL);
                    edges.push([i, j as u32, 8 * h as u32 + flags]);
                }
            }
        }
    }
    assert_eq!(edges.len() - ll, 39990767);
    println!(
        "Physical low-low {}, marked low-high {}.",
        ll - 1,
        edges.len() - ll
    );
    (edges, ll)
}
#[derive(Clone, Copy)]
struct Link {
    j: u32,
    g: u32,
    cost: [i64; 2],
}
fn index_links(edges: &[[u32; 3]], prices: &[[i64; 3]]) -> Vec<Vec<Link>> {
    let mut out = vec![Vec::new(); LOW];
    let mut valid = 0usize;
    for (&[i, j, h], &[x, y, z]) in edges.iter().zip(prices) {
        if x == INF {
            continue;
        }
        out[i as usize].push(Link {
            j,
            g: h / 8,
            cost: [z - 2 * x, z - 2 * y],
        });
        valid += 1;
    }
    for r in &out {
        assert!(r.windows(2).all(|w| (w[0].j, w[0].g) < (w[1].j, w[1].g)));
    }
    assert_eq!(valid, 34511406);
    println!("Eligible low-high {valid}.");
    out
}
#[derive(Clone, Copy)]
struct Arm {
    slot: u32,
    code: u32,
    chart: u8,
    side: u8,
    selected: bool,
    token: u32,
    half: i64,
    old: i64,
    bill: i64,
    grant: i64,
}
fn arms(
    maps: &Maps,
    slots: &[Slot],
    edges: &[[u32; 3]],
    prices: &[[i64; 3]],
    live: &[bool],
    lv: &[i64],
    folder: &str,
) -> (Vec<[Vec<Arm>; 2]>, HashMap<Key, u32>) {
    let mut toll = HashMap::new();
    for l in rows(folder, "pairs.txt") {
        let q = vals(&l);
        toll.insert([q[0] as u32, q[1] as u32, q[2] as u32], q[3]);
    }
    let mut count = 0;
    let mut tab = vec![[vec![], vec![]]; LOW];
    let mut atoms = HashMap::new();
    for (k, (&[a, b, w], &charges)) in edges.iter().zip(prices).enumerate().skip(1) {
        if w & 3 == 0 || charges[0] == INF {
            continue;
        }
        let g = (w / 8) as usize;
        let fee = toll.get(&[a, b, g as u32]).copied().unwrap_or(0);
        for bit in 0..2 {
            if w & (2 >> bit) == 0 {
                continue;
            }
            // Traverse the raw side in its first frame. Its turn is
            // the start of a left arm when after, of a right arm when before.
            let signs = [bit, bit ^ usize::from(g < 48)];
            for u in 0..2 {
                if u == 1 && a == b && maps.inv[g] == g {
                    continue;
                }
                let r = signs[u];
                let i = [a, b][u] as usize;
                let j = [b, a][u] as usize;
                let h = if u == 0 { g } else { maps.inv[g] };
                let center = if r == 0 { i } else { slots[i].prev };
                let turn = if signs[1 - u] == 0 { j } else { slots[j].prev };
                let end = if turn == j { slots[j].next } else { turn };
                assert!(slots[center].marked() && slots[turn].marked());
                assert_eq!(x(slots[i].e), maps.act(slots[j].e, h));
                let atom = maps.act(slots[end].e, h);
                let num = atoms.len() as u32;
                let token = *atoms.entry(atom).or_insert(num);
                let duty = lv[turn] + if bit == 0 { fee } else { -fee };
                tab[center][r].push(Arm {
                    slot: end as u32,
                    code: (2 * k + u) as u32,
                    chart: h as u8,
                    side: u8::from(turn != end),
                    selected: live[slots[j].owner],
                    token,
                    half: (lv[turn].max(0) + 1) / 2,
                    old: charges[bit],
                    bill: charges[2] - 2 * (charges[bit] + UNIT * duty),
                    grant: charges[2],
                });
                count += 1;
            }
        }
    }
    println!("Oriented arms {count}, endpoint records {}.", atoms.len());
    assert_eq!(count, 13811017);
    (tab, atoms)
}
fn highs(slots: &[Slot], maps: &Maps, atoms: &HashMap<Key, u32>) -> HashMap<[u32; 2], Vec<u32>> {
    let mut out = HashMap::<[u32; 2], Vec<u32>>::new();
    let mut count = 0u64;
    for i in LOW..slots.len() {
        if !slots[i].marked() {
            continue;
        }
        let a = slots[i].e;
        let b = slots[slots[i].next].e;
        for g in 0..96 {
            let (a, b) = if g < 48 { (a, b) } else { (b, a) };
            // The first high slot is opposite the right low. The
            // second is opposite the left low. Flip order on reflection.
            if let Some(&r) = atoms.get(&x(maps.act(a, g))) {
                if let Some(&l) = atoms.get(&x(maps.act(b, g))) {
                    out.entry([l, r]).or_default().push((128 * i + g) as u32);
                    count += 1;
                }
            }
        }
    }
    println!(
        "Retained literal high pairs {}, charted positions {count}.",
        out.len()
    );
    out
}
struct Scan<'a> {
    maps: &'a Maps,
    slots: &'a [Slot],
    links: &'a [Vec<Link>],
    hi: HashMap<[u32; 2], Vec<u32>>,
    donors: Vec<i64>,
    live: &'a [bool],
    lv: Vec<i64>,
    hot: &'a [bool],
    price: prices::WPrices,
    ledger: ledger::Marked,
    keys: Vec<Key>,
}
fn side(records: &[Vec<Link>], m: &Maps, arm: &Arm, j: usize, g: usize) -> Option<i64> {
    let i = arm.slot as usize;
    let chart = m.comp[m.inv[arm.chart as usize]][g] as u32;
    let k = records[i]
        .binary_search_by_key(&(j as u32, chart), |q| (q.j, q.g))
        .ok()?;
    Some(records[i][k].cost[arm.side as usize])
}
impl Scan<'_> {
    fn check(&self, i: usize, left: &[Arm], right: &[Arm], cnt: &mut [u64; 9]) {
        let owner = self.slots[i].owner;
        let live = self.live[owner];
        for l in left {
            for r in right {
                if live && l.selected && r.selected {
                    cnt[0] += 1;
                    continue;
                }
                cnt[1] += 1;
                let (p, q) = (l.code as usize, r.code as usize);
                let high = self.price.required(i, p, q, false);
                if high > 0 {
                    cnt[2] += 1;
                    if let Some(links) = self.hi.get(&[l.token, r.token]) {
                        let mut matched = false;
                        for &id in links {
                            let j = (id / 128) as usize;
                            let g = (id % 128) as usize;
                            let k = self.slots[j].next;
                            let (a, b) = if g < 48 { (k, j) } else { (j, k) };
                            let Some(x) = side(self.links, self.maps, l, a, g) else {
                                continue;
                            };
                            let Some(y) = side(self.links, self.maps, r, b, g) else {
                                continue;
                            };
                            cnt[3] += 1;
                            matched = true;
                            // Any specified donor is compared only against
                            // the already subtracted scheduled grant.
                            assert!(
                                !self.price.targeted(i, p, q),
                                "positive scheduled need {i} {p} {q}"
                            );
                            let spare = if self.slots[j].owner == TURNS + 199323 {
                                0
                            } else {
                                l.half + r.half
                            };
                            let h = self.donors[j - LOW];
                            let res = (l.bill + r.bill + x + y).div_euclid(2 * UNIT) - self.lv[i];
                            let used = PRIME + h.min(547 - res);
                            let grant = (547 + spare - used).max(0);
                            assert!(
                                high <= SCALE * i128::from(grant),
                                "H {i} {p} {q} {j} {g}: {high} versus {grant}"
                            );
                        }
                        if matched {
                            cnt[4] += 1;
                        }
                    }
                }
                let need = self.price.required(i, p, q, true);
                if need <= 0 {
                    continue;
                }
                cnt[5] += 1;
                let u = self.keys[r.token as usize];
                let v = x(self.keys[l.token as usize]);
                if !self.ledger.fits(u, v) {
                    cnt[6] += 1;
                    continue;
                }
                cnt[7] += 1;
                let key = [x(self.slots[i].e), self.slots[self.slots[i].next].e, u, v];
                let active = [
                    self.hot[owner],
                    self.hot[self.slots[r.slot as usize].owner],
                    false,
                    self.hot[self.slots[l.slot as usize].owner],
                ];
                let offer = self
                    .ledger
                    .exterior(key, active, [l.old, r.old], l.grant + r.grant);
                assert!(need <= offer, "E {i} {p} {q} need {need} offer {offer}");
                cnt[8] += 1;
            }
        }
    }
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    let [dir, profile, jobs] = &args[1..] else {
        panic!("usage: catalogue profile workers")
    };
    let jobs = jobs.parse::<usize>().unwrap();
    assert!((1..=32).contains(&jobs));
    let maps = Maps::new();
    let (owners, slots) = catalogue(&maps, dir);
    let ls = rows(profile, "selected.txt")
        .map(|l| l.parse::<usize>().unwrap())
        .collect::<HashSet<_>>();
    assert_eq!(ls.len(), 14004);
    assert!(ls.iter().all(|i| *i < TURNS));
    assert_eq!(
        std::fs::read(format!("{profile}/wide.rows")).unwrap(),
        std::fs::read(format!("{dir}/below")).unwrap()
    );
    let live = (0..TURNS).map(|i| ls.contains(&i)).collect::<Vec<_>>();
    let lv = rows(profile, "slots.txt")
        .map(|l| vals(&l)[0])
        .collect::<Vec<_>>();
    assert_eq!(lv.len(), LOW);
    let donors = rows(dir, "donor.txt")
        .map(|l| l.parse::<i64>().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(donors.len(), 3463089);
    let hot = owners.iter().map(|v| v.tag >= 0).collect::<Vec<_>>();
    let (edges, ll) = contacts(profile, &slots, &maps);
    let values = ledger::evaluate(dir, &owners, &edges, jobs);
    let (tab, atoms) = arms(
        &maps,
        &slots,
        &edges[..ll],
        &values[..ll],
        &live,
        &lv,
        profile,
    );
    let links = index_links(&edges[ll..], &values[ll..]);
    drop(values);
    drop(edges);
    let hi = highs(&slots, &maps, &atoms);
    let mut keys = vec![[BL; 6]; atoms.len()];
    for (k, id) in atoms {
        keys[id as usize] = k;
    }
    let ledger = ledger::Marked::make(dir, &owners);
    drop(owners);
    let price = prices::WPrices::load(profile);
    let mut list = tab
        .iter()
        .enumerate()
        .filter_map(|(i, [l, r])| {
            if !l.is_empty() && !r.is_empty() {
                Some((l.len() * r.len(), i))
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    list.sort_unstable_by(|a, b| b.cmp(a));
    let pairs = list.iter().map(|i| i.0).sum::<usize>();
    assert_eq!(pairs, 1444721040);
    println!("Centers {}, total pairs {pairs}.", list.len());
    let run = Scan {
        maps: &maps,
        slots: &slots,
        links: &links,
        hi,
        donors,
        live: &live,
        lv,
        hot: &hot,
        price,
        ledger,
        keys,
    };
    let cursor = AtomicUsize::new(0);
    let mut counts = [0u64; 9];
    std::thread::scope(|scope| {
        let tasks = (0..jobs)
            .map(|_| {
                scope.spawn(|| {
                    let mut cnt = [0u64; 9];
                    loop {
                        let j = cursor.fetch_add(1, Ordering::Relaxed);
                        if j >= list.len() {
                            break;
                        }
                        if j % 4000 == 0 {
                            eprintln!("group {j}");
                        }
                        let i = list[j].1;
                        run.check(i, &tab[i][0], &tab[i][1], &mut cnt);
                    }
                    cnt
                })
            })
            .collect::<Vec<_>>();
        for h in tasks {
            for (k, v) in h.join().unwrap().into_iter().enumerate() {
                counts[k] += v;
            }
        }
    });
    assert_eq!([counts[0], counts[1]], [10055267, 1434665773]);
    println!("All selected {}, other raw pairs {}.", counts[0], counts[1]);
    println!(
        "H positive {}, actual completions {}, pairs with matches {}.",
        counts[2], counts[3], counts[4]
    );
    println!(
        "E positive {}, invalid windows {}, compatible {}, passed {}.",
        counts[5], counts[6], counts[7], counts[8]
    );
    println!("PASS");
}
