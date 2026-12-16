//! Independent incidence and band replay for unrestricted radial levels.
//! Reading reconstruction adapted from the independent 14004 audit.
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    fs::File,
    io::{BufRead, BufReader},
};
#[allow(dead_code, unused_imports)]
#[path = "../../lib/quads/pricer.rs"]
mod four;
#[allow(dead_code)]
#[path = "../../lib/turns/support.rs"]
mod support;
const N: usize = 654907;
const B: u16 = 1296;
const WILD: [u16; 6] = [B; 6];
type E = [u16; 6];
fn exch([a, b, c, d, e, f]: E) -> E {
    [d, e, f, a, b, c]
}
fn file(s: &str) -> impl Iterator<Item = String> + use<> {
    BufReader::new(File::open(s).unwrap_or_else(|_| panic!("open {s}")))
        .lines()
        .map(Result::unwrap)
}
fn numbers(s: &str) -> Vec<i64> {
    s.split(|c: char| c != '-' && !c.is_ascii_digit())
        .filter(|t| !t.is_empty())
        .map(|v| v.parse().unwrap())
        .collect()
}
struct Reading {
    image: Vec<Vec<u16>>,
    inv: [usize; 96],
    dict: support::Dict,
    prev: Vec<usize>,
    next: Vec<usize>,
    mark: Vec<bool>,
    selected: Vec<usize>,
    low: Vec<E>,
    high: Vec<Vec<E>>,
    by_native: HashMap<E, Vec<(u32, u8)>>,
}
impl Reading {
    fn new() -> Self {
        let mut dict = support::Dict::new();
        dict.rev.push(B);
        dict.inv.push(B);
        for row in &mut dict.maps {
            row.push(B);
        }
        let image = (0..96)
            .map(|g| {
                (0..=1296)
                    .map(|x| dict.maps[g % 48][if g < 48 { x } else { dict.rev[x] as usize }])
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let product: [[usize; 96]; 96] = std::array::from_fn(|g| {
            std::array::from_fn(|h| {
                let z = (0..48)
                    .find(|&m| {
                        (0..1296).all(|t| {
                            dict.maps[m][t] == dict.maps[g % 48][dict.maps[h % 48][t] as usize]
                        })
                    })
                    .unwrap();
                z + 48 * ((g / 48) ^ (h / 48))
            })
        });
        let inv = std::array::from_fn(|g| product[g].iter().position(|&k| k == 0).unwrap());
        let owner = |s: &str| {
            let raw = s
                .split_ascii_whitespace()
                .skip(5)
                .map(|x| x.parse::<u16>().unwrap())
                .collect::<Vec<_>>();
            let n = raw.len() / 2;
            (0..n)
                .map(|j| {
                    let i = (j + n - 1) % n;
                    let k = (j + 1) % n;
                    [
                        if raw[2 * i + 1] == B { B } else { raw[2 * i] },
                        raw[2 * j],
                        if raw[2 * j + 1] == B { B } else { raw[2 * k] },
                        raw[2 * j + 1],
                        dict.inv[raw[2 * j] as usize],
                        dict.inv[raw[2 * i + 1] as usize],
                    ]
                })
                .collect::<Vec<E>>()
        };
        let allowed = file("selected.txt")
            .map(|s| s.trim().parse::<usize>().unwrap())
            .collect::<HashSet<_>>();
        let mut low = Vec::new();
        let mut next = vec![];
        let mut prev = vec![];
        let mut mark = vec![];
        let mut selected = vec![];
        for (k, row) in file("below").enumerate() {
            let v = owner(&row);
            let n = v.len();
            let base = low.len();
            for (j, &a) in v.iter().enumerate() {
                let i = low.len();
                if allowed.contains(&k) {
                    selected.push(i);
                }
                low.push(a);
                next.push(base + (j + 1) % n);
                prev.push(base + (j + n - 1) % n);
                mark.push(a[3] == B);
            }
        }
        let mut high = Vec::new();
        let mut by_native = HashMap::<E, Vec<(u32, u8)>>::new();
        for (k, row) in file("high.txt").enumerate() {
            let v = owner(&row);
            for (j, &e) in v.iter().enumerate() {
                by_native.entry(e).or_default().push((k as u32, j as u8));
            }
            high.push(v);
        }
        assert_eq!(selected.len(), 87243);
        assert_eq!(high.len(), 542030);
        assert_eq!(low.len(), N);
        Self {
            image,
            inv,
            dict,
            prev,
            next,
            mark,
            selected,
            low,
            high,
            by_native,
        }
    }
    #[inline]
    fn view(&self, g: usize, e: E) -> E {
        let mut a = e.map(|w| self.image[g][w as usize]);
        if g >= 48 {
            a.swap(0, 2);
            a.swap(3, 5);
        }
        a
    }
    fn adjacent(&self, h: usize, k: usize, g: usize) -> [E; 2] {
        let v = &self.high[h];
        let n = v.len();
        let p = self.view(g, v[(k + n - 1) % n]);
        let q = self.view(g, v[(k + 1) % n]);
        if g < 48 { [q, p] } else { [p, q] }
    }
}
type HH = (u32, u8, u8);
struct Radial {
    short: HashSet<[u16; 3]>,
    long: HashSet<[u16; 4]>,
    begin: Vec<Vec<usize>>,
}
impl Radial {
    fn new(r: &Reading) -> Self {
        let mut short = HashSet::new();
        for &[x, y, z] in support::pricer::prepare().terms() {
            for (g, w) in r.image.iter().enumerate() {
                let triple = if g < 48 { [x, y, z] } else { [z, y, x] };
                short.insert(triple.map(|v| w[v as usize]));
            }
        }
        assert_eq!(short.len(), 1_200_816);
        let long = four::prepare()
            .terms()
            .iter()
            .copied()
            .collect::<HashSet<_>>();
        let begin = (0..B as usize)
            .map(|x| {
                let best = (0..48).map(|g| r.image[g][x]).min().unwrap();
                (0..48).filter(|&g| r.image[g][x] == best).collect()
            })
            .collect();
        Self { short, long, begin }
    }
    fn check(&self, r: &Reading, w: [E; 3]) -> bool {
        if w[0][0] == B {
            return true;
        }
        (0..3).all(|j| {
            let [a, b, c, d] = [w[j][3], w[j][4], w[j][5], w[(j + 1) % 3][2]];
            match (a == B, d == B) {
                (true, true) => true,
                (true, false) => self.short.contains(&[b, c, d]),
                (false, true) => self.short.contains(&[a, b, c]),
                (false, false) => {
                    let s = [a, b, c, d];
                    let t = [d, c, b, a].map(|u| r.dict.rev[u as usize]);
                    [s, t].into_iter().any(|v| {
                        self.begin[v[0] as usize]
                            .iter()
                            .any(|&g| self.long.contains(&v.map(|x| r.image[g][x as usize])))
                    })
                }
            }
        })
    }
    fn accepts(&self, r: &Reading, i: usize, t: usize, x: E) -> bool {
        let e = r.low[i];
        let triple = if t == 0 {
            [e, x, exch(r.low[r.prev[i]])]
        } else {
            [exch(e), r.low[r.next[i]], exch(x)]
        };
        self.check(r, triple)
    }
}

#[derive(Default)]
struct Side {
    base: HashMap<E, usize>,
    extra: HashMap<E, i64>,
    synth: HashMap<E, i64>,
}
#[derive(Default)]
struct Slot {
    sides: [Side; 2],
    literal: HashMap<HH, (usize, Option<usize>)>,
    group: HashMap<[E; 2], Option<usize>>,
}
struct Prices {
    unit: i64,
    fixed: Vec<i64>,
    passive: Vec<i64>,
    j: Vec<i64>,
    replacement: HashMap<usize, i64>,
    rules: Vec<Option<Box<Slot>>>,
    order: Vec<usize>,
    selected: Vec<bool>,
}
fn plain(x: &[i64]) -> E {
    x.try_into()
        .map(|v: [i64; 6]| v.map(|w| u16::try_from(w).unwrap()))
        .unwrap()
}
impl Prices {
    fn new(r: &Reading) -> Self {
        let unit = file("values.txt").next().unwrap().parse::<i64>().unwrap();
        assert!(unit > 0);
        let mut fixed = Vec::new();
        let mut passive = Vec::new();
        let mut j = Vec::new();
        let mut seen = HashSet::new();
        for l in file("values.txt").skip(1) {
            let mut words = l.split_ascii_whitespace();
            let name = words.next().unwrap().as_bytes()[0];
            let id = words.next().unwrap().parse::<usize>().unwrap();
            let v = words.next().unwrap().parse::<i64>().unwrap();
            assert!(words.next().is_none() && seen.insert((name, id)));
            let list = match name {
                b'V' => &mut fixed,
                b'v' => &mut passive,
                b'J' => &mut j,
                _ => panic!(),
            };
            if list.len() <= id {
                list.resize(id + 1, 0)
            }
            list[id] = v;
        }
        drop(seen);
        let mut rules = std::iter::repeat_with(|| None)
            .take(N)
            .collect::<Vec<Option<Box<Slot>>>>();
        let mut selected = vec![false; N];
        let mut order = r.selected.clone();
        for &i in &order {
            selected[i] = true;
            rules[i] = Some(Box::default());
        }
        for path in ["parts.txt", "passive.txt", "synthetic.txt", "updates.txt"] {
            for s in file(path) {
                let q = numbers(&s);
                let k = q[0] as usize;
                let i = q[1] as usize;
                if path == "updates.txt" && s.starts_with("Q ") {
                    continue;
                }
                let t = if path == "parts.txt" || path == "updates.txt" {
                    usize::from(q[2] > 0)
                } else {
                    q[2] as usize
                };
                let e = plain(&q[3..]);
                assert_eq!(selected[i], path != "passive.txt");
                if path == "passive.txt" {
                    assert!(!r.mark[i] && !r.mark[r.prev[i]]);
                    if t == 0 && e == WILD {
                        assert_eq!(k, 2 * i);
                        order.push(i);
                    }
                }
                let a = &mut rules[i].get_or_insert_with(Box::default).sides[t];
                match path {
                    "synthetic.txt" => assert!(a.synth.insert(e, j[k]).is_none()),
                    "updates.txt" => assert!(a.extra.insert(exch(e), j[k]).is_none()),
                    _ => assert!(a.base.insert(e, k).is_none()),
                }
            }
        }
        let mut replacement = HashMap::new();
        for s in file("updates.txt").filter(|x| x.starts_with("Q ")) {
            let parts = numbers(&s);
            assert!(
                replacement
                    .insert(parts[1] as usize, j[parts[0] as usize])
                    .is_none()
            );
        }
        let mut overlaps = 0;
        for source in ["levels.txt", "literal.txt"] {
            for l in file(source) {
                let n = numbers(&l);
                let [v, i, h, k, g] = std::array::from_fn(|j| n[j] as usize);
                assert!(selected[i]);
                assert_eq!(r.view(g, r.high[h][k]), exch(r.low[i]));
                let a = rules[i].as_mut().unwrap();
                let key = (h as u32, k as u8, g as u8);
                if source == "levels.txt" {
                    assert!(a.literal.insert(key, (v, None)).is_none());
                    let w = r.adjacent(h, k, g);
                    a.group
                        .entry(w)
                        .and_modify(|opt| *opt = None)
                        .or_insert(Some(v));
                } else {
                    assert!(v >= 3_000_000);
                    if let Some((earlier, alias)) = a.literal.insert(key, (v, None)) {
                        assert!(earlier >= 3_000_000 && v > earlier && alias.is_none());
                        a.literal.get_mut(&key).unwrap().1 = Some(earlier);
                        overlaps += 1;
                    }
                }
            }
        }
        for &i in &order {
            let a = rules[i].as_ref().unwrap();
            assert!(a.sides.iter().all(|p| p.base.contains_key(&WILD)));
        }
        println!(
            "Selected {}, passive {}, aliases {overlaps}, denominator {unit}",
            r.selected.len(),
            order.len() - r.selected.len()
        );
        Self {
            unit,
            fixed,
            passive,
            j,
            replacement,
            rules,
            order,
            selected,
        }
    }
}
#[derive(Clone, Copy)]
struct Bounds {
    lower: i64,
    upper: i64,
    marked: [i64; 2],
    js: [Option<usize>; 2],
}
impl Prices {
    fn bounds(&self, i: usize, id: HH, obs: [E; 2], counts: &mut [usize; 8]) -> Bounds {
        let a = self.rules[i].as_ref().unwrap();
        let base = |t: usize| {
            [WILD, obs[t]]
                .into_iter()
                .filter_map(move |key| a.sides[t].base.get(&key).copied())
        };
        if !self.selected[i] {
            counts[1] += 1;
            let q = base(0).map(|j| self.passive[j]).max().unwrap();
            return Bounds {
                lower: q,
                upper: q,
                marked: [q, q],
                js: [None, None],
            };
        }
        let direct = a.literal.get(&id);
        let chosen = direct
            .map(|x| x.0)
            .or_else(|| a.group.get(&obs).copied().flatten());
        let raw = |t: usize| {
            let sign = if t == 0 { 1 } else { -1 };
            let u = &a.sides[t];
            sign * base(t)
                .map(|j| self.fixed[j])
                .chain(u.extra.get(&obs[t]).copied())
                .chain(u.synth.get(&obs[t]).copied())
                .map(|v| sign * v)
                .max()
                .unwrap()
        };
        let (lower, upper) = if let Some(v) = chosen {
            counts[2] += 1;
            (self.j[v], self.j[v])
        } else {
            counts[3] += 1;
            let l = raw(0);
            let u = raw(1);
            if l > u {
                counts[4] += 1;
                let mid = (l + u).div_euclid(2);
                (mid, mid)
            } else {
                (l, u)
            }
        };
        let marked = std::array::from_fn(|t| {
            let sign = if t == 0 { 1 } else { -1 };
            let candidate = base(t)
                .filter_map(|j| self.replacement.get(&j).copied())
                .max_by_key(|v| v * sign);
            candidate.unwrap_or([lower, upper][t]).clamp(lower, upper)
        });
        Bounds {
            lower,
            upper,
            marked,
            js: [chosen, direct.and_then(|x| x.1)],
        }
    }
}
pub fn replay() {
    let args = std::env::args().collect::<Vec<_>>();
    assert_eq!(args.len(), 3);
    std::env::set_current_dir(&args[1]).unwrap();
    let read = Reading::new();
    let prices = Prices::new(&read);
    let rad = Radial::new(&read);
    let mut bands = file(&format!("{}.bands", args[2]));
    let mut qq = BTreeMap::new();
    let mut hist = [0usize; 8];
    let mut aliases = 0;
    for &i in &prices.order {
        let mut maxima: [HashMap<E, (bool, i64)>; 2] = [HashMap::new(), HashMap::new()];
        for g in 0..96 {
            let native = read.view(read.inv[g], exch(read.low[i]));
            let Some(list) = read.by_native.get(&native) else {
                continue;
            };
            for &(h, k) in list {
                let ctx = read.adjacent(h as usize, k as usize, g);
                let id = (h, k, g as u8);
                if (0..2).any(|t| {
                    !maxima[t]
                        .entry(ctx[t])
                        .or_insert_with(|| (rad.accepts(&read, i, t, ctx[t]), i64::MIN))
                        .0
                }) {
                    hist[0] += 1;
                    continue;
                }
                hist[7] += 1;
                let price = prices.bounds(i, id, ctx, &mut hist);
                aliases += usize::from(price.js[1].is_some());
                let net = price.marked[0] - price.marked[1];
                if net > 0 {
                    assert!(read.mark[i] && read.mark[read.prev[i]] && prices.selected[i]);
                    hist[5] += 1;
                    assert!(qq.insert((h, k, i, g), net).is_none());
                }
                for (t, val) in [-price.lower, price.upper].into_iter().enumerate() {
                    let a = &mut maxima[t].get_mut(&ctx[t]).unwrap().1;
                    *a = (*a).max(val);
                }
            }
        }
        for (t, all) in maxima.into_iter().enumerate() {
            let mut m = all
                .into_iter()
                .filter_map(|(e, (_, v))| (v > i64::MIN).then_some((e, v)))
                .collect::<BTreeMap<_, _>>();
            let largest = m.values().copied().max().unwrap_or(i64::MIN);
            assert!(m.insert(WILD, largest).is_none());
            for (e, v) in m {
                let p = numbers(&bands.next().unwrap());
                assert_eq!(
                    (p[0] as usize, p[1] as usize, plain(&p[2..8]), p[8]),
                    (i, t, e, v)
                );
                hist[6] += 1;
            }
        }
    }
    assert!(bands.next().is_none());
    let mut report = file(&format!("{}.qq", args[2]));
    assert_eq!(report.next().unwrap().parse::<i64>().unwrap(), prices.unit);
    for ((h, k, i, g), net) in qq {
        assert_eq!(
            numbers(&report.next().unwrap()),
            [h as i64, k as i64, i as i64, g as i64, net]
        );
    }
    assert!(report.next().is_none());
    println!("D rejected, passive, primary, interval, midpoint, QQ, bands, admitted {hist:?}");
    println!("Admitted aliases {aliases}");
    println!("PASS");
}
