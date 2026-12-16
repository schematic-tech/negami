// Exterior and high singletons, including the low turns of long faces.
// Every ordinary amount in this checker is expressed over 2*M.
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    fs::{File, read},
    io::{BufRead, BufReader},
};
const F: usize = 654907;
const M: i128 = 179625600000;
const U: i128 = 2395008;
const D: i128 = 28800000;
const W: i128 = 2 * M;
const VS: i128 = W / D;
const BOT: i128 = -(1i128 << 120);
const MISS: i64 = i64::MIN;
type E = [u16; 6];
const NONE: E = [1296; 6];
fn read_e(v: &[u8]) -> E {
    std::array::from_fn(|j| u16::from_le_bytes(v[2 * j..2 * j + 2].try_into().unwrap()))
}
fn rev([a, b, c, d, e, f]: E) -> E {
    [d, e, f, a, b, c]
}
fn rows(file: &str) -> impl Iterator<Item = String> {
    BufReader::new(File::open(file).unwrap_or_else(|_| panic!("missing {file}")))
        .lines()
        .map(Result::unwrap)
}
fn table(file: &str, chars: &[u8]) -> HashMap<(u8, usize), i128> {
    let mut r = rows(file);
    assert_eq!(r.next().unwrap().parse::<i128>().unwrap(), D);
    let mut out = HashMap::new();
    for t in r {
        let b = t.as_bytes()[0];
        if !chars.contains(&b) {
            continue;
        }
        let mut p = t.split_ascii_whitespace().skip(1);
        let i = p.next().unwrap().parse().unwrap();
        let x = p.next().unwrap().parse::<i128>().unwrap();
        assert!(p.next().is_none());
        assert!(out.insert((b, i), x).is_none());
    }
    out
}
fn ids(file: &str) -> HashSet<usize> {
    rows(file)
        .map(|s| s.split_whitespace().next().unwrap().parse().unwrap())
        .collect()
}
fn ints(t: &str) -> Vec<i64> {
    t.split_ascii_whitespace()
        .map(|x| x.parse().unwrap())
        .collect()
}
fn i32at(b: &[u8], k: usize) -> i128 {
    i128::from(i32::from_le_bytes(b[4 * k..4 * k + 4].try_into().unwrap()))
}
fn amounts(file: &str) -> Vec<i128> {
    read(file)
        .unwrap()
        .chunks_exact(16)
        .map(|q| i128::from_le_bytes(q.try_into().unwrap()))
        .collect()
}
#[derive(Default)]
struct Audit(BTreeMap<String, (usize, i128, usize, usize)>);
impl Audit {
    fn test(&mut self, label: &str, i: usize, j: usize, margin: i128) {
        let s = self
            .0
            .entry(label.to_owned())
            .or_insert((0, i128::MAX, 0, 0));
        s.0 += 1;
        if (margin, i, j) < (s.1, s.2, s.3) {
            (s.1, s.2, s.3) = (margin, i, j);
        }
        if margin < 0 && s.0 < 200 {
            println!("failure {label} {i} {j} {margin}");
        }
    }
    fn finish(self) {
        let mut ok = true;
        for (t, (n, d, i, j)) in self.0 {
            println!("{t} {n} least {d} at {i} {j}");
            if d < 0 {
                ok = false;
            }
        }
        assert!(ok);
    }
}
type Key = (usize, usize, usize);
fn main() {
    let dir = std::env::args().nth(1).unwrap();
    std::env::set_current_dir(&dir).unwrap();
    let mut log = Audit::default();
    let selected = ids("selected.txt");
    let hot = ids("statall");
    let direct = ids("active.direct");
    assert_eq!((selected.len(), hot.len(), direct.len()), (14004, 877, 99));
    assert!(hot.is_subset(&selected));
    let mut owner = Vec::new();
    let mut nx = Vec::new();
    let mut q = Vec::new();
    let mut active = Vec::new();
    for (id, line) in rows("wide.rows").enumerate() {
        let z = ints(&line);
        let n = (z.len() - 5) / 2;
        assert_eq!(z.len(), 2 * n + 5);
        let a = nx.len();
        for j in 0..n {
            nx.push(a + (j + 1) % n);
            q.push(z[6 + 2 * j] == 1296);
            active.push(selected.contains(&id));
            owner.push(id);
        }
    }
    assert_eq!(
        (nx.len(), active.iter().filter(|&&t| t).count()),
        (F, 87243)
    );
    let x = rows("slots.txt")
        .map(|s| i128::from(ints(&s)[0]))
        .collect::<Vec<_>>();
    let y = amounts("prices.Y");
    assert_eq!((x.len(), y.len()), (F, F));
    let mut enabled = active.clone();
    let mut exact = vec![false; F];
    for t in rows("levels.txt") {
        let v = ints(&t);
        let i = v[1] as usize;
        assert!(active[i]);
        exact[i] = true;
    }
    for t in rows("passive.txt") {
        let v = ints(&t.replace(['[', ']', ','], " "));
        let i = v[1] as usize;
        assert!(!active[i]);
        if v[2] == 0 && v[3..] == [1296; 6] {
            assert!(!enabled[i]);
            enabled[i] = true;
        }
    }
    assert_eq!(enabled.iter().filter(|&&a| a).count(), 87243 + 7364);
    let mut wildcard = vec![None; 2 * F];
    let mut groups = vec![Vec::<(E, i64)>::new(); 2 * F];
    for t in rows("bands.txt") {
        let a = ints(&t);
        let i = a[0] as usize;
        let j = 2 * i + a[1] as usize;
        assert!(enabled[i]);
        let r: E = std::array::from_fn(|k| a[2 + k] as u16);
        if r == NONE {
            assert!(wildcard[j].replace(a[8]).is_none());
        } else {
            assert_ne!(a[8], MISS);
            groups[j].push((r, a[8]));
        }
    }
    for j in 0..2 * F {
        let i = j / 2;
        let group = &groups[j];
        assert!(group.windows(2).all(|t| t[0].0 < t[1].0));
        assert_eq!(
            wildcard[j],
            enabled[i].then(|| group.iter().map(|t| t.1).max().unwrap_or(MISS))
        );
    }
    let mut wild = wildcard
        .into_iter()
        .map(|v| v.unwrap_or(0))
        .collect::<Vec<_>>();
    for i in 0..F {
        if !active[i] && q[i] {
            assert!(!enabled[i] && !enabled[nx[i]]);
        }
        if !enabled[i] {
            wild[2 * i] = 0;
            wild[2 * i + 1] = 0;
        }
    }
    let read_band = |s: usize, key: E| {
        groups[s]
            .binary_search_by_key(&key, |v| v.0)
            .ok()
            .map(|j| groups[s][j].1)
    };
    let mut qr = vec![BOT; F];
    let raw = read("q1exact.bin").unwrap();
    let bonus = read("q145.bin").unwrap();
    assert_eq!(raw.len(), 8 * bonus.len());
    let mut nh = 0;
    for (j, v) in raw.chunks_exact(32).enumerate() {
        let i = u32::from_le_bytes(v[..4].try_into().unwrap()) as usize;
        if !active[i] {
            continue;
        }
        assert!(q[i]);
        let (Some(a), Some(b)) = (
            read_band(2 * i + 1, read_e(&v[4..])),
            read_band(2 * nx[i], read_e(&v[16..])),
        ) else {
            continue;
        };
        let extra = i32at(&v[28..], 0) + i32at(&bonus, j);
        qr[i] = qr[i].max((a as i128 + b as i128) * VS - extra * W);
        nh += 1;
    }
    println!(
        "ordinary enabled {} compatible marked pairs {nh}",
        enabled.iter().filter(|&&t| t).count()
    );
    drop(raw);
    let levels = table("values.txt", b"Vv");
    let lv = |c: u8, i: usize| levels.get(&(c, i)).copied().unwrap_or(0);
    let e_level = |s: usize| {
        let i = s / 2;
        let z = if active[i] {
            lv(b'V', F + i)
        } else {
            lv(b'v', 2 * i + 1)
        };
        VS * if s % 2 == 1 { z } else { -z }
    };
    let long = |s: usize| {
        if active[s / 2] {
            lv(b'V', 2 * F + s) * VS
        } else {
            33000000 * W
        }
    };
    let duty = table("duty.txt", b"be");
    let b = |kind: usize, i: usize| duty.get(&(b"be"[kind], i)).copied().unwrap_or(0) * VS;
    let mut tq = 0;
    for i in 0..F {
        if direct.contains(&i) {
            assert!(hot.contains(&owner[i]));
        } else {
            assert_eq!(b(0, 710000000 + i), 0);
        }
        for i0 in [i, nx[i]] {
            if b(0, 740000000 + i0) != 0 {
                assert!(hot.contains(&owner[i0]));
            }
        }
        if b(0, 740000000 + nx[i]) != 0 {
            assert_ne!(q[i], q[nx[i]]);
            tq += 1;
        }
        if !hot.contains(&owner[i]) {
            for k in 0..2 {
                for p in [2 * i, 2 * i + 1] {
                    assert_eq!(b(k, 210000000 + p), 0);
                }
            }
        }
    }
    println!("nonzero mixed-side corrections {tq}");
    let mut angle = vec![0; 2 * F];
    let mut seen_angular = HashSet::new();
    for l in rows("angle.fees") {
        let mut v = l.split_ascii_whitespace();
        let [i, t, p, k, r] = std::array::from_fn(|_| v.next().unwrap().parse::<usize>().unwrap());
        if p + k + r == 0 {
            let z = v.next().unwrap().parse::<i128>().unwrap();
            assert!(t < 2 && seen_angular.insert((i, t)));
            angle[2 * i + t] = 2 * z;
        }
    }
    let leg = |s: usize, kind: usize, tri: bool| {
        let i = s / 2;
        let mut r = 2060000 * W;
        if hot.contains(&owner[i]) {
            r += b(kind, i);
        } else if kind == 1 {
            r += 1657500 * W;
        }
        if kind == 0 {
            if direct.contains(&i) {
                r += b(0, 710000000 + i);
            }
            if tri {
                r -= 2 * b(0, 740000000 + i);
            }
        }
        assert_eq!(r % 2, 0);
        r / 2 - if kind == 1 { angle[s] } else { 0 }
    };
    let mut absent = Vec::new();
    for i in 0..F {
        if !q[i] {
            continue;
        }
        let a = 2 * i + 1;
        let b = 2 * nx[i];
        log.test("Long-I", i, 0, 67000000 * W - long(a) - long(b) - 2 * y[i]);
        for s in [a, b] {
            if wild[s] == MISS {
                assert!(enabled[s / 2]);
                absent.push(s);
            } else {
                log.test(
                    "Long-H",
                    s / 2,
                    s % 2,
                    long(s) + leg(s, 0, false) - VS * wild[s] as i128,
                );
            }
            log.test(
                "Long-E",
                s / 2,
                s % 2,
                long(s) + leg(s, 1, false) - e_level(s),
            );
        }
    }
    println!("long impossible sides {absent:?}");
    let reach = read("reach.bin")
        .unwrap()
        .chunks_exact(12)
        .map(read_e)
        .collect::<Vec<_>>();
    let index = reach
        .iter()
        .enumerate()
        .map(|(i, &e)| (e, i))
        .collect::<HashMap<_, _>>();
    assert_eq!(reach.len(), index.len());
    assert_eq!(reach[0], NONE);
    let other = table("wings.txt", b"ZX");
    let mut toll = HashMap::<(usize, usize), i128>::new();
    for t in rows("tt.txt") {
        let a = t.split_ascii_whitespace().collect::<Vec<_>>();
        if a[0] != "Z" || a[3] != "I" {
            continue;
        }
        let [id, slot, k, i, m] = [1, 2, 4, 5, 6].map(|j| a[j].parse::<usize>().unwrap());
        assert_eq!(owner[i], k);
        assert!(slot == 2 * i || slot == 2 * nx[i] + 1);
        let v = other.get(&(b'Z', id)).copied().unwrap_or(0);
        assert!(v >= 0);
        *toll.entry((i, m)).or_default() += v * VS;
    }
    let mut xtoll = HashMap::new();
    for t in rows("exterior.txt") {
        if !t.starts_with("X ") {
            continue;
        }
        let v = ints(&t[2..].replace(['[', ']', ',', '(', ')'], " "));
        let id = v[0] as usize;
        let s = v[1] as usize * 2 + usize::from(v[2] == 1);
        let r: E = std::array::from_fn(|j| v[j + 3] as u16);
        let p = other.get(&(b'X', id)).copied().unwrap_or(0);
        assert!(p >= 0);
        if p > 0 {
            assert!(xtoll.insert((s, r), p * VS).is_none());
        }
    }
    let mut rows_i = HashMap::<Key, i128>::new();
    for (hh, file) in [(false, "radial.iq"), (true, "radial.hh")] {
        let data = read(file).unwrap();
        assert_eq!(data.len() % 32, 0);
        for v in data.chunks_exact(32) {
            let [tag, i, m, r] = std::array::from_fn(|j| {
                u32::from_le_bytes(v[4 * j..4 * j + 4].try_into().unwrap()) as usize
            });
            if tag != 73 {
                assert!(!hh && tag == 80);
                continue;
            }
            assert_eq!(hh, !q[i] && m == 0);
            let value = i128::from_le_bytes(v[16..].try_into().unwrap());
            assert!(rows_i.insert((i, m, r), value).is_none());
        }
    }
    let ei = read("ei3exact.bin").unwrap();
    let e37 = read("e37single.bin").unwrap();
    let ee = read("ee85.bin").unwrap();
    let eh = read("oePW7.bin").unwrap();
    let hh = read("valHHfull.bin").unwrap();
    let mut marked = vec![0i64; F];
    for line in rows("e119exc.txt") {
        let v = ints(&line);
        marked[v[0] as usize] = v[1];
    }
    let single = |s: usize, kind: usize| {
        let j = s / 2;
        let on = hot.contains(&owner[j]);
        if kind == 0 {
            if !active[j] {
                assert_eq!(b(0, 600000000 + s), 0);
                return 0;
            }
            let key = if duty.contains_key(&(b'b', 600000000 + s)) {
                600000000 + s
            } else {
                210000000 + s
            };
            b(0, key) + if on { 0 } else { i32at(&eh, 58000000 + s) * W }
        } else {
            let e = i32at(&e37, s);
            if on {
                assert_eq!(e, 0);
            }
            b(1, 210000000 + s)
                + if on {
                    0
                } else {
                    (i32at(&ee, 58000000 + s) + e) * W
                }
        }
    };
    let mut stats = [0usize; 7];
    let mut fallback = [0usize; 3];
    for i in 0..F {
        let j = nx[i];
        let l = 2 * i + 1;
        let r = 2 * j;
        let mut label = String::new();
        label.push(if active[i] { 'I' } else { 'O' });
        label.push(if q[i] { '4' } else { '3' });
        let possible = enabled[i] || enabled[j];
        let es = e_level(l) != 0 || e_level(r) != 0;
        if !possible {
            fallback[if q[i] { 2 } else { usize::from(es) }] += 1;
        }
        for mask in 0usize..4 {
            let k = mask & 1;
            let h = mask >> 1;
            let ext = k + h;
            let mut net = leg(l, k, !q[i]) + leg(r, h, !q[i]) - 2 * y[i];
            let mut required = active[i];
            if q[i] {
                if mask == 0 {
                    net += (-x[i]).max(0) * W;
                } else {
                    net += (ext as i128 * (16350000 + 1030000 + 87083) - x[i]) * W;
                }
            } else {
                required |= possible || mask != 0 && es;
                net += single(l, k) + single(r, h) - toll.get(&(i, mask)).copied().unwrap_or(0);
                if (i, mask) == (34371, 2) {
                    net -= b(0, 700000000);
                }
                if (i, mask) == (20865, 1) {
                    net -= b(0, 700000001);
                }
                if ext > 0 {
                    let floor = 103 + (-x[i]).max(0);
                    let exterior = 103 + x[i].max(0);
                    let standard = if mask == 3 {
                        2 * exterior * W
                    } else {
                        (2 * 103 + x[i].max(0)).min(8200000) * M + exterior * W
                    };
                    net += (floor * W).max(standard - x[i] * W);
                    let assisted = match mask {
                        1 => marked[j] & 1 == 0,
                        2 => marked[i] & 2 == 0,
                        3 => true,
                        _ => unreachable!(),
                    };
                    let unit = 174166 + 758750 + if assisted { 1100000 } else { 0 };
                    net += (i32at(&ei, 4 * i + mask) + (ext as i128) * unit) * W;
                }
            }
            let echarge = e_level(l) * k as i128 + e_level(r) * h as i128;
            if !required {
                assert!(!possible);
                assert_eq!(echarge, 0);
                if k == 1 {
                    assert_eq!(e_level(l), 0);
                }
                if h == 1 {
                    assert_eq!(e_level(r), 0);
                }
                if !q[i] && mask == 0 {
                    let z = i64::from_le_bytes(hh[i * 8..i * 8 + 8].try_into().unwrap()) as i128;
                    net += (z * (W / U)).max((103 + (-x[i]).max(0)) * W);
                }
            }
            let mut options = vec![0];
            if !q[i] && (mask == 1 || mask == 2) {
                let slot = if mask == 1 { r } else { l };
                if exact[slot / 2] && !groups[slot].is_empty() {
                    options = groups[slot]
                        .iter()
                        .map(|e| index[&rev(e.0)])
                        .collect::<Vec<_>>();
                }
            }
            for obs in options {
                let upper = if required {
                    rows_i
                        .remove(&(i, mask, obs))
                        .unwrap_or_else(|| panic!("missing I {i} {mask} {obs}"))
                } else {
                    0
                };
                if required {
                    if q[i] && mask == 0 {
                        assert_eq!(upper, qr[i]);
                    }
                    if mask == 3 {
                        assert_eq!(upper, echarge);
                    }
                    if mask == 1 || mask == 2 {
                        let s = if mask == 1 { r } else { l };
                        assert_eq!(wild[s] == MISS, upper == BOT, "mask {mask} i {i}");
                        if upper != BOT && (q[i] || !enabled[s / 2]) {
                            assert_eq!(upper, echarge + VS * wild[s] as i128);
                        }
                    }
                }
                if upper == BOT {
                    stats[0] += 1;
                    continue;
                }
                let extra = if q[i] {
                    0
                } else {
                    [(l, k), (r, h)]
                        .into_iter()
                        .filter(|e| e.1 == 1)
                        .map(|(s, _)| xtoll.get(&(s, reach[obs])).copied().unwrap_or(0))
                        .sum::<i128>()
                };
                stats[1 + if required {
                    mask
                } else {
                    4 + usize::from(q[i])
                }] += 1;
                let id = if required {
                    format!("{label}-{mask}")
                } else {
                    format!("{label}-passive")
                };
                log.test(&id, i, obs, net - extra - upper);
            }
        }
    }
    assert!(
        rows_i.is_empty(),
        "extra records {:?}",
        rows_i.keys().next()
    );
    println!("both disabled {fallback:?}");
    println!("excluded, explicit and passive {stats:?}");
    log.finish();
    println!("PASS");
}
