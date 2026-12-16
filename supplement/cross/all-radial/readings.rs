//! Enumerate both exposed sides directly in each low frame. No exposure
//! list from a radial generator is an input to the enumeration.
use super::*;
use observations::Catalog;
use windows::Windows;

pub struct High {
    pub record: Vec<Record>,
    pub prev: Vec<usize>,
    pub next: Vec<usize>,
    pub tag: Vec<i32>,
    pub cap: Vec<i64>,
    start: Vec<usize>,
}
impl High {
    pub fn new(c: &Charts) -> Self {
        let mut a = Self {
            record: vec![],
            prev: vec![],
            next: vec![],
            tag: vec![],
            start: vec![],
            cap: lines("donor.txt")
                .map(|s| s.parse::<i64>().unwrap())
                .collect(),
        };
        for row in lines("high.txt") {
            let tag = row
                .split_ascii_whitespace()
                .nth(1)
                .unwrap()
                .parse()
                .unwrap();
            let r = c.owner(&row);
            let start = a.record.len();
            a.start.push(start);
            let n = r.len();
            for (k, e) in r.into_iter().enumerate() {
                a.record.push(e);
                a.prev.push(start + (k + n - 1) % n);
                a.next.push(start + (k + 1) % n);
                a.tag.push(tag);
                assert!(a.cap[start + k] >= if e[2] == BL { 9_100_000 } else { 4_100_000 });
            }
        }
        a.start.push(a.record.len());
        assert_eq!(a.start.len(), HIGH + 1);
        assert_eq!(a.cap.len(), a.record.len());
        assert_eq!(a.cap.len(), 3_463_089);
        a
    }
    fn absolute(&self, h: usize, k: usize) -> usize {
        let t = self.start[h] + k;
        assert!(t < self.start[h + 1]);
        t
    }
    fn neighbors(&self, c: &Charts, spoke: usize, g: usize) -> [Record; 2] {
        let mut flanks = [self.next[spoke], self.prev[spoke]];
        if g >= 48 {
            flanks.swap(0, 1);
        }
        flanks.map(|i| c.act(g, self.record[i]))
    }
}

type Lookup = HashMap<(u8, usize, u32), i64>;
// Names in a double literal entry refer to the same high presentation.
// Transfer claims on either name to the last (price-bearing) name.
fn links(aliases: &HashMap<u32, u32>) -> Lookup {
    let mut b = HashMap::new();
    for row in lines("duty.txt").skip(1) {
        let mut f = row.split_ascii_whitespace();
        if f.next() == Some("b") {
            let key = f.next().unwrap().parse::<usize>().unwrap();
            let amount = f.next().unwrap().parse::<i64>().unwrap();
            assert!(b.insert(key, amount).is_none());
        }
    }
    let mut out = Lookup::new();
    for row in lines("active.links") {
        let mut f = row.split_ascii_whitespace();
        let id = f.next().unwrap().parse::<usize>().unwrap();
        let kind = match f.next().unwrap() {
            "P" => b'P',
            "I" => b'I',
            _ => panic!("bad claim kind"),
        };
        let side = f.next().unwrap().parse().unwrap();
        let j = f.next().unwrap().parse::<u32>().unwrap();
        assert!(f.next().is_none() && j != FREE);
        let name = aliases.get(&j).copied().unwrap_or(j);
        let x = b[&id];
        assert!(x >= 0);
        let amount = out.entry((kind, side, name)).or_default();
        *amount = (*amount).max(x);
    }
    out
}

struct Lists {
    wild: Vec<[Option<i64>; 2]>,
    ordinary: HashMap<Exposure, i64>,
    particular: HashMap<(usize, usize, usize), u32>,
    unique: HashMap<(usize, [Record; 2]), u32>,
}
fn extreme(t: usize, x: i64, y: i64) -> i64 {
    if t == 0 { x.max(y) } else { x.min(y) }
}
impl Lists {
    fn new(c: &Charts, l: &Low, h: &High, p: &Prices, names: &Catalog) -> (Self, Lookup) {
        let mut wild = vec![[None; 2]; N];
        let mut ordinary = HashMap::new();
        for file in ["parts.txt", "passive.txt", "synthetic.txt", "updates.txt"] {
            for text in lines(file) {
                if text.starts_with("Q ") {
                    continue;
                }
                let line = text.strip_prefix("I ").unwrap_or(&text);
                let (id, (u, t, r)) = exposure(line, matches!(file, "parts.txt" | "updates.txt"));
                let (r, x) = match file {
                    "parts.txt" => (r, p.v[id]),
                    "passive.txt" => (r, p.other[id]),
                    "synthetic.txt" => (r, p.j[id]),
                    _ => (exchange(r), p.j[id]),
                };
                if r == WILD {
                    assert!(wild[u][t].replace(x).is_none());
                } else {
                    let y = ordinary.entry((u, t, r)).or_insert(x);
                    *y = extreme(t, *y, x);
                }
            }
        }
        for (u, x) in wild.iter().enumerate() {
            assert_eq!(x.map(|y| y.is_some()), [names.enabled[u]; 2]);
        }
        let mut particular = HashMap::new();
        let mut unique = HashMap::new();
        let mut aliases = HashMap::new();
        for file in ["levels.txt", "literal.txt"] {
            for row in lines(file) {
                let [id, u, owner, k, g] = ints(&row);
                let j = u32::try_from(id).unwrap();
                let spoke = h.absolute(owner, k);
                assert_eq!(c.act(g, h.record[spoke]), exchange(l.record[u]));
                if let Some(old) = particular.insert((u, spoke, g), j) {
                    assert!(file == "literal.txt" && aliases.insert(old, j).is_none());
                }
                if file == "levels.txt" {
                    unique
                        .entry((u, h.neighbors(c, spoke, g)))
                        .and_modify(|x| *x = FREE)
                        .or_insert(j);
                }
            }
        }
        assert_eq!(aliases.len(), 18);
        (
            Self {
                wild,
                ordinary,
                particular,
                unique,
            },
            links(&aliases),
        )
    }

    fn level(&self, u: usize, t: usize, r: Record) -> i64 {
        let basic = self.wild[u][t].unwrap();
        self.ordinary
            .get(&(u, t, r))
            .map_or(basic, |&v| extreme(t, basic, v))
    }
    fn name(&self, u: usize, spoke: usize, g: usize, obs: [Record; 2]) -> u32 {
        self.particular
            .get(&(u, spoke, g))
            .or_else(|| self.unique.get(&(u, obs)))
            .copied()
            .unwrap_or(FREE)
    }
}

#[derive(Clone, Copy)]
pub struct Sight {
    // The native high turn, then the chart into this low frame.
    code: u32,
    pub name: u32,
    pub value: i64,
}
impl Sight {
    pub fn position(self) -> usize {
        (self.code / 96) as usize
    }
    pub fn chart(self) -> usize {
        (self.code % 96) as usize
    }
}
pub struct Group {
    pub record: Record,
    range: std::ops::Range<u32>,
    pub ordinary: i64,
    pub paired: i64,
}
pub struct Side {
    pub groups: Box<[Group]>,
    data: Box<[Sight]>,
    pub ordinary: Option<i64>,
    pub paired: Option<i64>,
}
impl Side {
    fn new(mut rows: Vec<(Record, Sight, i64)>) -> Self {
        rows.sort_unstable_by_key(|(e, v, _)| (*e, v.code));
        let mut groups = vec![];
        let mut data = Vec::with_capacity(rows.len());
        let (mut ordinary, mut paired) = (None, None);
        for group in rows.chunk_by(|a, b| a.0 == b.0) {
            let start = u32::try_from(data.len()).unwrap();
            let mut prev = None;
            for &(_, s, _) in group {
                assert!(prev.is_none_or(|k| k < s.code));
                prev = Some(s.code);
                data.push(s);
            }
            let a = group.iter().map(|(_, s, _)| s.value).max().unwrap();
            let b = group.iter().map(|v| v.2).max().unwrap();
            update(&mut ordinary, a);
            update(&mut paired, b);
            groups.push(Group {
                record: group[0].0,
                range: start..u32::try_from(data.len()).unwrap(),
                ordinary: a,
                paired: b,
            });
        }
        Self {
            groups: groups.into_boxed_slice(),
            data: data.into_boxed_slice(),
            ordinary,
            paired,
        }
    }
    pub fn get(&self, e: Record) -> Option<&Group> {
        let i = self.groups.binary_search_by_key(&e, |g| g.record).ok()?;
        Some(&self.groups[i])
    }
    pub fn read(&self, g: &Group) -> &[Sight] {
        &self.data[g.range.start as usize..g.range.end as usize]
    }
    pub fn len(&self) -> usize {
        self.data.len()
    }
}
pub struct Book {
    pub side: Vec<[Side; 2]>,
    duty: Lookup,
}
struct Domain<'a> {
    c: &'a Charts,
    l: &'a Low,
    h: &'a High,
    p: &'a Prices,
    names: &'a Catalog,
    fit: &'a Windows,
    lists: &'a Lists,
    by: &'a HashMap<Record, Vec<usize>>,
}
type Extra = ((usize, usize, usize), i64);
impl Domain<'_> {
    fn slot(&self, u: usize, counts: &mut [usize; 10], extra: &mut Vec<Extra>) -> [Side; 2] {
        let e = self.l.record[u];
        let prior = exchange(self.l.record[self.l.prev[u]]);
        let following = self.l.record[self.l.next[u]];
        let enabled = self.names.enabled[u];
        let mut views = [vec![], vec![]];
        for g in 0..96 {
            let need = self.c.act(self.c.inv[g], exchange(e));
            let Some(positions) = self.by.get(&need) else {
                continue;
            };
            for &k in positions {
                counts[usize::from(!enabled)] += 1;
                let r = self.h.neighbors(self.c, k, g);
                if !self.fit.face(e, r[0], prior)
                    || !self.fit.face(exchange(e), following, exchange(r[1]))
                {
                    continue;
                }
                let mut name = FREE;
                let [lo, hi] = if !enabled {
                    counts[2] += 1;
                    [0; 2]
                } else if !self.l.selected[u] {
                    counts[3] += 1;
                    [self.lists.level(u, 0, r[0]); 2]
                } else {
                    name = self.lists.name(u, k, g, r);
                    if name != FREE {
                        counts[4] += 1;
                        [self.p.j[name as usize]; 2]
                    } else {
                        counts[5] += 1;
                        [self.lists.level(u, 0, r[0]), self.lists.level(u, 1, r[1])]
                    }
                };
                assert!(lo <= hi, "inverted ordinary levels at {u} {k} {g}");
                let mut fork = [lo, hi];
                if self.l.selected[u] {
                    for t in 0..2 {
                        if let Some(&id) = self.names.q.get(&(u, t, r[t])) {
                            fork[t] = self.p.j[id].clamp(lo, hi);
                        }
                    }
                }
                assert!(fork[0] <= hi && fork[1] >= lo);
                if fork[0] > fork[1] {
                    assert!(self.l.record[u][0] == BL && self.l.record[u][2] == BL);
                    extra.push(((k, u, g), fork[0] - fork[1]));
                    counts[6] += 1;
                }
                for t in 0..2 {
                    let pos = if (t == 1) == (g < 48) {
                        self.h.prev[k]
                    } else {
                        k
                    };
                    let value = if t == 0 { -lo } else { hi };
                    let sight = Sight {
                        code: u32::try_from(96 * pos + g).unwrap(),
                        name,
                        value,
                    };
                    views[t].push((r[t], sight, if t == 0 { -fork[t] } else { fork[t] }));
                }
            }
        }
        if !enabled {
            let marks = usize::from(e[0] == BL) + usize::from(e[2] == BL);
            counts[7 + marks] += usize::from(views[0].is_empty());
        }
        views.map(Side::new)
    }
}

impl Book {
    pub fn grant(&self, kind: u8, side: usize, name: u32) -> i64 {
        if name == FREE {
            0
        } else {
            self.duty.get(&(kind, side, name)).copied().unwrap_or(0)
        }
    }
    pub fn new(c: &Charts, l: &Low, h: &High, p: &Prices, names: &Catalog, fit: &Windows) -> Self {
        let (lists, duty) = Lists::new(c, l, h, p, names);
        let mut by = HashMap::<Record, Vec<usize>>::new();
        for (k, &e) in h.record.iter().enumerate() {
            by.entry(e).or_default().push(k);
        }
        let d = Domain {
            c,
            l,
            h,
            p,
            names,
            fit,
            lists: &lists,
            by: &by,
        };
        let all = jobs(N, 512, |range| {
            let mut tally = [0usize; 10];
            let mut excess = vec![];
            let rows = range
                .map(|i| d.slot(i, &mut tally, &mut excess))
                .collect::<Vec<_>>();
            (rows, tally, excess)
        });
        drop(by);
        drop(lists);
        let mut side = Vec::with_capacity(N);
        let mut counts = [0usize; 10];
        let mut charge = HashMap::new();
        for (mut rows, tally, excess) in all {
            side.append(&mut rows);
            for (x, z) in counts.iter_mut().zip(tally) {
                *x += z;
            }
            for (key, amount) in excess {
                assert!(charge.insert(key, amount).is_none());
            }
        }
        assert_eq!(side.len(), N);
        let n = counts[3] + counts[4] + counts[5];
        println!(
            "All H matches enabled {} disabled {} admitted enabled {n} disabled {}",
            counts[0], counts[1], counts[2]
        );
        println!(
            "Enabled rejections {} O {} S named {} S fallback {}",
            counts[0] - n,
            counts[3],
            counts[4],
            counts[5]
        );
        println!(
            "Disabled slots without a presentation by number of marks {:?}",
            &counts[7..]
        );
        let mut rows = lines("radial.qq");
        assert_eq!(rows.next().unwrap().parse::<i128>().unwrap(), D1);
        for row in rows {
            let [owner, k, u, g, z] = ints(&row);
            assert_eq!(
                charge.remove(&(h.absolute(owner, k), u, g)),
                Some(i64::try_from(z).unwrap())
            );
        }
        assert!(charge.is_empty());
        assert_eq!(fs::read("radial.qq").unwrap(), fs::read("qq.txt").unwrap());
        let mut seen = vec![0usize; 2 * N];
        let mut total = 0;
        for line in lines("radial.bands") {
            let mut f = line.split_ascii_whitespace();
            let u = f.next().unwrap().parse::<usize>().unwrap();
            let t = f.next().unwrap().parse::<usize>().unwrap();
            let e = std::array::from_fn(|_| f.next().unwrap().parse::<u16>().unwrap());
            let v = f.next().unwrap().parse::<i64>().unwrap();
            assert!(names.enabled[u] && f.next().is_none());
            let b = &side[u][t];
            let j = &mut seen[2 * u + t];
            let expected = if *j == b.groups.len() {
                (WILD, b.ordinary.unwrap_or(LOW))
            } else {
                let r = &b.groups[*j];
                (r.record, r.ordinary)
            };
            assert_eq!((e, v), expected, "band {u} {t}");
            *j += 1;
            total += 1;
        }
        let mut long = [0usize; 3];
        for i in 0..N {
            for t in 0..2 {
                let b = &side[i][t];
                if names.enabled[i] {
                    assert_eq!(seen[2 * i + t], b.groups.len() + 1);
                } else {
                    assert!(b.ordinary.unwrap_or(0) == 0 && b.paired.unwrap_or(0) == 0);
                }
                if l.record[i][2 * t] == BL {
                    let q = if !names.enabled[i] {
                        0
                    } else if b.ordinary.is_some() {
                        1
                    } else {
                        2
                    };
                    long[q] += 1;
                }
            }
        }
        assert_eq!(
            fs::read("radial.bands").unwrap(),
            fs::read("bands.txt").unwrap()
        );
        println!(
            "Exact band rows {total} and payments {} long H disabled, finite, excluded {long:?}",
            counts[6]
        );
        Self { side, duty }
    }
}
