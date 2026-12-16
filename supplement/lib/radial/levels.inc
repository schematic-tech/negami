use std::collections::{BTreeMap, BTreeSet};
const NSLOT: u32 = 654907;
const INV: u32 = u32::MAX;
const BLANK: E = [BL; 6];
#[derive(Clone, Default)]
struct Level {
    u: u32,
    j: u32,
    slot: u32,
    g: u8,
}
#[derive(Default)]
struct Entries {
    ordinary: [HashMap<E, u32>; 2],
    wild: [u32; 2],
    exact: HashMap<(u32, u8, u8), u32>,
    grouped: HashMap<[E; 2], u32>,
    mixed: [HashMap<E, u32>; 2],
    supplemental: HashMap<(u32, u8, u8), Vec<u32>>,
    synthetic: [HashMap<E, u32>; 2],
}
struct Setup {
    chart: Charts,
    low: Vec<E>,
    high: Vec<Vec<E>>,
    names: Vec<u32>,
    data: Vec<Entries>,
    fee: Vec<i64>,
    jfee: Vec<i64>,
    pfee: Vec<i64>,
    d: i64,
    active: Vec<bool>,
    q: HashMap<u32, u32>,
    n: Nat,
}
impl Setup {
    fn new() -> Self {
        let chart = Charts::new();
        let n = Nat::make();
        let names = n.selected.iter().map(|&v| v as u32).collect::<Vec<_>>();
        let data = (0..NSLOT)
            .map(|_| Entries {
                wild: [INV; 2],
                ..Default::default()
            })
            .collect::<Vec<_>>();
        let mut low = vec![];
        for row in input("below") {
            let d = row[5..].iter().map(|&x| x as u16).collect::<Vec<_>>();
            for i in 0..d.len() / 2 {
                low.push(record(&chart, &d, i));
            }
        }
        let mut high = vec![];
        for row in input("high.txt") {
            let d = row[5..].iter().map(|&x| x as u16).collect::<Vec<_>>();
            let v = (0..d.len() / 2)
                .map(|i| record(&chart, &d, i))
                .collect::<Vec<_>>();
            high.push(v);
        }
        let fee = vec![0i64; 13300000];
        let jfee = vec![0i64; 7200000];
        let mut active = vec![false; NSLOT as usize];
        for &i in &names {
            active[i as usize] = true;
        }
        let mut z = Self {
            chart,
            low,
            high,
            names,
            data,
            fee,
            jfee,
            pfee: vec![0; 9000000],
            d: 0,
            active,
            q: HashMap::new(),
            n,
        };
        let mut seen = 0;
        let mut seenentry = HashSet::new();
        let mut levels = lines(ROOT, "values.txt");
        z.d = levels.next().unwrap().parse::<i64>().unwrap();
        assert!(z.d > 0);
        for text in levels {
            let mut v = text.split_ascii_whitespace();
            let ty = v.next().unwrap();
            let id = v.next().unwrap().parse::<U>().unwrap();
            let val = v.next().unwrap().parse::<i64>().unwrap();
            assert!(val.unsigned_abs() <= 3_069_697_215_286_560);
            assert!(seenentry.insert((ty.as_bytes()[0], id)) && v.next().is_none());
            match ty {
                "V" => {
                    z.fee[id] = val;
                }
                "v" => {
                    z.pfee[id] = val;
                }
                "J" => {
                    z.jfee[id] = val;
                }
                _ => panic!(),
            };
            seen += 1;
        }
        drop(seenentry);
        let mut nv = 0usize;
        let mut nj = 0usize;
        for text in lines(".", "parts.txt") {
            let s = text.replace(['[', ']', ','], " ");
            let t = s
                .split_ascii_whitespace()
                .map(|q| q.parse::<i32>().unwrap())
                .collect::<Vec<_>>();
            let id = t[0] as u32;
            let r = t[1] as U;
            let h = usize::from(t[2] > 0);
            let e: E = std::array::from_fn(|i| t[i + 3] as u16);
            if e == BLANK {
                assert_eq!(z.data[r].wild[h], INV);
                z.data[r].wild[h] = id;
            } else {
                assert!(z.data[r].ordinary[h].insert(e, id).is_none());
            }
            nv += 1;
        }
        let mut mult = 0;
        for text in lines(".", "levels.txt") {
            let mut t = text
                .split_ascii_whitespace()
                .take(5)
                .map(|v| v.parse::<u32>().unwrap());
            let [id, i, h, k, g] = std::array::from_fn(|_| t.next().unwrap());
            let r = &z.high[h as U];
            let k = k as usize;
            let g = g as u8;
            assert_eq!(z.chart.act(r[k], g), x(z.low[i as U]));
            let e = z.seen(h as U, k, g);
            let b = &mut z.data[i as U];
            assert!(b.exact.insert((h, k as u8, g), id).is_none());
            if let Some(_) = b.grouped.insert(e, id) {
                mult += 1;
                b.grouped.insert(e, INV);
            }
            nj += 1;
        }
        for text in lines(ROOT, "updates.txt") {
            let s = text.replace(['[', ']', ','], " ");
            let mut t = s.split_ascii_whitespace();
            let ty = t.next().unwrap();
            let t = t.map(|v| v.parse::<i32>().unwrap()).collect::<Vec<_>>();
            if ty == "Q" {
                assert!(z.q.insert(t[1] as u32, t[0] as u32).is_none());
            } else {
                assert_eq!(ty, "I");
                let id = t[0] as u32;
                let i = t[1] as usize;
                let h = usize::from(t[2] > 0);
                let e: E = std::array::from_fn(|k| t[k + 3] as u16);
                assert_ne!(e, BLANK, "I entries specify a record");
                assert!(z.data[i].mixed[h].insert(e, id).is_none());
            }
        }
        let mut input = [0usize; 4];
        for &i in &z.names {
            let a = &z.data[i as U];
            input[usize::from(a.wild[0] == INV) + 2 * usize::from(a.wild[1] == INV)] += 1;
        }
        assert_eq!(
            (nv, nj, z.q.len(), input[0]),
            (1857521, 1144978, 68340, 87243)
        );
        println!(
            "catalogue {} {} {} levels {seen} named{nv} J{nj} mult{mult} forks{} wildcard{input:?}",
            z.names.len(),
            z.low.len(),
            z.high.len(),
            z.q.len()
        );

        let mut overlap = 0;
        for row in crate::input("literal.txt") {
            let [id, i, h, k, g] = std::array::from_fn(|i| row[i] as usize);
            let e = z.chart.act(z.high[h][k], g as u8);
            assert_eq!(e, x(z.low[i]));
            assert!(z.active[i] && id >= 3000000);
            let key = (h as u32, k as u8, g as u8);
            let b = &mut z.data[i];
            assert!(!b.exact.contains_key(&key));
            let p = b.supplemental.entry(key).or_default();
            overlap += usize::from(!p.is_empty());
            p.push(id as u32);
        }
        for name in ["synthetic.txt", "passive.txt"] {
            let syn = name.starts_with("s");
            for txt in lines(".", name) {
                let line = txt.replace(['[', ']', ','], " ");
                let mut u = line
                    .split_ascii_whitespace()
                    .map(|s| s.parse::<usize>().unwrap());
                let [id, i, t] = std::array::from_fn(|_| u.next().unwrap());
                let e = std::array::from_fn(|_| u.next().unwrap() as u16);
                assert!(u.next().is_none());
                assert_eq!(syn, z.active[i]);
                let b = &mut z.data[i];
                if syn {
                    assert_ne!(e, BLANK, "synthetic entries specify a record");
                    assert!((2000000..3000000).contains(&id));
                    assert!(b.synthetic[t].insert(e, id as u32).is_none());
                } else {
                    assert!(!z.n.q[i] && !z.n.q[z.n.prev[i]]);
                    if e == BLANK {
                        assert_eq!(b.wild[t], INV);
                        b.wild[t] = id as u32;
                        if t == 0 {
                            assert_eq!(id, 2 * i);
                            z.names.push(i as u32);
                        }
                    } else {
                        assert!(b.ordinary[t].insert(e, id as u32).is_none());
                    }
                }
            }
        }
        for &i in &z.names {
            assert!(!z.data[i as usize].wild.contains(&INV), "{i}");
        }
        println!("active {} with O, overlap {overlap}", z.names.len());
        z
    }
    fn seen(&self, h: usize, k: usize, g: u8) -> [E; 2] {
        let r = &self.high[h];
        let n = r.len();
        let mut a = [
            self.chart.act(r[(k + 1) % n], g),
            self.chart.act(r[(k + n - 1) % n], g),
        ];
        if g >= 48 {
            a.swap(0, 1);
        }
        a
    }
    fn index(&self) -> HashMap<E, Vec<(u32, u8)>> {
        let mut out = HashMap::<E, Vec<(u32, u8)>>::new();
        for &u in &self.names {
            for g in 0..96 {
                out.entry(self.chart.act(x(self.low[u as U]), self.chart.inv[g]))
                    .or_default()
                    .push((u, g as u8));
            }
        }
        out
    }
    fn visit<F: FnMut(u32, u32, u8, u8, [E; 2])>(&self, mut run: F) {
        let q = self.index();
        for (id, row) in self.high.iter().enumerate() {
            for (k, e) in row.iter().enumerate() {
                if let Some(opts) = q.get(e) {
                    for &(u, g) in opts {
                        run(u, id as u32, k as u8, g, self.seen(id, k, g));
                    }
                }
            }
        }
    }
    fn at(&self, i: u32, side: usize, e: E) -> u32 {
        let r = &self.data[i as usize];
        r.ordinary[side].get(&e).copied().unwrap_or(INV)
    }
    fn cost(&self, k: u32) -> i64 {
        self.fee[k as usize]
    }
    fn jcost(&self, k: u32) -> i64 {
        self.jfee[k as usize]
    }
}

struct Tables {
    a: HashSet<[u16; 3]>,
    b: HashSet<[u16; 4]>,
}

impl Tables {
    fn new(c: &Charts) -> Self {
        let mut a = HashSet::new();
        for &[s, t, u] in support::pricer::prepare().terms() {
            for k in [[s, t, u], [u, t, s].map(|j| c.d.rev[j as usize])] {
                for g in 0..48 {
                    a.insert(k.map(|z| c.d.maps[g][z as usize]));
                }
            }
        }
        assert_eq!(a.len(), 1200816);
        let b = four::prepare().terms().iter().copied().collect();
        Self { a, b }
    }
    fn turn(&self, c: &Charts, u: E, v: E) -> bool {
        if u[3] != BL && v[2] != BL {
            let terms = [u[3], u[4], u[5], v[2]];
            let rev = [v[2], u[5], u[4], u[3]].map(|s| c.d.rev[s as usize]);
            [terms, rev].into_iter().any(|t| {
                c.min[t[0] as usize].iter().any(|&g| {
                    self.b
                        .contains(&t.map(|z| c.d.maps[g as usize][z as usize]))
                })
            })
        } else if u[3] != BL {
            self.a.contains(&[u[3], u[4], u[5]])
        } else if v[2] != BL {
            self.a.contains(&[u[4], u[5], v[2]])
        } else {
            true
        }
    }
    fn triple(&self, c: &Charts, u: E, v: E, w: E) -> bool {
        u[0] == BL || self.turn(c, u, v) && self.turn(c, v, w) && self.turn(c, w, u)
    }
    fn rad(&self, c: &Charts, e: E, prev: E, next: E, back: E, onward: E) -> bool {
        self.triple(c, x(e), next, x(back)) && self.triple(c, e, onward, x(prev))
    }
}

const K: usize = 8;
#[derive(Copy, Clone, Debug, Default)]
struct Top {
    val: i64,
    id: u32,
    total: usize,
}
impl Top {
    fn push(&mut self, key: u32, q: i64) {
        if self.total == 0 || self.val < q {
            self.val = q;
            self.id = key;
        }
        self.total += 1;
    }
}
const JBASE: u32 = 20_000_000;
const PBASE: u32 = 30_000_000;
impl Setup {
    fn price(&self, k: u32) -> i64 {
        if k == INV {
            return 0;
        }
        if k >= PBASE {
            self.pfee[(k - PBASE) as usize]
        } else if k >= JBASE {
            self.jfee[(k - JBASE) as usize]
        } else {
            self.fee[k as usize]
        }
    }
    fn levels(&self, u: u32, h: u32, k: u8, g: u8, es: [E; 2]) -> [[Top; K]; 2] {
        let i = u as usize;
        let d = &self.data[i];
        let exact = d.exact.get(&(h, k, g)).copied();
        let grouped = d.grouped.get(&es).copied().filter(|&v| v != INV);
        let other = d.supplemental.get(&(h, k, g));
        let mut out = [[Top::default(); K]; 2];
        for t in 0..2 {
            let side = &mut out[t];
            let s = if t == 0 { 1 } else { -1 };
            for v in [d.ordinary[t].get(&es[t]).copied().unwrap_or(INV), d.wild[t]] {
                if v == INV {
                    continue;
                }
                if !self.active[i] {
                    side[0].push(v + PBASE, s * self.price(v + PBASE));
                    continue;
                }
                side[0].push(v, s * self.price(v));
                if let Some(&j) = self.q.get(&v) {
                    side[1].push(j + JBASE, s * self.price(j + JBASE));
                }
            }
            let mut put = |j: u32, kind: usize| side[kind].push(j + JBASE, s * self.jcost(j));
            if let Some(j) = exact {
                put(j, 2);
            } else {
                if let Some(j) = grouped {
                    put(j, 3);
                }
                if let Some(&j) = d.mixed[t].get(&x(es[t])) {
                    put(j, 4);
                }
                if let Some(extra) = other {
                    for &j in extra {
                        put(j, if j < 3002008 { 7 } else { 6 });
                    }
                }
            }
            if let Some(&j) = d.synthetic[t].get(&es[t]) {
                put(j, 5);
            }
        }
        out
    }
}
