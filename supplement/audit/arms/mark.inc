const CAP: i64 = 15849001;
pub struct Marked {
    m: Map,
    q: Terms,
    path: Path,
    f: Offers,
    hot: HashSet<Angle>,
    cheap: HashMap<(Angle, bool), i64>,
    fit: HashSet<[u16; 4]>,
}
impl Marked {
    pub fn make(dir: &str, owners: &[super::Owner]) -> Self {
        let m = Map::new();
        let q = Terms::read(
            &m,
            "supplement/certificate/initial/prices.txt",
            &format!("{dir}/initial.txt"),
        );
        let path = Path::build(&m, &q);
        let f = Offers::read(&m, dir);
        let mut active = HashSet::new();
        for o in owners {
            if o.tag >= 0 {
                active.insert(o.data.clone());
            }
        }
        let mut hot = HashSet::new();
        let mut n = 0;
        let pieces = |v: &[u16]| {
            let t = v.iter().copied().step_by(2).collect::<Vec<_>>();
            let y = v.iter().copied().skip(1).step_by(2).collect::<Vec<_>>();
            wings(&m.d, &t, &y)
                .into_iter()
                .filter(|[e, _, _]| e[2] == BL)
                .map(|[e, _, w]| angle(&m, [ex(e), w]))
                .collect::<Vec<_>>()
        };
        for row in input(dir, "active") {
            let line = row.unwrap();
            let v = line
                .split_ascii_whitespace()
                .skip(2)
                .map(|x| x.parse::<u16>().unwrap())
                .collect::<Vec<_>>();
            if active.contains(&v) {
                continue;
            }
            n += 1;
            hot.extend(pieces(&v));
        }
        assert_eq!(n, 231);
        assert_eq!(active.len(), 176711);
        let mut cheap = HashMap::<(Angle, bool), i64>::new();
        let mut explicit = 0;
        for row in input(dir, "ex140.txt") {
            let line = row.unwrap();
            let mut a = line.split_ascii_whitespace();
            let z = a.next().unwrap().parse::<i64>().unwrap();
            let chosen = a.next().unwrap().parse::<i32>().unwrap() >= 0;
            let v = a
                .skip(3)
                .map(|x| x.parse::<u16>().unwrap())
                .collect::<Vec<_>>();
            let rate = z / (super::UNIT * (v.len() / 2) as i64) - 39_000_000;
            assert!(rate >= 0);
            explicit += 1;
            for p in pieces(&v) {
                if chosen {
                    assert!(hot.contains(&p));
                }
                let r = cheap.entry((p, chosen)).or_insert(CAP);
                *r = (*r).min(rate);
            }
        }
        assert_eq!(explicit, 639008);
        // Include every direct and reflected window, allowing either
        // outer position independently to be blank in the query.
        let mut fit = HashSet::new();
        for &[a, b, c, d] in four::prepare().terms() {
            for p in [[a, b, c, d], [BL, b, c, d], [a, b, c, BL], [BL, b, c, BL]] {
                fit.insert(p);
            }
        }
        println!(
            "Additional active {n}, active marked signatures {}, exterior keys {}, windows {}.",
            hot.len(),
            cheap.len(),
            fit.len()
        );
        Self {
            m,
            q,
            path,
            f,
            hot,
            cheap,
            fit,
        }
    }
    pub fn fits(&self, u: Key, v: Key) -> bool {
        let raw = [u[3], u[4], v[1], v[2]];
        for g in 0..96 {
            let mut t = raw;
            if g >= 48 {
                t.reverse();
            }
            t = t.map(|i| {
                if i == BL {
                    BL
                } else {
                    let j = if g >= 48 { self.m.d.rev[i as usize] } else { i };
                    self.m.d.maps[g % 48][j as usize]
                }
            });
            if self.fit.contains(&t) {
                return true;
            }
        }
        false
    }
    pub fn step(&self, u: Key, v: Key, h: bool) -> i64 {
        let p = angle(&self.m, [u, v]);
        base_step(&self.m, &self.q, &self.path, u, v)
            + if h {
                get(&self.f.q, p)
            } else {
                -TOLL - get(&self.f.b1, p)
            }
    }
    pub fn join(&self, w: Key, u: Key, v: Key, h: bool) -> i64 {
        let id = roleq(&self.m, [u, v, w]);
        get(&self.q.zz, id) + if h { get(&self.f.r, id) } else { 0 }
    }
    pub fn exterior(&self, t: [Key; 4], mut warm: [bool; 4], sides: [i64; 2], paid: i64) -> i128 {
        let mut min = i128::MAX;
        let shape = angle(&self.m, [t[2], t[3]]);
        for h in [false, true] {
            if h && !self.hot.contains(&shape) {
                continue;
            }
            warm[2] = h;
            let turns =
                std::array::from_fn::<i64, 4, _>(|j| self.step(t[j], t[(j + 1) % 4], warm[j]));
            let joins = std::array::from_fn::<i64, 4, _>(|j| {
                self.join(
                    t[(j + 3) % 4],
                    t[j],
                    t[(j + 1) % 4],
                    warm[(j + 3) % 4] && warm[j],
                )
            });
            for j in 0..2 {
                assert_eq!(
                    sides[j],
                    6 * (turns[(j + 3) % 4] + turns[j] + 2 * joins[j]) - 3 * QLOSS
                );
            }
            let slack = (QLOSS - turns.iter().sum::<i64>() - joins.iter().sum::<i64>()).max(0);
            let amount = self.cheap.get(&(shape, h)).copied().unwrap_or(CAP);
            let extra =
                i128::from(12 * slack + amount * super::UNIT) * 150000 + i128::from(paid) * 75000;
            min = min.min(extra);
        }
        assert!(min >= 0);
        min.div_euclid(super::SCALE).min(i128::from(i32::MAX)) * super::SCALE
    }
}
