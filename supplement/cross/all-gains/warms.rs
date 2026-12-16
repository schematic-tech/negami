// For a doubly marked contact the endpoint term in r_e is nu-P.
// Store this scalar with the flank away from the turn. The scalar
// survives a reflection, but the two slots of the turn switch places.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Tail {
    flank: R,
    adjust: V,
}
impl Tail {
    fn new(o: &Geo, q: &Tables, e: R, l: R, r: R, hot: bool, first: bool) -> Self {
        let adjust = if e[0] == BL && e[2] == BL {
            let nu = if hot {
                val(&q.v, o.dir([x(e), r, l]))
                    + val(&q.v, o.dir([o.rev(e), o.i(l), o.i(r)]))
                    + L0 / 2
            } else {
                2 * val(&q.d, o.rec(e))
            };
            nu - q.end(o, [e, l, r])
        } else {
            0
        };
        Self {
            flank: if first { l } else { r },
            adjust,
        }
    }
    fn moved(self, o: &Geo, f: usize) -> Self {
        Self {
            flank: o.act(f, self.flank),
            ..self
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct HighCorner {
    first: Tail,
    second: Tail,
    active: usize,
    special: bool,
}
impl HighCorner {
    fn moved(self, o: &Geo, f: usize) -> Self {
        let mut t = Self {
            first: self.first.moved(o, f),
            second: self.second.moved(o, f),
            ..self
        };
        if f >= 48 {
            std::mem::swap(&mut t.first, &mut t.second);
        }
        t
    }
}
struct HighRows(Map<S, Vec<HighCorner>>);
impl HighRows {
    fn new(o: &Geo, d: &Path, q: &Tables) -> Self {
        let mut dict = Map::new();
        let mut n = 0;
        for (id, r) in rows(d, "high.txt").enumerate() {
            let (_, tag, words) = decode(&r);
            let slots = o.slots(&words);
            for i in 0..slots.len() {
                let [u, v, l, b] = view(&slots, i);
                if u[0] != BL {
                    continue;
                }
                let a = HighCorner {
                    first: Tail::new(o, q, x(u), l, v, tag >= 0, true),
                    second: Tail::new(o, q, v, x(u), b, tag >= 0, false),
                    active: usize::from(tag >= 0),
                    special: id == 199323,
                };
                for (s, off) in [([u, v], 0), (o.mirror_s([u, v]), 48)] {
                    for f in o.anchor[s[0][1] as usize] {
                        let k = s.map(|r| o.tr(r, f));
                        dict.entry(k)
                            .or_insert_with(Vec::new)
                            .push(a.moved(o, off + f));
                        n += 1;
                    }
                }
            }
        }
        clean(&mut dict);
        println!(
            "High marked placements {n}, distinct {} on {} directed pairs",
            dict.values().map(Vec::len).sum::<usize>(),
            dict.len()
        );
        Self(dict)
    }
    fn list(&self, o: &Geo, [u, v]: S) -> (&[HighCorner], usize) {
        let f = o.anchor[u[1] as usize][0];
        let a = self
            .0
            .get(&[o.tr(u, f), o.tr(v, f)])
            .map_or(&[][..], Vec::as_slice);
        (a, o.inv[f])
    }
}
// Each side of a doubly marked contact can consume 6 times its slack.
// With a triangle opposite there is no grant and its windows must pass.
fn half_grant(
    o: &Geo,
    q: &Tables,
    u: R,
    now: V,
    active: bool,
    left: Tail,
    right: Tail,
) -> Option<V> {
    let op = [x(u), right.flank, x(left.flank)];
    if u[2] != BL {
        return o.face(op).then_some(0);
    }
    let k = o.dir(op);
    let other = val(&q.z, k) + if active { val(&q.dz, k) } else { 0 };
    let amount = now + other + left.adjust + right.adjust;
    assert!(amount >= 0);
    Some(6 * amount)
}

struct ArmLists {
    codes: Vec<[Vec<u32>; 2]>,
    start: Vec<usize>,
    order: Vec<usize>,
}
impl ArmLists {
    fn new(s: &Search) -> Self {
        let l = s.low;
        let mut codes = vec![[Vec::new(), Vec::new()]; LOW];
        for k in 1..=RAW {
            if !l.valid(k) {
                continue;
            }
            let [i, j, f] = l.raw(k);
            if f & 3 == 0 {
                continue;
            }
            for (a, t) in [i, j].into_iter().enumerate() {
                if a == 1 && i == j {
                    continue;
                }
                let code = (2 * k + a) as u32;
                if l.marked(t) {
                    codes[t][0].push(code);
                }
                if l.marked(l.prev(t)) {
                    codes[l.prev(t)][1].push(code);
                }
            }
        }
        let mut start = vec![0];
        let mut order = vec![];
        let mut literal = 0usize;
        let mut included = 0usize;
        let mut max = 0;
        let mut count = 0usize;
        let staged = binary(s.d, "w248.arms", 12 * 13_811_017);
        for (i, [left, right]) in codes.iter().enumerate() {
            // Verify the independent product index without using the staged
            // arm list to supply any candidates or prices.
            let mut arms = Vec::with_capacity(left.len() + right.len());
            for (a, v) in [left, right].into_iter().enumerate() {
                for &p in v {
                    arms.push((p as usize, a));
                }
            }
            arms.sort_unstable();
            for (p, a) in arms {
                assert_eq!(arr(|j| u32_at(&staged, 3 * count + j)), [i, p, a]);
                count += 1;
            }
            let size = left.len() * right.len();
            literal += size;
            let selected = |v: &[u32]| {
                v.iter()
                    .filter(|&&p| {
                        let r = l.raw(p as usize / 2);
                        l.selected[r[1 - p as usize % 2]]
                    })
                    .count()
            };
            if l.selected[i] {
                included += selected(left) * selected(right);
            }
            start.push(included);
            if size != 0 {
                order.push(i);
            }
            max = max.max(size);
        }
        assert_eq!(
            (count, literal, included),
            (13_811_017, 1_444_721_040, SELECTED)
        );
        order.sort_by_key(|&i| std::cmp::Reverse(codes[i][0].len() * codes[i][1].len()));
        println!(
            "W arms {count} literal {literal}, selected {included}, middles {}, peak {max}",
            order.len()
        );
        Self {
            codes,
            start,
            order,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Arm {
    code: usize,
    radial: usize,
    inverse: usize,

    x: V,
    half: V,
    grant: V,
    tail: Tail,
    high: Z,
    ext: Z,
    rank: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Signature {
    record: R,
    hot: usize,
}
struct Bundle {
    key: Signature,
    items: Vec<Arm>,
    maximum: V,
}
struct Wall<'a> {
    quad: &'a Quad<'a>,
    data: &'a Auxiliary,
    lists: &'a ArmLists,
    selected: &'a Selected,
    high: &'a HighRows,
}
impl Wall<'_> {
    fn arms(&self, i: usize, side: usize) -> (Vec<Bundle>, usize) {
        let o = self.quad.s.o;
        let l = self.quad.s.low;
        let mut rank = 0;
        let mut arms = Vec::with_capacity(self.lists.codes[i][side].len());
        for &code in &self.lists.codes[i][side] {
            let p = code as usize;
            let [a, b, flags] = l.raw(p / 2);
            let f = flags / 8;
            let (s, j, g) = if p % 2 == 0 {
                (a, b, f)
            } else {
                (b, a, o.inverse(f))
            };
            assert_eq!(s, if side == 0 { i } else { l.next(i) });
            let before = side ^ usize::from(g < 48);
            let turn = l.at_turn(j, before);
            assert!(l.marked(turn));
            let slot = l.exposed(j, before);
            let radial = 2 * slot + before;
            let full = o.act_view(g, l.view(turn));
            let (r, other) = if side == 0 {
                (full[0], full[2])
            } else {
                (full[1], full[3])
            };
            let tail = Tail::new(
                o,
                self.quad.q,
                l.e(slot),
                l.e(l.prev(slot)),
                l.e(l.next(slot)),
                l.tag(slot) >= 0,
                before == 1,
            )
            .moved(o, g);
            assert_eq!(other, tail.flank);
            if side == 0 {
                assert_eq!(full[1], x(l.e(i)));
                assert_eq!(r, x(o.act(g, l.e(slot))));
            } else {
                assert_eq!(full[0], l.e(l.next(i)));
                assert_eq!(r, o.act(g, l.e(slot)));
            }
            let pos = if l.selected[i] && l.selected[slot] {
                let k = rank;
                rank += 1;
                k
            } else {
                usize::MAX
            };
            let rawside = if p % 2 == 0 { side } else { before };
            let sign = if rawside == 0 { 1 } else { -1 };
            let x = l.turn[turn] + l.xd(p / 2, rawside);
            let half = (l.turn[turn].max(0) + 1) / 2;
            let prices = &self.data.per_slot[slot];
            let y = 2 * (self.data.y[turn] + sign * int128(&self.data.p, p / 2));
            let high = y - prices.direct[0];
            let ext = y - prices.direct[1]
                + SCALE * Z::from(x)
                + if before == 1 {
                    prices.level
                } else {
                    -prices.level
                };
            let arm = Arm {
                code: p,
                radial,
                inverse: o.inverse(g),
                x,
                half,
                grant: l.grant(p / 2) / 2,
                tail,
                high,
                ext,
                rank: pos,
            };
            let signature = Signature {
                record: r,
                hot: usize::from(l.tag(turn) >= 0),
            };
            arms.push((signature, arm));
        }
        arms.sort_unstable_by_key(|a| (a.0, a.1.code));
        let mut groups = Vec::new();
        for v in arms.chunk_by(|x, y| x.0 == y.0) {
            let items = v.iter().map(|e| e.1).collect::<Vec<_>>();
            let maximum = items.iter().map(|m| m.x).max().unwrap();
            groups.push(Bundle {
                key: v[0].0,
                items,
                maximum,
            });
        }
        (groups, rank)
    }
}
