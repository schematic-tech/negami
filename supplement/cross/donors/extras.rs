#[derive(Clone, Copy)]
struct P3 {
    other_s: u32,      // radial side at low meeting the same H turn
    left_to_right: u8, // chart from current low to other low
    rawside: u32,      // 2k for a fixed direct reversal, 2k+b otherwise
    low_side: I,
    y: i32,
    y0: i32,
    grant: I,   // U_H in D units
    floor: i32, // lower bound v before subtracting the slack, i32::MIN otherwise
}
#[derive(Clone, Copy)]
struct P4 {
    other_s: u32,
    other_i: u32,    // native radial side and turn of middle low if W
    g: u8,           // current low -> next low
    other_code: u32, // directed contact starting at *next* owner
    y: i32,          // signed default sum for both
    r: I,            // G-2t
    hh: i32,         // per-end claim beyond K
    outward: u32,    // other exposed record transported to near-low frame after exchange
}
#[derive(Clone)]
struct MarkSet {
    ids: HashMap<Rec, u32>,
    // ordered record pairs on high marks in all 96 charts
    pair: HashSet<u64>,
    // exact ordered pairs for H0
    home: HashSet<[Rec; 2]>,
    shift: HashSet<[Rec; 2]>,
    payer: HashSet<Rec>,
    hazard: HashSet<Rec>,
}
impl MarkSet {
    fn build(d: &Data) -> Self {
        let c = &d.c;
        let mut reps = HashSet::new();
        let mut hazard = HashSet::new();
        let mut payer = HashSet::new();
        for (h, i) in GIFT {
            for g in 0..96 {
                payer.insert(c.act(g, exchange(d.h[d.rows[h].start + i].r)));
            }
        }
        for v in &d.h {
            if v.marked {
                let [x, y] = [v.r, d.h[v.nex].r];
                reps.insert((0..96).map(|g| c.ordered(g, x, y)).min().unwrap());
                if d.rows[v.who].sharp {
                    for g in 0..96 {
                        for e in [x, y] {
                            hazard.insert(c.act(g, exchange(e)));
                        }
                    }
                }
            }
        }
        let mut home = HashSet::new();
        let mut shift = HashSet::new();
        for k in [1, 4] {
            let v = d.h[d.rows[H0].start + k];
            for g in 0..96 {
                let p = c.ordered(g, v.r, d.h[v.nex].r);
                home.insert(p);
                if k == 4 {
                    shift.insert(p);
                }
            }
        }
        let mut ids = HashMap::new();
        let mut pair = HashSet::with_capacity(reps.len() * 96);
        assert_eq!(reps.len(), 47161);
        for [x, y] in reps {
            for g in 0..96 {
                let [i, j] = c.ordered(g, x, y).map(|r| {
                    let n = ids.len() as u32;
                    *ids.entry(r).or_insert(n)
                });
                pair.insert(Self::code(i, j));
            }
        }
        let hit = d.l.iter().filter(|v| hazard.contains(&v.r)).count();
        assert_eq!(hit, 28121);
        println!(
            "ordinary mark images {} record ids {}, home {} shift {}, payer {} hazard records {}, low hit {hit}",
            pair.len(),
            ids.len(),
            home.len(),
            shift.len(),
            payer.len(),
            hazard.len()
        );
        Self {
            ids,
            pair,
            home,
            shift,
            payer,
            hazard,
        }
    }
    fn id(&self, r: Rec) -> u32 {
        self.ids.get(&r).copied().unwrap_or(u32::MAX)
    }
    fn code(i: u32, j: u32) -> u64 {
        ((i as u64) << 32) + j as u64
    }
    #[inline]
    fn known(&self, i: u32, j: u32) -> bool {
        self.pair.contains(&Self::code(i, j))
    }
}
struct Claims {
    p: Vec<Vec<P3>>,
    q: Vec<Vec<P4>>,
    ms: Vec<I>,
    es: Vec<I>,
    mi: Vec<I>,
    direct: Vec<I>,
}
impl Claims {
    fn read(d: &Data, marks: &MarkSet) -> Self {
        let edges = fs::read("wide.edges").unwrap();
        let side = fs::read("wide.sides").unwrap();
        let gnt = fs::read("wide.grants").unwrap();
        assert_eq!(edges.len(), (NE + 1) * 12);
        assert_eq!(side.len(), NE * 16);
        assert_eq!(gnt.len(), NE * 8);
        let ll = |k: usize| {
            <[_; 3]>::from(std::array::from_fn(|i| {
                u32at(&edges, 3 * (1 + k) + i) as usize
            }))
        };
        let mut fee = HashMap::new();
        for a in lines("pairs.txt") {
            let [u, v, g, x, t] = parse(&a);
            assert!(
                fee.insert([u as usize, v as usize, g as usize], (x, t))
                    .is_none()
            );
        }
        let mut tag = HashMap::new();
        for a in lines("gamma.txt") {
            let [j, l, r, x] = parse(&a);
            assert!(tag.insert([j, l, r], x).is_none());
        }
        let mut p = vec![vec![]; L * 2];
        let mut q = vec![vec![]; L * 2];
        let mut basic = vec![0; L * 2];
        let mut ms = basic.clone();
        let mut mi = ms.clone();
        let mut direct = vec![0; L];
        for (j, v) in d.l.iter().enumerate() {
            let mut total = 0;
            for t in 0..2 {
                let s = 2 * j + t;
                let c = d.l[Data::corner(&d.l, s)];
                total += K * D
                    + if v.core {
                        d.duty(j) + d.duty(710000000 + j)
                    } else {
                        0
                    };
                if c.marked {
                    mi[s] = Q + jl(c.x);
                    basic[s] = (mi[s] - K).max(0);
                    ms[s] = basic[s];
                } else {
                    total -= 2 * d.duty(740000000 + j);
                }
            }
            assert_eq!(
                total,
                2 * (K * D + d.duty(j) + d.duty(710000000 + j) - d.duty(740000000 + j))
            );
            direct[j] = total / 2;
        }
        let mut mask = vec![0u8; L];
        for a in lines("e119exc.txt") {
            let [j, m] = parse(&a);
            mask[j as usize] = m as u8;
        }
        let mut expected = HashMap::<Rec, u8>::new();
        for (h, k) in GIFT {
            let rec = d.h[d.rows[h].start + k];
            for (j, radial_after) in [(rec.pre, false), (rec.nex, true)] {
                let m = if j == rec.pre {
                    d.h[j].marked
                } else {
                    rec.marked
                };
                for g in 0..96 {
                    let lowrec = d.c.act(g, exchange(d.h[j].r));
                    let bit = 2 * usize::from(m) + usize::from(radial_after ^ (g >= 48));
                    *expected.entry(lowrec).or_default() |= 1 << bit;
                }
            }
        }
        for (j, v) in d.l.iter().enumerate() {
            assert_eq!(mask[j], expected.get(&v.r).copied().unwrap_or(0));
        }
        let mut active = 0;
        let mut marked = 0;
        let mut fx = [0; 2];
        let mut fxe = 0;
        let he = fs::read("q139.he").unwrap();
        let hh = fs::read("q139.hh").unwrap();
        let increments = fs::read("q139.bin").unwrap();
        let q2 = fs::read("q2expanded.bin").unwrap();
        let mut zz = vec![];
        let mut largest_y = I::MIN;
        let mut smallest_y = I::MAX;
        let mut supports =
            d.b.keys()
                .filter(|&&k| (300_000_000..400_000_000).contains(&k))
                .map(|&k| k - 300_000_000)
                .collect::<HashSet<_>>();
        let mut rqs = d.req_p.keys().copied().collect::<HashSet<_>>();
        for k in 1..NE {
            let [u, v, m] = ll(k);
            let g = m / 8;
            let inv = d.c.inv[g];
            assert_eq!(d.c.act(g, d.l[v].r), exchange(d.l[u].r));
            assert!([u, v, g] <= [v, u, inv]);
            let fix = u == v && g == inv;
            let direct_fixed = fix && g < 48;
            assert_eq!(direct_fixed, m & 4 != 0);
            if i64at(&side, 2 * k) == I::MAX {
                continue;
            }
            let (fee, tagidx) = fee.remove(&[u, v, g]).unwrap_or((0, 0));
            active += 1;
            if fix {
                fx[g / 48] += 1;
            }
            if direct_fixed {
                assert_eq!(fee, 0);
                assert_eq!(i64at(&side, 2 * k), i64at(&side, 2 * k + 1));
            }
            for b in 0..2 {
                let r = 2 * k + b;
                let signed = if b == 0 { fee } else { -fee };
                let z = i64at(&side, r);
                let grant = i64at(&gnt, k);
                let end = |u: usize, b: usize| {
                    let v = d.l[u];
                    if b == 0 {
                        (u, 2 * v.nex)
                    } else {
                        (v.pre, 2 * v.pre + 1)
                    }
                };
                let [a, e] = [end(u, b), end(v, b ^ usize::from(g < 48))];
                let [(i, s), (j, t)] = [a, e];
                assert_eq!(d.l[i].marked, d.l[j].marked);
                assert_eq!(d.l[i].marked, m & (2 >> b) != 0);
                assert_eq!((Data::corner(&d.l, s), Data::corner(&d.l, t)), (i, j));
                let x = d.l[i].x + d.l[j].x + signed;
                if s == t {
                    assert!(fix && g >= 48);
                }
                if !d.l[i].marked {
                    assert_eq!(grant, 0);
                    let cost = |i: usize, s: usize| {
                        if tagidx == 0 {
                            d.l[i].x
                        } else if s % 2 == 0 {
                            tag[&[i as I, tagidx, 0]]
                        } else {
                            tag[&[i as I, 0, tagidx]]
                        }
                    };
                    let y = cost(i, s) + cost(j, t) + signed;
                    let key = if direct_fixed { 2 * k } else { r };
                    let core = d.l[i].core && d.l[j].core;
                    if direct_fixed {
                        assert_eq!(i64at(&d.minp, 2 * k), i64at(&d.minp, 2 * k + 1));
                    }
                    if supports.remove(&key) {
                        assert!(core);
                    }
                    let amount = if core { 0 } else { d.om(key) * D }
                        + if d.req_p.contains_key(&key) {
                            rqs.remove(&key);
                            d.duty(400000000 + key)
                        } else if core {
                            d.duty(300000000 + key)
                        } else {
                            0
                        };
                    let specified = d
                        .req_p
                        .get(&key)
                        .map(|&v| {
                            assert!(v > i32::MIN as I);
                            i32::try_from(v).unwrap()
                        })
                        .unwrap_or(i32::MIN);
                    // For a fixed direct reversal, swapping the two endpoint
                    // roles gives the other side. The directed lookups below
                    // include both orders, with a common price and side field.
                    if !direct_fixed || b == 0 {
                        for (src, dst, g) in
                            [(s, t, inv), (t, s, g)]
                                .into_iter()
                                .take(if s == t { 1 } else { 2 })
                        {
                            p[src].push(P3 {
                                other_s: dst as u32,
                                left_to_right: g as u8,
                                rawside: r as u32,
                                low_side: z,
                                y: y.try_into().unwrap(),
                                y0: x.try_into().unwrap(),
                                grant: amount,
                                floor: specified,
                            });
                        }
                    }
                } else {
                    largest_y = largest_y.max(x);
                    smallest_y = smallest_y.min(x);
                    let pay = CAP.min(Q + jl(x));
                    assert_eq!(u32at(&q2, 5 * marked) as usize, r);
                    assert_eq!(u32at(&increments, 4 * marked) as usize, r);
                    let donor = [i32at(&hh, 2 * marked), i32at(&hh, 2 * marked + 1)];
                    let mut h = donor;
                    if s == t {
                        h.fill(donor[0].min(donor[1]));
                        fxe += 1;
                    }
                    if direct_fixed {
                        // Both directions of b=0 also represent b=1 after
                        // swapping ends. Verify all four table cells agree.
                        let first = 2 * (marked - b);
                        assert!((first..first + 4).all(|j| i32at(&hh, j) == donor[0]));
                    }
                    for a in [s, t] {
                        ms[a] = ms[a].max(pay);
                    }
                    zz.push((s, t, x, pay, direct_fixed, donor, h));
                    if !direct_fixed || b == 0 {
                        for (e, (src, dst, g)) in [(s, t, inv), (t, s, g)]
                            .into_iter()
                            .enumerate()
                            .take(if s == t { 1 } else { 2 })
                        {
                            let code = 2 * k + usize::from(e == 0 && !fix);
                            let e_r = d.c.act(d.c.inv[g], exchange(d.l[dst / 2].r));
                            let o = marks.id(e_r);
                            q[src].push(P4 {
                                other_s: dst as u32,
                                other_i: Data::corner(&d.l, dst) as u32,
                                g: g as u8,
                                other_code: code as u32,
                                y: x.try_into().unwrap(),
                                r: grant - 2 * z,
                                hh: marked as i32 * 2 + e as i32,
                                outward: o,
                            });
                        }
                    }
                    marked += 1;
                }
            }
        }
        assert!(fee.is_empty() && supports.is_empty() && rqs.is_empty());
        assert_eq!(
            (active, marked, fx, fxe),
            (19354374, 6908629, [13076, 1552], 937)
        );
        assert_eq!(largest_y, 18199429);
        assert_eq!(he.len(), L * 8);
        assert_eq!(hh.len(), marked * 8);
        assert_eq!(increments.len(), marked * 16);
        assert_eq!(q2.len(), marked * 20);
        let es = (0..2 * L)
            .map(|s| ms[s].min(i32at(&he, s)))
            .collect::<Vec<_>>();
        let mut costs = vec![[0; 2]; marked];
        let mut lowered = 0;
        let mut strengthened = 0;
        for (idx, (s, t, x, pay, fix, prior, mut h)) in zz.into_iter().enumerate() {
            let mut changed = false;
            if s == t && prior[0].min(ms[s]) != prior[1].min(ms[s]) {
                lowered += 1;
            }
            for (e, y) in [s, t].into_iter().enumerate() {
                h[e] = h[e].min(ms[y]);
                assert!(h[e] >= pay);
                if fix {
                    let bound = if marks.hazard.contains(&d.l[y / 2].r) {
                        basic[y]
                    } else {
                        ms[y]
                    };
                    changed |= bound > h[e];
                    h[e] = h[e].max(bound);
                }
                costs[idx][e] = h[e] as i32;
            }
            strengthened += usize::from(changed);
            let actual = [1, 2, 3].map(|j| i32at(&increments, 4 * idx + j));
            assert_eq!(actual, [h[0] + h[1] - Q - x.max(0), es[t], es[s]]);
            assert!(actual.iter().all(|&v| v >= 0));
        }
        let mut max3 = 0;
        let mut max4 = 0;
        for s in 0..2 * L {
            max3 = max3.max(p[s].len());
            max4 = max4.max(q[s].len());
            if q[s].is_empty() {
                continue;
            }
            mi[s] = mi[s].max(K + es[s]);
            for ext in &mut q[s] {
                let k = ext.hh as usize;
                ext.hh = costs[k / 2][k % 2];
                assert!((ext.hh as I) <= ms[s]);
            }
        }
        let ext = (
            p.iter().map(Vec::len).sum::<usize>(),
            q.iter().map(Vec::len).sum::<usize>(),
        );
        assert_eq!(ext, (63_577_223, 13_811_017));
        println!(
            "built extensions directed P3 {} P4 {}, max widths {max3} {max4}, fixed {fx:?}, pooled {fxe}/{lowered}, strengthened {strengthened}, Y in {smallest_y}..{largest_y}",
            ext.0, ext.1
        );
        assert_eq!((lowered, strengthened), (38, 78));
        Self {
            p,
            q,
            ms,
            es,
            mi,
            direct,
        }
    }
}

// Rebuild the opposite-low test for a singleton in a quadrangle. The two high
// neighbours see exchanged records at the opposite turn, in reversed order
// before applying the action of the chart. Their two M_s are spendable in full
// only when the signature has no opposite-low match.
fn singleton_increments(d: &Data, p: &Claims) {
    let mut opposite = HashSet::new();
    for v in &d.l {
        if v.marked {
            let a = exchange(d.l[v.nex].r);
            let b = exchange(v.r);
            for g in 0..96 {
                opposite.insert(d.c.ordered(g, a, b));
            }
        }
    }
    assert_eq!(opposite.len(), 1_105_968);
    let q = fs::read("q1exact.bin").unwrap();
    let b = fs::read("q145.bin").unwrap();
    assert_eq!(q.len(), 32 * 29_290_023);
    assert_eq!(b.len(), 4 * 29_290_023);
    let mut matched = 0;
    for (k, w) in q.chunks_exact(32).enumerate() {
        let i = u32at(w, 0) as usize;
        let v = d.l[i];
        assert!(v.marked);
        let pair: [Rec; 2] = std::array::from_fn(|j| {
            std::array::from_fn(|a| {
                let l = 4 + 12 * j + 2 * a;
                u16::from_le_bytes(w[l..l + 2].try_into().unwrap())
            })
        });
        let expected = if opposite.contains(&pair) {
            matched += 1;
            0
        } else {
            i32at(w, 7) + p.mi[2 * i + 1] + p.mi[2 * v.nex] - v.x.max(0)
        };
        assert!(expected >= 0);
        assert_eq!(i32at(&b, k), expected);
    }
    assert_eq!(matched, 1_284_802);
    println!(
        "Marked singleton H-H records {}, possible opposite low {matched}",
        q.len() / 32
    );
}
