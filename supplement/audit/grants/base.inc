fn unlisted(m: &Map, d: &str, path: &str) -> Vec<View> {
    let mut rows = BufReader::new(File::open(path).unwrap())
        .lines()
        .map(|l| {
            l.unwrap()
                .split_whitespace()
                .map(|s| s.parse::<i64>().unwrap())
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    assert_eq!(rows.len(), 176942);
    for z in sch::input(d, "low").chain(sch::input(d, "high")) {
        let (h, w) = sch::record(&z);
        if h[1] < 0 {
            continue;
        }
        let got = std::mem::take(&mut rows[h[2] as usize]);
        assert_eq!((got[0], got[1]), (h[1], h[4]));
        assert!(w.iter().map(|&x| i64::from(x)).eq(got[2..].iter().copied()));
    }
    let mut g = Vec::new();
    let mut n = 0;
    for row in rows {
        if row.is_empty() {
            continue;
        }
        n += 1;
        let ports = wings(
            &m.d,
            &row[2..]
                .iter()
                .step_by(2)
                .map(|&x| x as W)
                .collect::<Vec<_>>(),
            &row[3..]
                .iter()
                .step_by(2)
                .map(|&x| x as W)
                .collect::<Vec<_>>(),
        );
        for (i, &[x, l, r]) in ports.iter().enumerate() {
            g.push(View {
                u: ex(x),
                v: r,
                l,
                r: ports[(i + 1) % ports.len()][2],
                tag: row[0] as i32,
                id: g.len(),
            });
        }
    }
    assert_eq!(n, 231);
    g
}
fn grants(d: &str) -> Vec<i64> {
    let mut fees = vec![];
    for line in sch::input(d, "ex140") {
        let (h, w) = sch::record(&line);
        let n = w.len() / 2;
        let per = h[0] / (n as i64) - 39_000_000 * UNIT;
        assert!(per >= 0);
        fees.resize(fees.len() + n, per);
    }
    fees
}
const LIMIT_E: i64 = 15_849_001;
fn i32at(x: &[u8], k: usize) -> i64 {
    i64::from(i32::from_le_bytes(x[4 * k..4 * k + 4].try_into().unwrap()))
}
fn edge_index(raw: &[u8], k: usize) -> [usize; 3] {
    std::array::from_fn(|i| usize::try_from(i32at(raw, 3 * (k + 1) + i)).unwrap())
}
fn debt(o: &InitialLedger, u: Key, v: Key, w: Key) -> i64 {
    base_step(o.m, o.q, o.path, u, v) + get(&o.q.jj, rooted(o.m, [u, v, w]))
        - get(&o.f.y, angle(o.m, [u, v]))
}
fn ghost(o: &InitialLedger, u: Key, v: Key, w: Key, l: Key, partners: &HashMap<Angle, Vec<Key>>) -> i64 {
    let m = o.m;
    let q = o.q;
    let p = |e: Key, b, c| {
        q.p.get(&name(m, [e, b, c]))
            .copied()
            .unwrap_or_else(|| -get(&q.limit, nx(m, e)))
    };
    let default = get(&q.limit, nx(m, u)) - p(ex(u), l, v)
        + get(&q.ff, roleq(m, [u, v, w]))
        + get(&q.alpha, armkey(m, [u, v, w, l]));
    if default <= 0 {
        return 0;
    }
    let mut lo = default;
    if let Some(vv) = partners.get(&[u, ex(w)]) {
        for &end in vv {
            if let Some(b) = o.slots.reserve(m, q, [u, v, w, l, end]) {
                lo = lo.min(b);
            }
        }
    }
    if u[2] == BL { 2 * lo } else { lo }
}
fn remain(
    o: &InitialLedger,
    a: View,
    b: View,
    base: i64,
    partners: Option<&HashMap<Angle, Vec<Key>>>,
) -> i64 {
    let m = o.m;
    let (u, v, w) = (a.v, b.u, a.u);
    let mut deficit = base - 2 * debt(o, u, v, w);
    for [t, s, r, l] in [
        [v, w, u, b.l],
        [rev(m, u), rev(m, w), rev(m, v), flip(&m.d, a.r)],
    ] {
        let direct = get(&o.q.ff, roleq(m, [t, s, r])) + get(&o.q.alpha, armkey(m, [t, s, r, l]));
        deficit -= 2 * direct;
        if let Some(f) = partners {
            deficit += ghost(o, t, s, r, l, f);
        }
    }
    deficit.max(0)
}
fn setup(d: &str) -> (Map, Terms, Offers, Path) {
    let m = Map::new();
    let q = Terms::read(
        &m,
        "supplement/certificate/initial/prices.txt",
        &format!("{d}/initial.txt"),
    );
    let f = Offers::read(&m, d);
    let path = Path::build(&m, &q);
    (m, q, f, path)
}
