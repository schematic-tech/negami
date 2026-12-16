pub(super) struct Prices {
    m: Map,
    q: Terms,
    f: Offers,
    path: Path,
}
impl Prices {
    pub(super) fn new(d: &str) -> Self {
        let m = Map::new();
        let q = Terms::read(
            &m,
            "supplement/certificate/initial/prices.txt",
            &format!("{d}/initial.txt"),
        );
        let f = Offers::read(&m, d);
        let path = Path::build(&m, &q);
        Self { m, q, f, path }
    }
    pub(super) fn amount(&self, steps: [Key; 4], flags: [bool; 4]) -> I {
        let (m, q, f) = (&self.m, &self.q, &self.f);
        let mut remaining = QLOSS;
        for i in 0..4 {
            let (u, v, w) = (steps[i], steps[(i + 1) % 4], steps[(i + 3) % 4]);
            let a = angle(m, [u, v]);
            let k = roleq(m, [u, v, w]);
            let y = if flags[i] {
                get(&f.q, a)
            } else {
                -TOLL - get(&f.b1, a)
            };
            let z = if flags[i] && flags[(i + 3) % 4] {
                get(&f.r, k)
            } else {
                0
            };
            remaining -= base_step(m, q, &self.path, u, v) + y + get(&q.zz, k) + z;
        }
        assert!(remaining >= 0);
        12 * remaining
    }
}
