pub struct Trial {
    d: Data,
    ch: Ch,
    p: Paid,
    blank: Coins,
    none: AngleFees,
}
impl Trial {
    pub fn load() -> Self {
        let d = Data::build();
        let ch = Ch::build();
        let p = Paid::new(&d);
        let blank = Coins {
            reach: p.coins.reach.clone(),
            ..Default::default()
        };
        let none = AngleFees {
            priced: vec![false; FOOT],
            fallback: vec![0; 2 * FOOT],
            amount: HashMap::new(),
        };
        Self {
            d,
            ch,
            p,
            blank,
            none,
        }
    }
    // Toggle only the transfer prices, keeping all queries and other
    // data identical in the two evaluations.
    #[inline]
    fn flip(&mut self) {
        std::mem::swap(&mut self.blank, &mut self.p.coins);
        std::mem::swap(&mut self.none, &mut self.p.z);
    }
    #[inline]
    fn diff(&mut self, compare: impl Fn(&Paid, &Data, &Ch) -> i128) -> i128 {
        let before = compare(&self.p, &self.d, &self.ch);
        self.flip();
        let after = compare(&self.p, &self.d, &self.ch);
        self.flip();
        assert_eq!((after - before) % 2, 0);
        (after - before) / 2
    }
    #[inline]
    pub fn single(&mut self, i: usize, m: usize, r: usize) -> i128 {
        self.diff(|p, d, ch| p.single(d, ch, i, m, r, Some(0)))
    }
    #[inline]
    pub fn pair(&mut self, k: usize, bit: usize, m: usize) -> i128 {
        self.diff(|p, d, ch| p.pair(d, ch, k, bit, m, Some(0)))
    }
    #[inline]
    pub fn quad(&mut self, [i, u, v]: [usize; 3]) -> i128 {
        self.diff(|p, d, ch| p.wall(d, ch, i, u, v, 1, None))
    }
    #[inline]
    pub fn long(&self, s: usize, up: usize) -> i128 {
        let cost = self.p.z.for_key(&self.d, [101, s, up, 0, 0]);
        assert_eq!(cost % 2, 0);
        cost / 2
    }
}
