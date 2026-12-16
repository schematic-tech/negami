struct Fit {
    two: Vec<bool>,
    three: Set<[u16; 3]>,
    four: Set<[u16; 4]>,
}
impl Fit {
    fn new(d: &Globe) -> Self {
        // Generate all 4096 scaffolds. At a 3-step walk anchor the
        // very first crossing at 02, and allow arbitrary legal remaining
        // targets there. No dihedral quotient, no forced-edge metadata.
        // A completed middle leaf of width two forces its adjacent edges.
        let mut s = Set::new();
        let mut t = Set::new();
        let mask: Vec<u64> = d
            .words
            .iter()
            .map(|w| w.iter().map(|&(a, b)| 1u64 << (6 * a + b)).sum())
            .collect();
        let mut orders = vec![];
        fn rec(w: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
            if w.len() == 6 {
                out.push(w.clone());
                return;
            }
            for i in 1..6 {
                if !w.contains(&i) {
                    w.push(i);
                    rec(w, out);
                    w.pop();
                }
            }
        }
        rec(&mut vec![0], &mut orders);
        let words: [Vec<_>; 6] = std::array::from_fn(|a| {
            d.words
                .iter()
                .enumerate()
                .filter(|(_, w)| w[0].0 == a as u8)
                .collect()
        });
        let mut n = 0;
        for w in orders {
            let next: [usize; 6] =
                std::array::from_fn(|j| w[(w.iter().position(|&a| a == j).unwrap() + 1) % 6]);
            'scaf: for pattern in 0..64usize {
                let mut avail = [0usize; 6];
                for j in 0..6 {
                    avail[j] = 63 ^ (3 << (j & 6));
                }
                for j in 0..6 {
                    if pattern & (1 << j) != 0 {
                        let k = next[j];
                        if j / 2 == k / 2 {
                            continue 'scaf;
                        }
                        avail[j] &= !(1 << k);
                        avail[k] &= !(1 << j);
                    }
                }
                n += 1;
                if avail[0] & 4 == 0 {
                    continue;
                }
                let mut graph: Vec<Vec<(u16, usize)>> = vec![vec![]; 384];
                for j in 0..6 {
                    for rem in 1..64 {
                        if rem & avail[j] != rem {
                            continue;
                        }
                        'edge: for &(id, word) in &words[j] {
                            let mut a = j;
                            let mut b = rem;
                            for &(x, y) in word {
                                if x as usize != a || b & (1 << y) == 0 {
                                    continue 'edge;
                                }
                                b ^= 1 << y;
                                if b == 0 {
                                    a = next[a];
                                    b = avail[a];
                                }
                            }
                            graph[64 * j + rem].push((id as u16, 64 * a + b));
                        }
                    }
                }
                for row in &graph[1..64] {
                    for &(p, u) in row {
                        if d.words[p as usize][0] != (0, 2) {
                            continue;
                        }
                        for &(q, v) in &graph[u] {
                            for &(r, z) in &graph[v] {
                                s.insert([p, q, r]);
                                let mp = mask[p as usize];
                                let mq = mask[q as usize];
                                let mr = mask[r as usize];
                                if mp & mq != 0 || (mp | mq) & mr != 0 {
                                    continue;
                                }
                                for &(last, _) in &graph[z] {
                                    if mask[last as usize] & (mp | mq | mr) == 0 {
                                        t.insert([p, q, r, last]);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let mut three = Set::new();
        let mut two = vec![false; 1296 * 1296];
        for v in s {
            for p in &d.p {
                let a = v.map(|j| p[j as usize]);
                three.insert(a);
                two[a[0] as usize * 1296 + a[1] as usize] = true;
            }
        }
        let counts = (n, two.iter().filter(|&&b| b).count(), three.len());
        println!("scaffolds pairs triples {counts:?}");
        assert_eq!(counts, (4096, 49560, 1200816));
        let mut four = Set::with_capacity(22711152);
        for a in t {
            for p in &d.p {
                four.insert(a.map(|i| p[i as usize]));
            }
        }
        println!("Fit4 independent {}", four.len());
        assert_eq!(four.len(), 22711152);
        Self { two, three, four }
    }
    fn pair(&self, u: E, v: E) -> bool {
        self.two[(u[4] as usize) * 1296 + v[1] as usize]
    }
    fn ok(&self, u: E, v: E) -> bool {
        self.pair(u, v)
            && (u[3] == BL || self.three.contains(&[u[3], u[4], v[1]]))
            && (v[2] == BL || self.three.contains(&[u[4], v[1], v[2]]))
    }
}
impl Fit {
    fn third(&self, a: E, b: E) -> bool {
        let [w, x, y, z] = [a[3], a[4], a[5], b[2]];
        if w == BL {
            z == BL || self.three.contains(&[x, y, z])
        } else if z == BL {
            self.three.contains(&[w, x, y])
        } else {
            self.four.contains(&[w, x, y, z])
        }
    }
}
