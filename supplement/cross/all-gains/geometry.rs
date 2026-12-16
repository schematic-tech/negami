// The input language lists representatives of three- and four-word windows.
// Expand all labelled images before evaluating any price.
fn expand<const N: usize>(table: &str, count: usize, action: &[Vec<W>], bar: &[W]) -> Set<[W; N]> {
    let mut out = Set::with_capacity(count);
    for row in table.lines() {
        let mut words = row.split_ascii_whitespace();
        let key: [W; N] = arr(|_| words.next().unwrap().parse().unwrap());
        assert!(words.next().is_none());
        for p in action {
            let mut a = key.map(|u| p[u as usize]);
            out.insert(a);
            a.reverse();
            out.insert(a.map(|i| bar[i as usize]));
        }
    }
    assert_eq!(out.len(), count);
    out
}

struct Geo {
    bar: Vec<W>,
    star: Vec<W>,
    action: Vec<Vec<W>>,
    inv: Vec<usize>,
    anchor: Vec<[usize; 2]>,
    pair: Vec<Vec<bool>>,
    t3: Set<[W; 3]>,
    t4: Set<[W; 4]>,
    extension: Vec<Vec<[W; 2]>>,
}
impl Geo {
    fn new(language: &Path) -> Self {
        let mut words = Vec::<Vec<[W; 2]>>::new();
        for ln in input(language, "dictionary.tsv").lines() {
            let key = ln.split_once('\t').unwrap().0.parse::<usize>().unwrap();
            assert_eq!(key, words.len());
            let q = ln.split_once('[').unwrap().1.split_once(']').unwrap().0;
            let mut w = vec![];
            for pair in q.split('(').skip(1) {
                let (a, b) = pair.split_once(')').unwrap().0.split_once(", ").unwrap();
                w.push([a.parse().unwrap(), b.parse().unwrap()]);
            }
            words.push(w);
        }
        assert_eq!(words.len(), 1296);
        words.push(vec![]);
        let dict = words
            .iter()
            .enumerate()
            .map(|(i, w)| (w.clone(), i as W))
            .collect::<Map<_, _>>();
        let star = words
            .iter()
            .map(|w| dict[&w.iter().rev().map(|&[a, b]| [b, a]).collect::<Vec<_>>()])
            .collect::<Vec<_>>();
        let bar = words
            .iter()
            .map(|w| dict[&w.iter().rev().copied().collect::<Vec<_>>()])
            .collect::<Vec<_>>();
        let mut perms = vec![];
        for a in 0..6 {
            for b in 0..6 {
                for c in 0..6 {
                    if a / 2 != b / 2 && a / 2 != c / 2 && b / 2 != c / 2 {
                        perms.push([a, a ^ 1, b, b ^ 1, c, c ^ 1]);
                    }
                }
            }
        }
        let action = perms
            .iter()
            .map(|p| {
                words
                    .iter()
                    .map(|w| {
                        dict[&w
                            .iter()
                            .map(|t| t.map(|x| p[x as usize]))
                            .collect::<Vec<_>>()]
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let inv = perms
            .iter()
            .map(|p| {
                perms
                    .iter()
                    .position(|q| (0..6).all(|j| q[p[j] as usize] == j as W))
                    .unwrap()
            })
            .collect();
        // The first crossing pair has two labels in distinct parts. Mapping
        // them in order to (0,2) fixes four labels. The last part gives
        // exactly two choices for a direct chart.
        let anchor = words[..1296]
            .iter()
            .map(|w| {
                let g = perms
                    .iter()
                    .enumerate()
                    .filter_map(|(i, g)| (w[0].map(|a| g[a as usize]) == [0, 2]).then_some(i))
                    .collect::<Vec<_>>();
                <[usize; 2]>::try_from(g).unwrap()
            })
            .collect();
        let mut pair = vec![vec![false; 1296]; 1296];
        for row in input(language, "arc-orbits.tsv").lines().skip(1) {
            let v = row
                .split_whitespace()
                .map(|x| x.parse::<usize>().unwrap())
                .collect::<Vec<_>>();
            pair[v[0]][star[v[1]] as usize] = true;
        }
        assert_eq!(pair.iter().flatten().filter(|&&v| v).count(), 49560);
        // At a given first word a, list all pairs (b,y) with (a,b), (b*,y*)
        // and (y,a*) consecutive, plus the option of a marked turn.
        let mut extension = vec![vec![[BL, BL]]; 1296];
        for a in 0..1296 {
            for b in 0..1296 {
                if pair[a][b] {
                    for y in 0..1296 {
                        if pair[star[b] as usize][star[y] as usize] && pair[y][star[a] as usize] {
                            extension[a].push([b as W, y as W]);
                        }
                    }
                }
            }
        }
        assert_eq!(extension.iter().map(|r| r.len() - 1).sum::<usize>(), 219384);
        let t3 = expand(&input(language, "fit3.tsv"), 1_200_816, &action, &bar);
        let t4 = expand(&input(language, "fit4.tsv"), 22_711_152, &action, &bar);
        println!("Physical windows {} {}", t3.len(), t4.len());
        Self {
            bar,
            star,
            action,
            inv,
            anchor,
            pair,
            t3,
            t4,
            extension,
        }
    }
    fn bar(&self, w: W) -> W {
        self.bar[w as usize]
    }
    fn s(&self, w: W) -> W {
        self.star[w as usize]
    }
    fn rev(&self, mut a: R) -> R {
        a.reverse();
        a.map(|w| self.bar(w))
    }
    fn i(&self, a: R) -> R {
        x(self.rev(a))
    }
    fn mirror_s(&self, [a, b]: S) -> S {
        [self.rev(b), self.rev(a)]
    }
    fn mirror_k(&self, [e, l, r]: K) -> K {
        [self.i(e), self.i(r), self.i(l)]
    }
    fn mirror_f(&self, [u, v, w]: K) -> K {
        [self.rev(u), self.rev(w), self.rev(v)]
    }
    fn mirror_j(&self, [u, v, w, l, b]: J) -> J {
        [self.rev(u), self.rev(w), self.rev(v), self.i(b), self.i(l)]
    }
    fn mirror_c(&self, [u, v, l, r]: C) -> C {
        [self.rev(v), self.rev(u), self.i(r), self.i(l)]
    }
    fn tr(&self, k: R, g: usize) -> R {
        k.map(|j| self.action[g][j as usize])
    }
    // Return the direct representative and ALL maps attaining it.
    // The central word in field 1 is always present, even at a mark.
    fn align<const N: usize>(&self, k: [R; N]) -> ([R; N], usize, Option<usize>) {
        let [i, j] = self.anchor[k[0][1] as usize];
        let a = k.map(|e| self.tr(e, i));
        let b = k.map(|e| self.tr(e, j));
        if a > b {
            (b, j, None)
        } else {
            (a, i, (a == b).then_some(j))
        }
    }
    fn dir<const N: usize>(&self, k: [R; N]) -> [R; N] {
        self.align(k).0
    }
    fn rec(&self, k: R) -> R {
        self.dir([k])[0]
    }
    fn window(&self, [a, b]: S) -> bool {
        let [l, p, q, r] = [a[3], a[4], a[5], b[2]];
        match (l == BL, r == BL) {
            (true, true) => true,
            (false, true) => self.t3.contains(&[l, p, q]),
            (true, false) => self.t3.contains(&[p, q, r]),
            (false, false) => self.t4.contains(&[l, p, q, r]),
        }
    }
    fn face(&self, [a, b, c]: K) -> bool {
        self.window([a, b]) && self.window([b, c]) && self.window([c, a])
    }
    fn okmark(&self, [a, b]: S) -> bool {
        let [l, p, q, r] = [a[3], a[4], b[1], b[2]];
        self.pair[p as usize][q as usize]
            && (l == BL || self.t3.contains(&[l, p, q]))
            && (r == BL || self.t3.contains(&[p, q, r]))
    }
    fn consistent(&self, [a, b]: S) -> bool {
        a[0] != BL && b[0] == a[4] && b[1] == a[5] && b[5] == self.s(a[0])
    }
    fn verify_rec(&self, a: R) {
        assert!(a[1] < BL);
        assert_eq!(a[4], self.s(a[1]));
        assert_eq!(a[2] == BL, a[3] == BL);
        assert_eq!(a[0] == BL, a[5] == BL)
    }
}
