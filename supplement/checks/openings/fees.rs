impl AngleFees {
    fn for_key(&self, d: &Data, key: Label) -> i128 {
        let a = &d.a;
        let charge = match key {
            [73, _, i, mask, _] => {
                let take = |i, up, bit| {
                    if mask & bit != 0 {
                        self.get(i, up, ANY)
                    } else {
                        0
                    }
                };
                take(i, true, 1) + take(a.next[i], false, 2)
            }
            [80, k, i, j, mask] => {
                let [u, v, _] = d.edges[k].map(|x| x as usize);
                let name = if a.q[i] {
                    ANY
                } else {
                    [0, 2 * k + usize::from(i != u), 0]
                };
                let take = |s: usize, turn, bit| {
                    if mask & bit == 0 {
                        return 0;
                    }
                    if turn == s {
                        self.get(a.next[s], false, name)
                    } else {
                        assert_eq!(turn, a.prev[s]);
                        self.get(turn, true, name)
                    }
                };
                take(u, i, 1) + take(v, j, 2)
            }
            [87, i, p, q, 1] => {
                let r = place(d, key);
                let name = [i, p, q];
                self.get(r.u, r.after, name) + self.get(r.v, r.second, name)
            }
            [101, i, s, _, _] => self.get(i, s == 1, ANY),
            _ => 0,
        };
        2 * charge
    }
}
