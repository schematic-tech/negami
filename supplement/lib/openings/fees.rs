// Exterior fees at exposed sides of low runs.
// The slot is native at the low end. The second coordinate is 1 after it.
type Wide = [usize; 3];
const ANY: Wide = [0; 3];

struct AngleFees {
    priced: Vec<bool>,
    fallback: Vec<i128>,
    amount: HashMap<(usize, Wide), i128>,
}
impl AngleFees {
    fn load(d: &Data) -> Self {
        let mut table = Self {
            priced: vec![false; FOOT],
            fallback: vec![0; 2 * FOOT],
            amount: HashMap::new(),
        };
        let mut n = 0;
        for line in lines("angle.fees") {
            let mut it = line.split_ascii_whitespace();
            let [i, b, c, p, q] =
                std::array::from_fn(|_| it.next().unwrap().parse::<usize>().unwrap());
            let v = it.next().unwrap().parse::<i128>().unwrap();
            assert!(it.next().is_none() && i < FOOT && b <= 1);
            let s = 2 * i + b;
            let mark = d.a.q[if b == 1 { i } else { d.a.prev[i] }];
            let name = [c, p, q];
            table.priced[i] = true;
            if name == ANY {
                assert!(v > 0 && std::mem::replace(&mut table.fallback[s], v) == 0);
            } else {
                assert_eq!(q != 0, mark);
                assert!(table.amount.insert((s, name), v).is_none());
            }
            n += 1;
        }
        assert_eq!(n, 374);
        table
    }
    fn get(&self, i: usize, after: bool, name: Wide) -> i128 {
        if !self.priced[i] {
            return 0;
        }
        let s = 2 * i + usize::from(after);
        if name == ANY {
            return self.fallback[s];
        }
        self.amount
            .get(&(s, name))
            .copied()
            .unwrap_or(self.fallback[s])
    }
}
