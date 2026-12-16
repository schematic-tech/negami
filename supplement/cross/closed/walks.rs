//! Sum the doubled excess of every compatible rooted short walk. The walk
//! search never imposes a least-root condition or quotients its paths.
use crate::model::*;
use std::{
    collections::HashMap,
    sync::atomic::{AtomicUsize, Ordering},
};

type Key = (usize, usize, usize);

/// Amounts in units of 1/Lambda. All signs use the first slot of a raw
/// representative. Default turn prices are used at every turn.
struct Prices {
    turn: Vec<i128>,
    contact: Vec<i128>,
    old: HashMap<Key, i128>,
}
impl Prices {
    fn read() -> Self {
        assert_eq!(DEN % U, 0);
        let mut turn = input("slots.txt")
            .lines()
            .map(|s| nums(s)[0] * DEN)
            .collect::<Vec<_>>();
        assert_eq!(turn.len(), NS);
        let mut contact = vec![0; NE + 1];
        let mut used = vec![false; NS];
        let f = input("closed.txt");
        let mut rows = f.lines();
        assert_eq!(nums(rows.next().unwrap()), [DEN]);
        for row in rows {
            let a = nums(&row[1..]);
            assert_eq!(a.len(), 2);
            let id = usize::try_from(a[0]).unwrap();
            let amount = a[1];
            assert_ne!(amount, 0);
            match row.as_bytes()[0] {
                b'p' => {
                    assert!(id > 0 && contact[id] == 0);
                    contact[id] = amount;
                }
                b'y' => {
                    assert!(!used[id]);
                    used[id] = true;
                    turn[id] += amount;
                }
                _ => panic!("unknown price"),
            }
        }
        assert!(used.into_iter().all(|x| x));
        assert_eq!(contact.iter().filter(|&&x| x != 0).count(), 4_277_590);
        let mut old = HashMap::new();
        for row in input("pairs.txt").lines() {
            let [i, j, g, p, _]: [i128; 5] = nums(row).try_into().unwrap();
            let [i, j, g] = [i, j, g].map(|q| usize::try_from(q).unwrap());
            assert!(old.insert((i, j, g), p * DEN).is_none());
        }
        Self { turn, contact, old }
    }

    fn check_owners(&self, b: &Book) {
        let mut balances = vec![];
        for r in &b.rows {
            let turns = self.turn[r.start..r.start + r.size].iter().sum::<i128>();
            let balance = r.score12 * (DEN / U) + 209000 * DEN * r.defect() + turns;
            assert!(
                balance >= 0,
                "owner starting at {} has balance {balance}",
                r.start
            );
            assert_eq!(balance == 0, r.selected);
            balances.push(balance);
        }
        balances.sort_unstable();
        let zero = balances.partition_point(|&x| x == 0);
        println!(
            "Owner numerator range {} to {}, zero {zero}, smallest positive {}",
            balances[0],
            balances.last().unwrap(),
            balances[zero]
        );
    }
}

// A direction describes the slot by which we depart a turn. For the
// turn after i these are i (first) and its cyclic successor (second).
const FIRST: usize = 1;
const SECOND: usize = 0;

#[derive(Clone, Copy)]
struct Edge {
    target: u32, // 96 * destination turn + chart into the source frame
    side: i32,   // +k after and -k before the first slot of representative k
}
impl Edge {
    fn new(turn: usize, chart: usize, side: i32) -> Self {
        Self {
            target: u32::try_from(96 * turn + chart).unwrap(),
            side,
        }
    }
    fn turn(self) -> u32 {
        self.target / 96
    }
    fn chart(self) -> usize {
        (self.target % 96) as usize
    }
}
#[derive(Clone, Default)]
struct Value {
    costs: [i128; 2],
    fixed: usize, // 0 ordinary, 1 fixed direct, 2 fixed reflected
}
struct Graph {
    adj: Vec<[Vec<Edge>; 2]>,
    values: Vec<Value>,
}
impl Graph {
    fn build(b: &Book, register: &Register) -> Self {
        let mut prices = Prices::read();
        prices.check_owners(b);
        let mut adj = (0..NS)
            .map(|_| [Vec::new(), Vec::new()])
            .collect::<Vec<_>>();
        let mut values = vec![Value::default(); NE + 1];
        let mut count = [0usize; 3];
        let mut mirror_charged = 0;
        let mut selected = 0;
        let mut min_side = i128::MAX;
        let mut max_side = i128::MIN;
        for (k, value) in values.iter_mut().enumerate().skip(1) {
            let Contact {
                i,
                j,
                g,
                side,
                grant,
                ..
            } = register.get(k);
            if side[0] == i64::MAX {
                assert_eq!(prices.contact[k], 0);
                continue;
            }
            selected += usize::from(b.row(i).selected && b.row(j).selected);
            let inverse = b.ch.inv[g];
            let direct = g < 48;
            let fixed = i == j && g == inverse;
            let old = prices.old.remove(&(i, j, g)).unwrap_or(0);
            let p = old + prices.contact[k];
            assert!(grant >= 0 && grant % 12 == 0);
            if fixed && direct {
                assert_eq!((old, prices.contact[k]), (0, 0));
            }
            if fixed && !direct && p != 0 {
                mirror_charged += 1;
            }
            value.fixed = if fixed { 1 + usize::from(!direct) } else { 0 };
            count[value.fixed] += 1;
            for (ord, &raw) in side.iter().enumerate() {
                assert_eq!(raw % 2, 0);
                let after = ord == 0;
                let far_after = after != direct;
                let left = if after { i } else { b.prev[i] };
                let right = if far_after { j } else { b.prev[j] };
                assert_eq!(b.mark(left), b.mark(right));
                assert!(grant == 0 || b.mark(left));
                let sign = if after { 1 } else { -1 };
                let other_price = if direct { -p } else { p };
                assert_eq!(sign * p, if far_after { other_price } else { -other_price });
                let cost = (i128::from(raw) * 2 - i128::from(grant)) * (DEN / U)
                    + prices.turn[left]
                    + prices.turn[right]
                    + 2 * sign * p;
                min_side = min_side.min(cost);
                max_side = max_side.max(cost);
                value.costs[ord] = cost;

                // A reversed reading of this same physical side uses the
                // already computed cost. For a fixed contact the two passes
                // over the sides already cover every possible departure.
                let signed = i32::try_from(sign * k as i128).unwrap();
                adj[left][usize::from(after)].push(Edge::new(right, g, signed));
                if !fixed {
                    adj[right][usize::from(far_after)].push(Edge::new(left, inverse, signed));
                } else if direct {
                    assert_eq!(side[0], side[1]);
                } else {
                    assert_eq!(left, right);
                }
            }
            if fixed && direct {
                assert_eq!(value.costs[0], value.costs[1]);
            }
        }
        assert!(prices.old.is_empty());
        let mut arcs = 0;
        let mut max_degree = 0;
        for directions in &mut adj {
            for d in directions {
                d.sort_unstable_by_key(|e| e.target);
                assert!(d.windows(2).all(|q| q[0].target < q[1].target));
                arcs += d.len();
                max_degree = max_degree.max(d.len());
            }
        }
        println!("Ordinary, direct fixed and reflected fixed {count:?}, both selected {selected}");
        println!("Reflected fixed with nonzero combined price {mirror_charged}");
        println!("Directed side readings {arcs}, largest departure list {max_degree}");
        println!("Doubled side cost range {min_side} to {max_side}");
        Self { adj, values }
    }

    /// Visit all two-step paths. On a direct step, leaving a turn by its
    /// first slot brings us to the second slot at the next turn, freeing
    /// its first slot again. Reflection reverses this rule.
    #[inline]
    fn paths(&self, b: &Book, i: usize, dir: usize, mut visit: impl FnMut(Edge, Edge, usize)) {
        for &a in &self.adj[i][dir] {
            let g = a.chart();
            let onward = dir ^ usize::from(g >= 48);
            for &z in &self.adj[a.turn() as usize][onward] {
                let h = b.ch.mul[g][z.chart()];
                visit(a, z, h);
            }
        }
    }
}

#[derive(Default)]
struct Report {
    all: u64,
    least: u64,
    equal: u64,
    nontrivial: u64,
    same_row: u64,
    same_turn: u64,
    same_contact: u64,
    fixed_direct: u64,
    fixed_reflected: u64,
    diagonal: [u64; 3],
    lo: i128,
    hi: i128,
    below: i128,
}
impl Report {
    fn new() -> Self {
        Self {
            lo: i128::MAX,
            hi: i128::MIN,
            below: i128::MIN,
            ..Self::default()
        }
    }

    // All filtering has already ended. Repetitions, ties, and the least-root
    // condition are counted here only for comparison with other traversals.
    #[inline]
    fn check<const N: usize>(
        &mut self,
        b: &Book,
        d: &Graph,
        turns: [u32; N],
        sides: [i32; N],
        chart: usize,
    ) {
        let mut sum = 0;
        let mut symmetric = false;
        let mut same_row = false;
        let mut same_turn = false;
        let mut same_contact = false;
        let mut direct = false;
        let mut reflected = false;
        for a in 0..N {
            let v = turns[a] as usize;
            let k = sides[a];
            let value = &d.values[k.unsigned_abs() as usize];
            sum += value.costs[usize::from(k < 0)];
            direct |= value.fixed == 1;
            reflected |= value.fixed == 2;
            symmetric |= b.row(v).sym > 1;
            for h in 0..a {
                same_row |= b.owner[v] == b.owner[turns[h] as usize];
                same_turn |= v == turns[h] as usize;
                same_contact |= sides[h].unsigned_abs() == k.unsigned_abs();
            }
        }
        assert!(
            sum <= 0,
            "positive doubled excess {sum}, turns {turns:?}, signed sides {sides:?}"
        );
        self.all += 1;
        self.lo = self.lo.min(sum);
        self.hi = self.hi.max(sum);
        self.equal += u64::from(sum == 0);
        if sum < 0 {
            self.below = self.below.max(sum);
        }
        self.nontrivial += u64::from(symmetric);
        self.same_row += u64::from(same_row);
        self.same_turn += u64::from(same_turn);
        self.same_contact += u64::from(same_contact);
        self.fixed_direct += u64::from(direct);
        self.fixed_reflected += u64::from(reflected);
        self.least += u64::from(turns.iter().all(|&t| turns[0] <= t));
        if N == 4 {
            let fixed = turns[0] == turns[2] && b.ch.inv[chart] == chart;
            self.diagonal[if fixed {
                1 + usize::from(chart >= 48)
            } else {
                0
            }] += 1;
        }
    }
    fn merge(&mut self, r: Self) {
        self.lo = self.lo.min(r.lo);
        self.hi = self.hi.max(r.hi);
        self.below = self.below.max(r.below);
        self.all += r.all;
        self.least += r.least;
        self.equal += r.equal;
        self.nontrivial += r.nontrivial;
        self.same_row += r.same_row;
        self.same_turn += r.same_turn;
        self.same_contact += r.same_contact;
        self.fixed_direct += r.fixed_direct;
        self.fixed_reflected += r.fixed_reflected;
        for j in 0..3 {
            self.diagonal[j] += r.diagonal[j];
        }
    }
    fn print(&self, name: &str) {
        assert!(self.all > 0 && self.hi == 0 && self.below > i128::MIN);
        println!(
            "{name} rooted {}, least-root {}, zero {}",
            self.all, self.least, self.equal
        );
        println!(
            "  Doubled excess {} to {}, greatest negative {}",
            self.lo, self.hi, self.below
        );
        println!(
            "  Symmetric owner {}, repeated row {}, turn {}, contact {}",
            self.nontrivial, self.same_row, self.same_turn, self.same_contact
        );
        println!(
            "  With direct fixed {}, reflected fixed {}",
            self.fixed_direct, self.fixed_reflected
        );
    }
}

// For one root, address an arrival by its turn and the complete chart into
// the root frame. Starting in opposite directions and reaching the same
// state forces complementary arrival slots, including on a tied diagonal.
struct Half {
    via: u32,
    first: i32,
    second: i32,
    link: i32,
}
fn worker(b: &Book, graph: &Graph, ticket: &AtomicUsize) -> [Report; 2] {
    let mut triangles = Report::new();
    let mut quads = Report::new();
    let mut head = vec![0i32; NS * 96];
    let mut clear = vec![];
    let mut halves = vec![];
    loop {
        let start = ticket.fetch_add(32, Ordering::Relaxed);
        if start >= NS {
            break;
        }
        for i in start..(start + 32).min(NS) {
            if graph.adj[i].iter().any(Vec::is_empty) {
                continue;
            }
            if !b.mark(i) {
                // A one-step return with a given turn and chart is unique.
                for &z in &graph.adj[i][FIRST] {
                    assert_eq!(head[z.target as usize], 0);
                    head[z.target as usize] = z.side;
                    clear.push(z.target as usize);
                }
                graph.paths(b, i, SECOND, |a, z, h| {
                    let side = head[z.turn() as usize * 96 + h];
                    if side != 0 {
                        triangles.check(
                            b,
                            graph,
                            [i as u32, a.turn(), z.turn()],
                            [a.side, z.side, side],
                            h,
                        );
                    }
                });
            } else {
                // For a quadrangle keep a linked list of ALL first paths at
                // every arrival. Position zero denotes the empty list.
                halves.clear();
                graph.paths(b, i, FIRST, |a, z, h| {
                    let key = z.turn() as usize * 96 + h;
                    if head[key] == 0 {
                        clear.push(key);
                    }
                    halves.push(Half {
                        via: a.turn(),
                        first: a.side,
                        second: z.side,
                        link: head[key],
                    });
                    head[key] = i32::try_from(halves.len()).unwrap();
                });
                graph.paths(b, i, SECOND, |a, z, h| {
                    let mut pos = head[z.turn() as usize * 96 + h];
                    while pos != 0 {
                        let half = &halves[pos as usize - 1];
                        quads.check(
                            b,
                            graph,
                            [i as u32, a.turn(), z.turn(), half.via],
                            [a.side, z.side, half.second, half.first],
                            h,
                        );
                        pos = half.link;
                    }
                });
            }
            for key in clear.drain(..) {
                head[key] = 0;
            }
        }
    }
    [triangles, quads]
}

pub fn verify(b: &Book, register: Register) {
    let graph = Graph::build(b, &register);
    drop(register);
    let ticket = AtomicUsize::new(0);
    let mut triangles = Report::new();
    let mut quads = Report::new();
    std::thread::scope(|scope| {
        let mut workers = vec![];
        for _ in 0..WORKERS {
            workers.push(scope.spawn(|| worker(b, &graph, &ticket)));
        }
        for job in workers {
            let [t, q] = job.join().unwrap();
            triangles.merge(t);
            quads.merge(q);
        }
    });
    triangles.print("Triangles");
    quads.print("Quadrangles");
    let [ordered, direct, reflected] = quads.diagonal;
    assert_eq!(ordered + direct + reflected, quads.all);
    assert!(ordered % 2 == 0 && reflected % 4 == 0);
    let paired = ordered / 2 + direct + reflected / 4;
    println!(
        "Diagonal counts {:?}, implied pair count {paired}",
        quads.diagonal
    );
    assert_eq!(paired, 568_022_592);
}
