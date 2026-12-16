// Shared slot and chart conventions for the two wing checks.
use std::{
    collections::{BTreeMap as Map, BTreeSet as Set, HashMap, HashSet},
    fs::{File, read},
    io::{BufRead, BufReader},
};
type Id = usize;
type Price = i128;
// [0, h, 0] is a triangle. A quadrangle has its actual [i, p, q].
// An exposed position includes the native side bit, 1 after and 0 before.
type Addr = [Id; 3];
type Pos = (Id, usize);
fn tri(n: Id) -> Addr {
    assert!(n > 0 && n < 100000000);
    [0, n, 0]
}
fn rows(s: &str) -> impl Iterator<Item = Vec<Price>> + use<> {
    BufReader::new(File::open(s).unwrap()).lines().map(|r| {
        r.unwrap()
            .split_ascii_whitespace()
            .map(|x| x.parse::<Price>().unwrap())
            .collect()
    })
}
fn le32(d: &[u8]) -> usize {
    u32::from_le_bytes(d[..4].try_into().unwrap()) as usize
}
struct Model {
    selected: Vec<bool>,
    prev: Vec<Id>,
    next: Vec<Id>,
    mark: Vec<bool>,
    edge: Vec<u8>,
}
impl Model {
    fn new() -> Self {
        let rowsel = rows("selected.txt")
            .map(|r| r[0] as usize)
            .collect::<Set<_>>();
        assert_eq!(rowsel.len(), 14004);
        let mut prev = vec![];
        let mut next = vec![];
        let mut selected = vec![];
        let mut mark = vec![];
        for (a, r) in rows("wide.rows").enumerate() {
            let begin = selected.len();
            let d = (r.len() - 5) / 2;
            assert!((4..=24).contains(&d) && 2 * d + 5 == r.len());
            for j in 0..d {
                prev.push(begin + (j + d - 1) % d);
                next.push(begin + (j + 1) % d);
                mark.push(r[6 + 2 * j] == 1296);
                selected.push(rowsel.contains(&a));
            }
        }
        let edge = read("wide.edges").unwrap();
        assert_eq!(selected.len(), 654907);
        assert_eq!(selected.iter().filter(|&&s| s).count(), 87243);
        assert_eq!(edge.len(), 12 * 28997080);
        Self {
            selected,
            prev,
            next,
            mark,
            edge,
        }
    }
    fn raw(&self, k: Id) -> [Id; 3] {
        assert!((1..=28997078).contains(&k));
        let off = (k + 1) * 12;
        std::array::from_fn(|j| le32(&self.edge[off + 4 * j..]))
    }
    fn shape(&self, id: Addr) -> [Pos; 2] {
        let [i, p, q] = id;
        let ends = if q == 0 {
            assert!(i == 0 && p != 0);
            let [a, b, f] = self.raw(p / 2);
            // The exposure has the side opposite to the side at the
            // internal slot. A direct chart flips the bits between lows.
            let signs = [p & 1, (p & 1) ^ usize::from(f < 384)];
            let slots = [a, b];
            std::array::from_fn(|k| {
                let s = slots[k];
                let up = signs[k];
                (if up == 1 { self.prev[s] } else { self.next[s] }, up)
            })
        } else {
            assert!(self.mark[i]);
            let mut answer = [(0, 0); 2];
            for (k, name) in [p, q].into_iter().enumerate() {
                let e = self.raw(name / 2);
                let b = name & 1;
                assert_eq!(e[b], if k == 0 { i } else { self.next[i] });
                let far = e[1 - b];
                let up = k ^ usize::from(e[2] < 384);
                answer[k] = (
                    if up == 1 {
                        self.prev[far]
                    } else {
                        self.next[far]
                    },
                    up,
                );
            }
            answer
        };
        for (s, up) in ends {
            assert_eq!(q != 0, self.mark[if up == 1 { s } else { self.prev[s] }]);
        }
        ends
    }
}
include!("geometry.rs");
include!("wings.rs");
