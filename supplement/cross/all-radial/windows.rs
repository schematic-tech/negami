//! Literal window tests. A four-word window is represented by its prefix
//! in Fit3 and one bit for the terminal word.
use super::*;
const WIDTH: usize = (BL as usize).div_ceil(64);
type Bits = [u64; WIDTH];
fn put(bits: &mut Bits, k: u16) -> bool {
    let item = &mut bits[usize::from(k) / 64];
    let flag = 1u64 << (k % 64);
    let fresh = *item & flag == 0;
    *item |= flag;
    fresh
}
fn images<const M: usize>(c: &Charts, file: &str, mut emit: impl FnMut([u16; M])) {
    for line in lines(file) {
        let a = ints::<M>(&line);
        assert!(a.iter().all(|&i| i < usize::from(BL)));
        for g in 0..96 {
            let mut image = a.map(|i| c.word[g][i]);
            if g >= 48 {
                image.reverse();
            }
            emit(image);
        }
    }
}

pub struct Windows {
    triple: HashMap<[u16; 3], usize>,
    fourth: Vec<Bits>,
    after: HashMap<[u16; 2], [Bits; 2]>,
}
impl Windows {
    pub fn new(c: &Charts) -> Self {
        let mut triple = HashMap::with_capacity(1_200_816);
        let mut after = HashMap::<[u16; 2], [Bits; 2]>::new();
        images(c, "../base/language-tables/fit3.tsv", |[a, b, z]| {
            let id = triple.len();
            triple.entry([a, b, z]).or_insert(id);
            let opposite = c.word[48][c.star[z as usize] as usize];
            for start in [a, BL] {
                let e = after.entry([start, b]).or_insert([[0; WIDTH]; 2]);
                put(&mut e[0], z);
                put(&mut e[1], opposite);
            }
        });
        assert_eq!(triple.len(), 1_200_816);
        let mut fourth = vec![[0; WIDTH]; triple.len()];
        let mut erased = HashMap::<[u16; 2], Bits>::new();
        let mut count = 0;
        images(c, "../base/language-tables/fit4.tsv", |[a, b, u, v]| {
            count += usize::from(put(&mut fourth[triple[&[a, b, u]]], v));
            put(erased.entry([b, u]).or_insert([0; WIDTH]), v);
        });
        assert_eq!(count, 22_711_152);
        println!("Literal third and fourth windows {} {count}", triple.len());
        // Extend after counting the exact triples. Queries on triangles
        // ask only for nonblank prefixes. A marked fourth turn may have
        // either outer word erased.
        for ([b, u], set) in erased {
            assert!(triple.insert([BL, b, u], fourth.len()).is_none());
            fourth.push(set);
        }
        Self {
            triple,
            fourth,
            after,
        }
    }
    #[inline]
    pub fn step(&self, u: Record, v: Record) -> bool {
        let [a, b, c, d] = [u[3], u[4], u[5], v[2]];
        if a == BL {
            return d == BL || self.triple.contains_key(&[b, c, d]);
        }
        let Some(&index) = self.triple.get(&[a, b, c]) else {
            return false;
        };
        d == BL || self.fourth[index][usize::from(d) / 64] & (1u64 << (d % 64)) != 0
    }
    #[inline]
    pub fn face(&self, u: Record, v: Record, w: Record) -> bool {
        u[0] == BL || (self.step(u, v) && self.step(v, w) && self.step(w, u))
    }
    pub fn pair_exteriors(&self, l: Record, r: Record) -> bool {
        assert!(l[2] == BL && r[2] == BL);
        let Some(a) = self.after.get(&[l[0], l[1]]) else {
            return false;
        };
        let Some(b) = self.after.get(&[r[0], r[1]]) else {
            return false;
        };
        a[0].iter().zip(&b[1]).any(|(&x, &y)| x & y != 0)
    }
    pub fn fourth_turn(&self, b: Record, a: Record) -> bool {
        let Some(&k) = self.triple.get(&[b[0], b[1], a[1]]) else {
            return false;
        };
        let d = a[2];
        if d == BL {
            self.fourth[k].iter().any(|&v| v != 0)
        } else {
            self.fourth[k][usize::from(d) / 64] & (1u64 << (d % 64)) != 0
        }
    }
}
