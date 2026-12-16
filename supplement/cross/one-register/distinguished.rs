// Recompute the register bonus from literal records and compare every
// declaration with a distinguished position to the anchored enumeration.
const TARGET: [Key; 2] = [
    [783, 473, 219, 582, 814, 897],
    [733, 473, 219, 582, 814, 897],
];
fn slot_record(m: &Map, w: &[W], i: usize) -> Key {
    let d = w.len() / 2;
    let x = w[2 * i];
    let prev = (i + d - 1) % d;
    let y = w[2 * i + 1];
    let t = w[2 * prev + 1];
    [
        if t == BL { BL } else { w[2 * prev] },
        x,
        if y == BL { BL } else { w[2 * ((i + 1) % d)] },
        y,
        m.d.inv[x as usize],
        if t == BL { BL } else { m.d.inv[t as usize] },
    ]
}
fn chart(m: &Map, e: Key, g: usize) -> Key {
    assert!(g < 96);
    act(m, if g < 48 { e } else { flip(&m.d, e) }, g % 48)
}
const EXTRA: I = 34 * (D / 1000);
const CALL_CAP: i128 = 17_000_000;
type Anchored = BTreeMap<Vec<u16>, (i64, i64)>;
struct Distinguished {
    targets: HashSet<Key>,
    watch: [bool; 1296],
}
impl Distinguished {
    fn new(m: &Map) -> Self {
        let mut t = Self {
            targets: HashSet::new(),
            watch: [false; 1296],
        };
        for e in TARGET {
            for g in 0..96 {
                let x = chart(m, e, g);
                assert!(t.targets.insert(x));
                assert_eq!(nx(m, e), nx(m, x));
                t.watch[x[1] as usize] = true;
            }
        }
        assert_eq!(t.targets.len(), 192);
        println!("Distinguished records {}", t.targets.len());
        t
    }
    fn weight(&self, z: &mut System, cache: &HashMap<Key, u32>) {
        // Determine the shift from literal records after compression. Every
        // realization of the same compressed tag must make the same choice.
        let mut paid = vec![None; z.tags.len()];
        let mut literal = 0;
        for (e, &id) in cache {
            let t = self.targets.contains(e);
            let v = paid[id as usize].get_or_insert(t);
            assert_eq!(*v, t);
            literal += usize::from(t);
        }
        let mut k = 0;
        for (tag, charge) in z.tags.iter_mut().zip(paid) {
            if charge.unwrap() {
                tag.cost -= EXTRA;
                k += 1;
            }
        }
        println!("Weighted literal records in graph {literal} weighted tags {k}");
    }
}
#[derive(Default)]
struct Incidences {
    histogram: [usize; 25],
    matched: [usize; 2],
}
impl Incidences {
    fn check(&mut self, m: &Map, t: &Distinguished, anchored: &mut Anchored, w: &[W], s: I) {
        let d = (w.len() / 2) as i64;
        let targets = (0..d as usize)
            .filter(|&i| t.watch[w[2 * i] as usize] && t.targets.contains(&slot_record(m, w, i)))
            .count() as i64;
        assert!(s < TAU * d + EXTRA * targets);
        self.histogram[targets as usize] += 1;
        if targets > 0 {
            assert_eq!(anchored.remove(w), Some((s, targets)));
            self.matched[usize::from(s >= TAU * d)] += 1;
        }
    }
    fn report(&self) {
        println!(
            "Target multiplicities {:?} matched uniform and extra {:?}",
            self.histogram, self.matched
        );
        assert_eq!(self.matched, [30327, 4606]);
    }
}
