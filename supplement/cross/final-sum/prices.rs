// Only literal files from the common input directory are read here.
// All indices remain native, except for scaling price numerators.
use super::*;

pub fn attach_levels(low: &mut [Slot]) {
    for line in text("passive.txt").lines() {
        let [_, u, t, a, b, c, d, e, f] = ints::<9>(line);
        if t == 0 && [a, b, c, d, e, f] == [BLANK as i128; 6] {
            let s = &mut low[u as usize];
            assert!(!s.selected && !s.enabled);
            s.enabled = true;
        }
    }
    for line in text("levels.txt").lines() {
        let [_, u, _, _, _] = ints::<5>(line);
        low[u as usize].observed = true;
    }
    let values = text("values.txt");
    let mut lines = values.lines();
    assert_eq!(number(lines.next().unwrap()), D1);
    for line in lines {
        let mut t = fields(line);
        let kind = t.next().unwrap();
        let key = index(t.next().unwrap());
        let v = number(t.next().unwrap()) * (PPB / D1);
        assert!(t.next().is_none());
        match kind {
            "V" if (N..2 * N).contains(&key) && low[key - N].selected => low[key - N].exterior = v,
            "v" if key % 2 == 1 && key < 2 * N && !low[key / 2].selected => low[key / 2].exterior = v,
            "V" if (2 * N..4 * N).contains(&key) && low[(key - 2 * N) / 2].selected => {
                low[(key - 2 * N) / 2].q[key % 2] = v;
            }
            "V" | "v" | "J" => {}
            _ => unreachable!(),
        }
    }
    let mut known = vec![[false; 2]; N];
    for line in text("radial.bands").lines() {
        let [u, t, a, b, c, d, e, f, v] = ints::<9>(line);
        if [a, b, c, d, e, f] != [BLANK as i128; 6] {
            continue;
        }
        let (u, t) = (u as usize, t as usize);
        assert!(low[u].enabled && !known[u][t]);
        known[u][t] = true;
        if v != i64::MIN as i128 {
            low[u].high[t] = Some(v * (PPB / D1));
        }
    }
    let mut enabled = [0; 2];
    for u in 0..N {
        let s = &low[u];
        if !s.selected && (s.marked() || low[s.prev].marked()) {
            assert_eq!(s.exterior, 0);
            assert!(!s.enabled);
        }
        if s.enabled {
            enabled[s.selected as usize] += 1;
            assert_eq!(known[u], [true, true]);
        } else {
            assert!(!s.selected && !s.observed);
            low[u].high = [Some(0); 2];
        }
    }
    assert_eq!(enabled, [7364, 87243]);
    for line in text("e119exc.txt").lines() {
        let [u, v] = ints::<2>(line);
        assert!((1..16).contains(&v));
        assert_eq!(low[u as usize].exception, 0);
        low[u as usize].exception = v as usize;
    }
    println!("Enabled O and S {enabled:?}");
}
fn prices(path: &str) -> HashMap<(u8, usize), i128> {
    let mut tab = HashMap::new();
    let file = text(path);
    let mut lines = file.lines();
    assert_eq!(number(lines.next().unwrap()), D1);
    for line in lines {
        let mut t = fields(line);
        let c = t.next().unwrap().as_bytes();
        assert_eq!(c.len(), 1);
        let key = index(t.next().unwrap());
        let v = number(t.next().unwrap()) * (PPB / D1);
        assert!(t.next().is_none());
        assert_eq!(tab.insert((c[0], key), v), None);
    }
    tab
}
pub struct Book {
    duty: HashMap<(u8, usize), i128>,
    pub ispec: HashSet<usize>,
    pub pspec: HashMap<usize, i128>,
    pub wspec: HashMap<Triple, (i128, i128)>,
    pub gamma: HashMap<Triple, i128>,
    pub omega: Vec<i32>,
    pub ee85: Vec<i32>,
    pub e37: Vec<i32>,
    wing_w: HashMap<Face, i128>,
    wing_y: HashMap<Face, i128>,
    wing_z: HashMap<(usize, Face), i128>,
    wing_x: HashMap<(usize, Record), i128>,
    angle: HashMap<(usize, Triple), i128>,
}
impl Book {
    pub fn read() -> Self {
        let duty = prices("duty.txt");
        let mut ispec = HashSet::new();
        let mut pspec = HashMap::new();
        let mut wspec = HashMap::new();
        let file = text("active.req");
        let mut iter = file.lines();
        while let Some(line) = iter.next() {
            let [j, _, _, _, v, i, p, q] = ints::<8>(line);
            let j = usize::try_from(j).unwrap();
            match j / 100_000_000 {
                4 => {
                    let r = j - 400_000_000;
                    if let Some(old) = pspec.insert(r, v * PPB) {
                        assert_eq!(old, v * PPB);
                    }
                }
                5 => {
                    let k = [i, p, q].map(|x| usize::try_from(x).unwrap());
                    let price = duty.get(&(b'b', j)).copied().unwrap_or_default();
                    assert_eq!(wspec.insert(k, (v * PPB, price)), None);
                    let continuation = ints::<8>(iter.next().unwrap());
                    assert_eq!(continuation[0], j as i128 + 100_000_000);
                }
                6 => {
                    assert!(ispec.insert(j - 600_000_000));
                }
                _ => unreachable!(),
            }
        }
        assert_eq!((ispec.len(), pspec.len(), wspec.len()), (315, 21350, 145980));
        let mut gamma = HashMap::new();
        for line in text("gamma.txt").lines() {
            let [i, t, u, z] = ints::<4>(line);
            let key = [i, t, u].map(|x| usize::try_from(x).unwrap());
            if (t == 0) ^ (u == 0) {
                assert_eq!(gamma.insert(key, z * PPB), None);
            }
        }
        let omega = array("oePW7.bin", 58_000_000 + 2 * N, i32::from_le_bytes);
        let ee85 = array("ee85.bin", 58_000_000 + 2 * N, i32::from_le_bytes);
        let e37 = array("e37single.bin", 2 * N, i32::from_le_bytes);
        let mut other = prices("wings.txt");
        let mut wing_w = HashMap::new();
        let mut wing_y = HashMap::new();
        let mut wing_z = HashMap::new();
        let mut wing_x = HashMap::new();
        // Z numbers the AFTER side even. X uses a literal sign.
        for line in text("tt.txt").lines() {
            let mut it = fields(line);
            let letter = it.next().unwrap().as_bytes()[0];
            let id = index(it.next().unwrap());
            let v = other.remove(&(letter, id)).unwrap();
            assert!(v >= 0);
            let side = if letter == b'Z' { Some(index(it.next().unwrap()) ^ 1) } else { None };
            let mut face = [0; 5];
            face[0] = it.next().unwrap().as_bytes()[0] as usize;
            assert!(matches!(face[0], I | P));
            let n = if face[0] == I { 4 } else { 5 };
            for x in &mut face[1..n] {
                *x = index(it.next().unwrap());
            }
            assert!(it.next().is_none());
            if let Some(s) = side {
                assert_eq!(wing_z.insert((s, face), v), None);
            } else {
                assert_eq!(letter, b'W');
                assert_eq!(wing_w.insert(face, v), None);
            }
        }
        for line in text("exterior.txt").lines() {
            let mut t = fields(line);
            let letter = t.next().unwrap().as_bytes()[0];
            let id = index(t.next().unwrap());
            let v = other.remove(&(letter, id)).unwrap();
            assert!(v >= 0);
            if letter == b'Y' {
                let key = std::array::from_fn(|_| index(t.next().unwrap()));
                assert_eq!(wing_y.insert(key, v), None);
                assert_eq!(t.count(), 6);
            } else {
                assert_eq!(letter, b'X');
                let u = index(t.next().unwrap());
                let sign = number(t.next().unwrap());
                assert_eq!(sign.abs(), 1);
                let key = (
                    2 * u + usize::from(sign > 0),
                    std::array::from_fn(|_| t.next().unwrap().parse().unwrap()),
                );
                assert!(t.next().is_none());
                assert_eq!(wing_x.insert(key, v), None);
            }
        }
        assert!(other.is_empty());
        let mut angle = HashMap::new();
        for line in text("angle.fees").lines() {
            let [u, t, a, b, c, n] = ints::<6>(line);
            assert!(t == 0 || t == 1);
            let key = ((2 * u + t) as usize, [a, b, c].map(|x| usize::try_from(x).unwrap()));
            assert_eq!(angle.insert(key, 2 * n), None);
        }
        assert_eq!(angle.len(), 374);
        let pos = |values: Vec<&i128>| values.iter().filter(|&&&x| x > 0).count();
        let wing = [
            pos(wing_w.values().collect()),
            pos(wing_z.values().collect()),
            pos(wing_y.values().collect()),
            pos(wing_x.values().collect()),
        ];
        assert_eq!(wing, [90, 25912, 835, 48101]);
        println!(
            "Triangle overrides {} {} W {} positive wings {wing:?} angles {}",
            ispec.len(),
            pspec.len(),
            wspec.len(),
            angle.len()
        );
        Self { duty, ispec, pspec, wspec, gamma, omega, ee85, e37, wing_w, wing_y, wing_z, wing_x, angle }
    }
    pub fn duty(&self, c: u8, key: usize) -> i128 {
        self.duty.get(&(c, key)).copied().unwrap_or_default()
    }
    pub fn angle(&self, end: End, addr: Triple) -> i128 {
        // A specific ZERO overrides a nonzero default. This lookup is per occurrence.
        self.angle
            .get(&(end.side(), addr))
            .or_else(|| self.angle.get(&(end.side(), [0; 3])))
            .copied()
            .unwrap_or_default()
    }
    pub fn credit(&self, face: Face, exterior: bool) -> i128 {
        let w = self.wing_w.get(&face).copied().unwrap_or_default();
        if exterior { w + self.wing_y.get(&face).copied().unwrap_or_default() } else { w }
    }
    pub fn debit(&self, end: End, face: Face, record: Option<Record>) -> i128 {
        let z = self.wing_z.get(&(end.side(), face)).copied().unwrap_or_default();
        z + record.and_then(|r| self.wing_x.get(&(end.side(), r))).copied().unwrap_or_default()
    }
}
