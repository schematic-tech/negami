// The W comparison uses twice Lambda per part per billion. The low
// prices, radial bounds and exterior transfers are independently
// indexed. An eligible SSS product has a position in e4exact.bin.
type Z = i128;
const LAM: Z = 179_625_600_000;
const SCALE: Z = 2 * LAM;
const DEN: Z = 28_800_000;
const UNIT: Z = SCALE / DEN;
const VOID: Z = -(1i128 << 120);
const SELECTED: usize = 10_055_267;
type Name = [usize; 3];
fn int128(a: &[u8], i: usize) -> Z {
    i128::from_le_bytes(a[i * 16..i * 16 + 16].try_into().unwrap())
}
fn named_values(d: &Path, name: &str) -> impl Iterator<Item = (u8, usize, Z)> + use<> {
    let mut rows = lines(d, name);
    assert_eq!(rows.next().unwrap().parse::<Z>().unwrap(), DEN);
    rows.map(|s| {
        let mut a = s.split_ascii_whitespace();
        let label = a.next().unwrap().as_bytes()[0];
        let id = a.next().unwrap().parse().unwrap();
        let cost = a.next().unwrap().parse().unwrap();
        assert!(a.next().is_none());
        (label, id, cost)
    })
}
fn band_side(l: &Low, radial: usize) -> bool {
    let i = radial / 2;
    l.marked(if radial % 2 == 1 { i } else { l.prev(i) })
}
struct SlotPrices {
    direct: [Z; 2],
    level: Z,
}
struct Auxiliary {
    payment: Map<Name, Z>,
    special: Vec<bool>,
    y: Vec<Z>,
    p: Vec<u8>,
    per_slot: Vec<SlotPrices>,
    band: Vec<Vec<(R, V)>>,
    wild: Vec<V>,
    fees: Map<(usize, Name), Z>,
    fallback: Vec<Z>,
    transfer: Map<Name, Z>,
}
impl Auxiliary {
    fn new(d: &Path, l: &Low) -> Self {
        assert_eq!(LAM % DEN, 0);
        let y = binary(d, "prices.Y", LOW * 16);
        let y = (0..LOW).map(|j| int128(&y, j)).collect();
        let p = binary(d, "prices.P", (RAW + 1) * 16);
        let mut duty = Map::new();
        for (a, k, z) in named_values(d, "duty.txt") {
            assert!(duty.insert((a, k), z).is_none());
        }
        let get = |a, k| duty.get(&(a, k)).copied().unwrap_or(0);
        let mut payment = Map::new();
        let mut special = vec![false; LOW];
        let mut it = rows(d, "active.req");
        while let Some(a) = it.next() {
            if a[0] / 100000000 != 5 {
                continue;
            }
            let key = arr(|j| a[j + 5] as usize);
            let id = a[0] as usize;
            assert_eq!(it.next().unwrap()[0], a[0] + 100000000);
            special[key[0]] = true;
            // The signed amount belongs to this exact triple, even if
            // the duty key is repeated on other requests.
            assert!(
                payment
                    .insert(key, SCALE * (a[4] as Z) + UNIT * get(b'b', id))
                    .is_none()
            );
        }
        assert_eq!(payment.len(), 145980);
        let hot = rows(d, "statall")
            .map(|a| a[0] as usize)
            .collect::<Set<_>>();
        let mut levels = vec![0; LOW];
        for (mode, k, z) in named_values(d, "values.txt") {
            if mode == b'V' && (LOW..2 * LOW).contains(&k) && l.selected[k - LOW] {
                levels[k - LOW] = z;
            }
            if mode == b'v' && k < 2 * LOW && k % 2 == 1 && !l.selected[k / 2] {
                levels[k / 2] = z;
            }
        }
        let per_slot = (0..LOW)
            .map(|i| {
                let a = hot.contains(&l.slots[i].owner);
                let h = if a {
                    get(b'b', i) + get(b'b', 710_000_000 + i)
                } else {
                    0
                };
                let e = if a { get(b'e', i) } else { 1_657_500 * DEN };
                if !l.selected[i] && (l.marked(i) || l.marked(l.prev(i))) {
                    assert_eq!(levels[i], 0);
                }
                let direct = [h, e].map(|p| LAM * Z::from(OPP) + UNIT / 2 * p);
                SlotPrices {
                    direct,
                    level: UNIT * levels[i],
                }
            })
            .collect();
        let mut band = vec![vec![]; 2 * LOW];
        let mut wild = vec![0; 2 * LOW];
        let mut seen = vec![false; 2 * LOW];
        for a in rows(d, "bands.txt") {
            let j = 2 * a[0] as usize + a[1] as usize;
            if !band_side(l, j) {
                continue;
            }
            assert!(l.selected[j / 2]);
            let r = arr(|k| W::try_from(a[k + 2]).unwrap());
            if r == [BL; 6] {
                assert!(!seen[j]);
                seen[j] = true;
                wild[j] = a[8];
            } else {
                band[j].push((r, a[8]));
            }
        }
        for j in 0..2 * LOW {
            if !band_side(l, j) {
                continue;
            }
            assert_eq!(seen[j], l.selected[j / 2]);
            if seen[j] {
                band[j].sort_unstable();
                assert!(band[j].windows(2).all(|w| w[0].0 != w[1].0));
                assert_eq!(wild[j], band[j].iter().map(|p| p.1).max().unwrap_or(V::MIN));
            }
        }
        // Use the same candidate fee table for all exterior openings.
        let mut fallback = vec![0; 2 * LOW];
        let mut fees = Map::new();
        for line in lines(d, "angle.fees") {
            let a = line
                .split_ascii_whitespace()
                .map(|z| z.parse::<Z>().unwrap())
                .collect::<Vec<_>>();
            assert_eq!(a.len(), 6);
            let j = 2 * a[0] as usize + a[1] as usize;
            if !band_side(l, j) {
                continue;
            }
            let key = arr(|k| a[2 + k] as usize);
            let amount = 2 * a[5];
            if key == [0; 3] {
                assert_eq!(fallback[j], 0);
                fallback[j] = amount;
            } else {
                assert!(fees.insert((j, key), amount).is_none());
            }
        }
        assert_eq!(fees.len(),17);
        let yfee = named_values(d, "wings.txt")
            .filter_map(|(a, k, z)| (a == b'Y' && z != 0).then_some((k, z)))
            .collect::<Map<_, _>>();
        let mut transfer = Map::new();
        for line in lines(d, "exterior.txt") {
            if !line.starts_with("Y ") {
                continue;
            }
            let f = line
                .split(|c: char| !c.is_ascii_digit())
                .filter(|q| !q.is_empty())
                .take(6)
                .map(|x| x.parse::<usize>().unwrap())
                .collect::<Vec<_>>();
            if f[1] != 87 {
                continue;
            }
            if let Some(&z) = yfee.get(&f[0]) {
                assert_eq!(f[5], 1);
                assert!(z > 0 && transfer.insert([f[2], f[3], f[4]], UNIT * z).is_none());
            }
        }
        assert_eq!(transfer.len(), 6);
        println!(
            "W requested triples {}, marked angular overrides {}, wing credits {}",
            payment.len(),
            fees.len(),
            transfer.len()
        );
        Self {
            payment,
            special,
            y,
            p,
            per_slot,
            band,
            wild,
            fees,
            fallback,
            transfer,
        }
    }
    fn band_value(&self, o: &Geo, id: usize, inverse: usize, other: R) -> V {
        let m = &self.band[id];
        if !m.is_empty() {
            let word = o.act(inverse, other);
            if let Ok(j) = m.binary_search_by_key(&word, |r| r.0) {
                return m[j].1;
            }
        }
        self.wild[id]
    }
    fn charge(&self, j: usize, key: Name) -> Z {
        self.fees
            .get(&(j, key))
            .copied()
            .unwrap_or(self.fallback[j])
    }
}

struct Selected {
    e4: Vec<u8>,
    wall: Vec<V>,
    level: Vec<Z>,
    exterior: Vec<bool>,
}
impl Selected {
    fn new(d: &Path) -> Self {
        let e4 = binary(d, "e4exact.bin", SELECTED * 16);
        let key = |i: usize| arr::<_, 3, _>(|j| u32_at(&e4, 4 * i + j));
        for j in 1..SELECTED {
            assert!(key(j - 1) < key(j));
        }
        let find = |name: Name| {
            let mut l = 0;
            let mut r = SELECTED;
            while l < r {
                let m = (l + r) / 2;
                if key(m) < name {
                    l = m + 1;
                } else {
                    r = m;
                }
            }
            assert_eq!(key(l), name);
            l
        };
        let mut wall = vec![EMPTY; SELECTED];
        let mut counts = [0; 4];
        for r in rows(d, "wall.rules") {
            let i = find([r[0] as usize, r[1] as usize, r[2] as usize]);
            assert!(r[3] >= -1);
            assert_eq!(std::mem::replace(&mut wall[i], r[3]), EMPTY);
            counts[0] += 1;
            counts[1] += usize::from(r[3] >= 0);
        }
        let mut level = Vec::with_capacity(SELECTED);
        for p in binary(d, "radial.pwb", 32 * (SELECTED + 13202458)).chunks_exact(32) {
            if u32_at(p, 0) != 87 {
                continue;
            }
            let i = level.len();
            assert_eq!(key(i), arr(|j| u32_at(p, j + 1)));
            let v = int128(p, 1);
            assert_eq!(v != VOID, wall[i] != EMPTY && wall[i] >= 0);
            level.push(v);
        }
        assert_eq!(level.len(), SELECTED);
        let mut exterior = vec![false; SELECTED];
        for p in binary(d, "obs.bin", 28 * 5_552_512).chunks_exact(28) {
            if u32_at(p, 0) != 87 || u32_at(p, 4) != 1 {
                continue;
            }
            let i = find(arr(|j| u32_at(p, j + 1)));
            counts[2] += 1;
            counts[3] += usize::from(!std::mem::replace(&mut exterior[i], true));
        }
        println!("W selected raw high, finite high, exterior rows, distinct exterior {counts:?}");
        Self {
            e4,
            wall,
            level,
            exterior,
        }
    }
    fn name(&self, i: usize) -> Name {
        arr(|j| u32_at(&self.e4, 4 * i + j))
    }
}
