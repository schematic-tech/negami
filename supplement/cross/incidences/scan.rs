const RECORD_BYTES: u64 = 40;
const BLOCK: usize = 2048;
struct Charts {
    inverse: [usize; 96],
    product: [[usize; 96]; 96],
}
fn transform(o: &Geo, e: R, g: usize) -> R {
    o.tr(if g < 48 { e } else { o.i(e) }, g % 48)
}
impl Charts {
    fn new(o: &Geo) -> Self {
        let inverse = arr(|i| o.inv[i % 48] + 48 * (i / 48));
        let direct: [[usize; 48]; 48] = arr(|i| {
            arr(|j| {
                (0..48)
                    .find(|&k| {
                        (0..=1296).all(|w| o.action[k][w] == o.action[i][o.action[j][w] as usize])
                    })
                    .unwrap()
            })
        });
        let product = arr(|i| arr(|j| direct[i % 48][j % 48] + 48 * ((i / 48) ^ (j / 48))));
        for i in 0..96 {
            assert_eq!(product[i][inverse[i]], 0);
        }
        Self { inverse, product }
    }
}
fn u32at(bytes: &[u8], i: usize) -> u32 {
    u32::from_le_bytes(bytes[4 * i..4 * i + 4].try_into().unwrap())
}
fn i64at(bytes: &[u8], i: usize) -> V {
    i64::from_le_bytes(bytes[16 + 8 * i..24 + 8 * i].try_into().unwrap())
}

// Boundary searches are for work distribution only. Each record from
// position zero to EOF belongs to exactly one checked block.
fn boundaries(path: &Path) -> Vec<u64> {
    let mut f = File::open(path).unwrap();
    let bytes = f.metadata().unwrap().len();
    assert_eq!(bytes % RECORD_BYTES, 0);
    let n = bytes / RECORD_BYTES;
    let mut cuts = vec![0];
    for i in (BLOCK..LOW).step_by(BLOCK) {
        let (mut begin, mut end) = (*cuts.last().unwrap(), n);
        while begin < end {
            let mid = (begin + end) / 2;
            f.seek(SeekFrom::Start(mid * RECORD_BYTES)).unwrap();
            let mut x = [0; 4];
            f.read_exact(&mut x).unwrap();
            if u32::from_le_bytes(x) < i as u32 {
                begin = mid + 1;
            } else {
                end = mid;
            }
        }
        cuts.push(begin);
    }
    cuts.push(n);
    cuts
}
#[derive(Default)]
struct Summary {
    // Rows are LL and LH. Columns distinguish the two orientations
    // and the four patterns of marks in the low frame.
    raw: [u64; 2],
    cases: [[u64; 8]; 2],
    grants: [u64; 2],
    totals: [[i128; 3]; 2],
    ll_start: Option<u64>,
}
struct Scan<'a> {
    o: &'a Geo,
    q: &'a Tables,
    slots: &'a [Slot],
    maps: Charts,
    by_record: Map<R, Vec<u32>>,
}
impl Scan<'_> {
    fn block(
        &self,
        file: &mut BufReader<File>,
        range: Range<usize>,
        records: Range<u64>,
    ) -> Summary {
        let o = self.o;
        let mut summary = Summary::default();
        file.seek(SeekFrom::Start(records.start * RECORD_BYTES))
            .unwrap();
        let mut at = records.start;
        let mut candidates = vec![];
        for i in range {
            let local = &self.slots[i];
            let e = local.end[0];
            let goal = x(e);
            let marks = usize::from(e[0] == BL) + 2 * usize::from(e[2] == BL);
            // Enumerate remote records literally by the inverse chart.
            // The minimizing chart is needed only for ordering tied rows.
            let mut minimum = [W::MAX; 6];
            let mut first = 0;
            candidates.clear();
            for inv in 0..96 {
                let target = transform(o, goal, inv);
                if target < minimum {
                    minimum = target;
                    first = inv;
                }
                let Some(matching) = self.by_record.get(&target) else {
                    continue;
                };
                let g = self.maps.inverse[inv];
                for &j in matching {
                    if (i, g) <= (j as usize, inv) {
                        candidates.push((j, g));
                    }
                }
            }
            // The stored order is the remote slot followed by the map
            // sending its literal record to the common least record.
            candidates.sort_unstable_by_key(|&(j, g)| (j, self.maps.product[first][g]));
            for &(j, g) in &candidates {
                let j = j as usize;
                let high = usize::from(j >= LOW);
                summary.raw[high] += 1;
                let Some(values) = amount(o, self.q, local, &self.slots[j], g) else {
                    continue;
                };
                assert!(at < records.end, "missing incidence {i} {j} {g}");
                let mut row = [0; 40];
                file.read_exact(&mut row).unwrap();
                let fixed = i == j && g < 48 && self.maps.inverse[g] == g;
                let flags = 8 * g + marks + 4 * usize::from(fixed);
                let observed: [usize; 3] = arr(|a| u32at(&row, a) as usize);
                assert_eq!(observed, [i, j, flags], "key mismatch at record {at}");
                let k = u64::from(u32at(&row, 3));
                if high == 1 {
                    assert_eq!(k, 0);
                } else {
                    // The first retained LL fixes an offset for this
                    // block, checked against the raw prefix count below.
                    let offset = k.checked_sub(summary.raw[0]).unwrap();
                    assert_eq!(*summary.ll_start.get_or_insert(offset), offset);
                }
                let stored = arr(|a| i64at(&row, a));
                assert_eq!(
                    values, stored,
                    "monetary mismatch at {at} low {i} remote {j} chart {g}"
                );
                if fixed {
                    assert_eq!(values[0], values[1]);
                }
                summary.cases[high][4 * (g / 48) + marks] += 1;
                summary.grants[high] += u64::from(values[2] != 0);
                for a in 0..3 {
                    summary.totals[high][a] += i128::from(values[a]);
                }
                at += 1;
            }
        }
        assert_eq!(at, records.end, "extra incidence at {at}");
        summary
    }
}
fn compare(o: &Geo, q: &Tables, slots: &[Slot], path: &Path, workers: usize) {
    let cuts = boundaries(path);
    let mut by_record = Map::new();
    for (j, s) in slots.iter().enumerate() {
        by_record
            .entry(s.end[0])
            .or_insert_with(Vec::new)
            .push(j as u32);
    }
    let scan = &Scan {
        o,
        q,
        slots,
        maps: Charts::new(o),
        by_record,
    };
    let cuts = &cuts;
    let mut blocks = std::thread::scope(|scope| {
        let handles = (0..workers)
            .map(|worker| {
                scope.spawn(move || {
                    let mut f = BufReader::with_capacity(1 << 21, File::open(path).unwrap());
                    (worker..cuts.len() - 1)
                        .step_by(workers)
                        .map(|n| {
                            let rows = n * BLOCK..((n + 1) * BLOCK).min(LOW);
                            let records = cuts[n]..cuts[n + 1];
                            (n, scan.block(&mut f, rows, records))
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect::<Vec<_>>();
        handles
            .into_iter()
            .flat_map(|h| h.join().unwrap())
            .collect::<Vec<_>>()
    });
    blocks.sort_unstable_by_key(|e| e.0);
    assert_eq!(blocks.len() + 1, cuts.len());
    let mut total = Summary::default();
    for (i, (n, b)) in blocks.into_iter().enumerate() {
        assert_eq!(i, n);
        if let Some(offset) = b.ll_start {
            assert_eq!(offset, total.raw[0]);
        }
        for t in 0..2 {
            total.raw[t] += b.raw[t];
            total.grants[t] += b.grants[t];
            for h in 0..8 {
                total.cases[t][h] += b.cases[t][h];
            }
            for h in 0..3 {
                total.totals[t][h] += b.totals[t][h];
            }
        }
    }
    let count = total.cases.map(|a| a.iter().sum::<u64>());
    assert_eq!(total.raw, [28_997_078, 201_925_326]);
    assert_eq!(count, [19_354_374, 135_987_212]);
    assert_eq!(count.iter().sum::<u64>(), *cuts.last().unwrap());
    for (t, name) in ["LL", "LH"].into_iter().enumerate() {
        println!(
            "{name} raw {} retained {} nonzero grants {}",
            total.raw[t], count[t], total.grants[t]
        );
        println!(
            "{name} direct then reflected, marks 0..3 {:?}",
            total.cases[t]
        );
        println!("{name} sums after, before, grant {:?}", total.totals[t]);
    }
    println!("Compared {} bytes", RECORD_BYTES * cuts.last().unwrap());
}
