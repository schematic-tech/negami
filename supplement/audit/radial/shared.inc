// Independent P3/W replay. Index adjacent high slots together, then
// enumerate matching two-slot angles in the frame of each requested key.
const SCALE: i128 = 359_251_200_000;
const ABSENT: i128 = -(1i128 << 120);
type Turn = [E; 2];
#[derive(Clone, Copy)]
struct Joint {
    h: u32,
    pos: [u8; 2],
    g: u8,
}
struct Common {
    r: Reading,
    p: Prices,
    fit: Radial,
    choices: HashMap<Turn, Vec<Joint>>,
    grants: HashMap<(usize, usize), i64>,
    exposed: HashSet<usize>,
    compose: [[usize; 96]; 96],
}
impl Common {
    fn new() -> Self {
        let r = Reading::new();
        let p = Prices::new(&r);
        let fit = Radial::new(&r);
        let compose = std::array::from_fn(|g| {
            std::array::from_fn(|h| {
                let k = (0..48)
                    .find(|&k| {
                        (0..B as usize)
                            .all(|u| r.image[k][u] == r.image[g % 48][r.image[h % 48][u] as usize])
                    })
                    .unwrap();
                k + 48 * ((g / 48) ^ (h / 48))
            })
        });
        let mut charges = HashMap::new();
        let mut duty = file("duty.txt");
        assert_eq!(p.unit, duty.next().unwrap().parse().unwrap());
        for x in duty.filter(|x| x.starts_with("b ")) {
            let a = numbers(&x);
            assert!(charges.insert(a[0], a[1]).is_none());
        }
        let mut grants = HashMap::new();
        let mut exposed = HashSet::new();
        for line in file("links.txt").filter(|v| v.split_ascii_whitespace().nth(1) == Some("P")) {
            let a = numbers(&line);
            let raw = a[1] as usize;
            let j = a[2] as usize;
            let c = charges[&a[0]];
            assert!(c >= 0);
            if c > 0 {
                exposed.insert(raw);
                if let Some(before) = grants.insert((raw, j), c) {
                    assert_eq!(before, c);
                }
            }
        }
        // Minimize just the middle word of the first record. Keep all images
        // realizing that minimum, including every stabilizing chart.
        let mut choices = HashMap::<Turn, Vec<Joint>>::new();
        let mut count = 0;
        for (h, row) in r.high.iter().enumerate() {
            for i in 0..row.len() {
                let j = (i + 1) % row.len();
                for (f, [s, t]) in [(0, [i, j]), (48, [j, i])] {
                    let y = r.view(f, row[s])[1] as usize;
                    for &g in &fit.begin[y] {
                        let g = g + f;
                        let turn = [s, t].map(|k| r.view(g, row[k]));
                        choices.entry(turn).or_default().push(Joint {
                            h: h as u32,
                            pos: [s as u8, t as u8],
                            g: g as u8,
                        });
                        count += 1;
                    }
                }
            }
        }
        println!(
            "Native high angles in all minimizing frames {count}, turn keys {}",
            choices.len()
        );
        Self {
            r,
            p,
            fit,
            choices,
            grants,
            exposed,
            compose,
        }
    }
    fn prepare(&self, req: &Request) -> (Turn, [usize; 2]) {
        let c = req.frames;
        let initial = self.r.view(c[0], exch(self.r.low[req.i[0]]));
        let g = self.fit.begin[initial[1] as usize][0];
        let chart = c.map(|a| self.compose[g][a]);
        let turn =
            std::array::from_fn(|side| self.r.view(chart[side], exch(self.r.low[req.i[side]])));
        (turn, chart.map(|v| self.r.inv[v]))
    }
    fn run(&self, job: &Request, tot: &mut [u64; 8]) {
        let (turn, back) = self.prepare(job);
        let joint = self.choices.get(&turn).map_or(&[][..], |a| &a[..]);
        let f = usize::from(job.raw > 0);
        tot[4 * f] += 1;
        tot[4 * f + 1] += joint.len() as u64;
        let mut best = ABSENT;
        let uses_grant = job.raw != 0 && self.exposed.contains(&job.raw);
        'candidates: for j in joint {
            let mut sum = 0i64;
            let mut rebate = 0i64;
            for t in 0..2 {
                let i = job.i[t];
                let m = self.compose[back[t]][j.g as usize];
                let h = j.h as usize;
                let k = j.pos[t] as usize;
                assert_eq!(self.r.view(m, self.r.high[h][k]), exch(self.r.low[i]));
                let obs = self.r.adjacent(h, k, m);
                if !(0..2).all(|u| self.fit.accepts(&self.r, i, u, obs[u])) {
                    continue 'candidates;
                }
                if self.p.rules[i].is_none() {
                    continue;
                }
                let p = self.p.bounds(i, (j.h, j.pos[t], m as u8), obs, &mut [0; 8]);
                // Flank 0 precedes a contact in the current high reading.
                // Reflection into its owner's chart exchanges before and after.
                let side = t ^ usize::from(job.frames[t] >= 48);
                sum += if side == 0 { -p.lower } else { p.upper };
                if uses_grant {
                    for label in p.js.into_iter().flatten() {
                        if let Some(&b) = self.grants.get(&(job.raw, label)) {
                            rebate = rebate.max(b);
                        }
                    }
                }
            }
            tot[4 * f + 2] += 1;
            best = best.max(i128::from(sum - rebate) * (SCALE / i128::from(self.p.unit)));
        }
        assert_eq!(
            best, job.value,
            "i={:?} frames={:?} raw={}",
            job.i, job.frames, job.raw
        );
        tot[4 * f + 3] += u64::from(best != ABSENT);
    }
}
struct Request {
    i: [usize; 2],
    frames: [usize; 2],
    raw: usize,
    value: i128,
}
fn main() {
    let argv = std::env::args().collect::<Vec<_>>();
    std::env::set_current_dir(&argv[1]).unwrap();
    let cpus = argv[3].parse::<usize>().unwrap();
    let a = Common::new();
    assert_eq!(SCALE % i128::from(a.p.unit), 0);
    let mut output = BufReader::new(File::open(&argv[2]).unwrap());
    let mut record = |family: u8, keys: [usize; 3]| {
        let mut row = [0u8; 32];
        std::io::Read::read_exact(&mut output, &mut row).unwrap();
        let tag: [u32; 4] =
            std::array::from_fn(|k| u32::from_le_bytes(row[4 * k..4 * k + 4].try_into().unwrap()));
        assert_eq!(tag[0], u32::from(family));
        assert_eq!(keys, std::array::from_fn(|k| tag[k + 1] as usize));
        i128::from_le_bytes(row[16..32].try_into().unwrap())
    };
    let mut reqs = Vec::new();
    for line in file("mkeys.all") {
        let v = numbers(&line);
        let [mid, m, n, l, g, r, h] = std::array::from_fn(|k| v[k] as usize);
        if [l, mid, r].into_iter().all(|i| a.p.selected[i]) {
            // In the common centre frame the high angle encounters the
            // second outer owner first.
            reqs.push(Request {
                i: [r, l],
                frames: [h, g],
                raw: 0,
                value: record(b'W', [mid, m, n]),
            });
        }
    }
    let edges = std::fs::read("wide.edges").unwrap();
    let credit = std::fs::read("wide.sides").unwrap();
    assert_eq!(edges.len() / 12, credit.len() / 16 + 1);
    for (k, x) in edges[12..].chunks_exact(12).enumerate().skip(1) {
        if i64::from_le_bytes(credit[16 * k..16 * k + 8].try_into().unwrap()) == i64::MAX {
            continue;
        }
        let [u, v, role] = std::array::from_fn(|j| {
            u32::from_le_bytes(x[4 * j..4 * j + 4].try_into().unwrap()) as usize
        });
        let g = role >> 3;
        for bit in 0..2 {
            if role & (2 >> bit) != 0 {
                continue;
            }
            let i = if bit == 0 { a.r.next[u] } else { a.r.prev[u] };
            let j = if (bit == 0) == (g < 48) {
                a.r.prev[v]
            } else {
                a.r.next[v]
            };
            if a.p.rules[i].is_none() && a.p.rules[j].is_none() {
                continue;
            }
            let first = bit * 48;
            reqs.push(Request {
                i: [i, j],
                frames: [first, a.compose[first][g]],
                raw: 2 * k + if role & 4 == 0 { bit } else { 0 },
                value: record(b'P', [k, bit, 0]),
            });
        }
    }
    assert!(output.fill_buf().unwrap().is_empty());
    drop((credit, edges));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let counts = std::thread::scope(|s| {
        let mut workers = vec![];
        for _ in 0..cpus {
            workers.push(s.spawn(|| {
                let mut tot = [0u64; 8];
                loop {
                    let start = next.fetch_add(1024, std::sync::atomic::Ordering::Relaxed);
                    if start >= reqs.len() {
                        break;
                    }
                    for j in &reqs[start..(start + 1024).min(reqs.len())] {
                        a.run(j, &mut tot);
                    }
                }
                tot
            }));
        }
        let mut count = [0u64; 8];
        for job in workers {
            for (x, y) in count.iter_mut().zip(job.join().unwrap()) {
                *x += y;
            }
        }
        count
    });
    println!("W, P requests, matched angles, admitted, finite {counts:?}");
    println!("PASS");
}
