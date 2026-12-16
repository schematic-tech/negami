// S,S,S quadrangles only. Generate the two independent lists at each middle
// turn directly from the normalized low contact list, including fixed reversals.
// All W involving O are treated by the separate all-gains checker.
use super::*;

impl Charts {
    pub fn window<const N: usize>(&self, t: [u16; N]) -> [u16; N] {
        let mut least = t;
        for g in 0..96 {
            let mut x = t.map(|w| self.action[g][w as usize]);
            if g >= 48 {
                x.reverse();
            }
            least = least.min(x);
        }
        least
    }
    fn windows(&self, tables: &Path) -> HashSet<[u16; 4]> {
        let mut windows = HashSet::new();
        for line in fs::read_to_string(tables.join("fit4.tsv")).unwrap().lines() {
            let [a, b, c, d] = ints::<4>(line).map(|x| u16::try_from(x).unwrap());
            for left in [a, BLANK] {
                for right in [d, BLANK] {
                    windows.insert(self.window([left, b, c, right]));
                }
            }
        }
        assert_eq!(windows.len(), 262761);
        windows
    }
}

struct Arm {
    code: usize,
    end: End,
    outer: Record,
    x: i128,
    z: i128,
}
fn arm(d: &Data, slot: usize, code: usize, after: bool) -> Arm {
    let k = code / 2;
    let [a, b, g] = d.edges[k].key();
    let (u, v, h) = if code % 2 == 0 { (a, b, g) } else { (b, a, d.charts.inverse[g]) };
    assert_eq!(u, slot);
    let end = exposed(&d.low, v, after ^ (h < 48));
    let t = &d.low[end.turn(&d.low)];
    assert!(t.selected && t.marked());
    let sign = if after ^ (code % 2 == 1 && g < 48) { 1 } else { -1 };
    Arm {
        code,
        end,
        outer: d.charts.chart(h, d.low[end.slot].record),
        x: (t.x + sign * d.edges[k].old as i128) * PPB,
        z: t.y + sign * d.p[k],
    }
}
fn observations() -> Vec<Triple> {
    let obs = binary("obs.bin");
    assert_eq!(obs.len() % 28, 0);
    let mut names: Vec<_> = obs
        .chunks_exact(28)
        .filter(|b| word(b, 0) == W && word(b, 4) == 1)
        .map(|b| [word(b, 1), word(b, 2), word(b, 3)])
        .collect();
    names.sort_unstable();
    assert_eq!(names.len(), 3_800_280);
    names
}

pub fn selected(d: &Data, pw: &mut Radial, r: &mut Report, tables: &Path) {
    let mut arms = vec![Vec::new(); N];
    for (k, &e) in d.edges.iter().enumerate().skip(1) {
        let [u, v, _] = e.key();
        if e.eligible && d.low[u].selected && d.low[v].selected {
            arms[u].push(2 * k);
            if !e.fixed {
                arms[v].push(2 * k + 1);
            }
        }
    }
    let windows = d.charts.windows(tables);
    let obs = observations();
    let mut obs = obs.into_iter().peekable();
    let mut high_rules = HashMap::new();
    for line in text("wall.rules").lines() {
        let [i, p, q, h] = ints::<4>(line);
        assert!(h >= -1);
        assert_eq!(high_rules.insert([i as usize, p as usize, q as usize], h), None);
    }
    let raw = binary("e4exact.bin");
    assert_eq!(raw.len() % 16, 0);
    let mut grants = raw.chunks_exact(16);
    let mut high = Stats::default();
    let mut exterior = Stats::default();
    let mut c = [0usize; 6];
    for (i, l) in d.low.iter().enumerate() {
        if !l.selected || !l.marked() {
            continue;
        }
        let left = arms[i].iter().map(|&p| arm(d, i, p, true));
        let right = arms[l.next].iter().map(|&q| arm(d, l.next, q, false)).collect::<Vec<_>>();
        for a in left {
            for b in &right {
                let name = [i, a.code, b.code];
                let ends = [a.end, b.end];
                let x = l.x * PPB + a.x + b.x;
                let z = l.y + a.z + b.z;
                let radial = pw.pop([W, i, a.code, b.code]);
                let rule = high_rules.remove(&name).unwrap_or(-1);
                assert_eq!(radial == VOID, rule < 0);
                c[0] += 1;
                if radial != VOID {
                    let increase = if let Some(&(saving, duty)) = d.book.wspec.get(&name) {
                        c[1] += 1;
                        c[2] += usize::from(duty < 0);
                        saving + duty
                    } else {
                        rule * PPB
                    };
                    let mut bill = d.openings(ends, 0, name);
                    bill.low = x + z;
                    bill.radial = radial;
                    d.check_radial(ends, 0, radial, false);
                    bill.allow = x + K + Q + increase;
                    high.test([W, i, a.code, b.code, 0], bill);
                }
                let row = grants.next().unwrap();
                assert_eq!(name, [word(row, 0), word(row, 1), word(row, 2)]);
                let omega = word(row, 3);
                assert!(omega <= i32::MAX as usize);
                // The fourth turn reads Xb followed by a. Either outer word
                // of its four-word interval may be erased at an adjacent mark.
                let aa = exchange(a.outer);
                let bb = b.outer;
                let allowed = windows.contains(&d.charts.window([bb[3], bb[4], aa[1], aa[2]]));
                assert_eq!(allowed, obs.peek() == Some(&name));
                if !allowed {
                    continue;
                }
                c[3] += 1;
                let key = [W, i, a.code, b.code, 1];
                let mut bill = d.openings(ends, 3, name);
                bill.low = x + z;
                bill.radial = d.signed_e(a.end) + d.signed_e(b.end);
                bill.wing = -d.book.credit(key, true);
                c[4] += usize::from(bill.wing < 0);
                c[5] += usize::from(bill.angle != 0);
                bill.allow = K + E + EACH + PPB * omega as i128;
                while obs.peek() == Some(&name) {
                    obs.next();
                    exterior.test(key, bill);
                }
            }
        }
    }
    assert!(high_rules.is_empty() && obs.next().is_none() && grants.next().is_none());
    assert!(!pw.at(&[W]));
    println!("SSS W all, specified finite H, negative duties, distinct E, wing credits, net angles {c:?}");
    r.insert("W-H".into(), high);
    r.insert("W-E".into(), exterior);
}
