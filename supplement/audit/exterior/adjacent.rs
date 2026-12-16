// Reconstruct the low end masks by placing each low record in the high frame.
#[allow(dead_code)]
mod audit {
    include!("check.rs");
    pub fn verify(d: &str) {
        let maps = Group::new();
        let mut q = Vec::new();
        for (id, v) in lines(&format!("{d}/high.txt")).enumerate() {
            let k = match id {
                84037 | 84717 => 4,
                302464 | 217109 => 3,
                _ => continue,
            };
            let row = maps.f.ring(&owner(&v).1);
            let n = row.len();
            assert_eq!(row[k][2], BL);
            assert_eq!(row[k][0] == BL, id == 217109);
            q.push((row[(k + n - 1) % n], true));
            q.push((row[(k + 1) % n], false));
        }
        assert_eq!(q.len(), 8);
        let mut n = 0;
        for v in lines(&format!("{d}/low.txt")) {
            for e in maps.f.ring(&owner(&v).1) {
                let mut mask = 0u8;
                for g in 0..96u8 {
                    let k = x(maps.app(e, g));
                    for &(target, after) in &q {
                        if target != k {
                            continue;
                        }
                        let low_after = after == (g >= 48);
                        let turn_marked = e[if low_after { 2 } else { 0 }] == BL;
                        assert_eq!(turn_marked, k[if after { 2 } else { 0 }] == BL);
                        mask |= 1 << (2 * usize::from(turn_marked) + usize::from(low_after));
                    }
                }
                if mask != 0 {
                    println!("{n} {mask}");
                }
                n += 1;
            }
        }
        assert_eq!(n, 654907);
    }
}
fn main() {
    audit::verify(&std::env::args().nth(1).unwrap());
}
