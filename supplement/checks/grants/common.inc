use std::io::Write;

fn common_active(d: &str) {
    let source = BufReader::new(File::open(format!("{d}/active")).unwrap());
    let mut all = source
        .lines()
        .map(|line| {
            line.unwrap()
                .split_ascii_whitespace()
                .map(|p| p.parse::<i64>().unwrap())
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    assert_eq!(all.len(), 176942);
    for l in sch::input(d, "low").chain(sch::input(d, "high")) {
        let (r, ty) = sch::record(&l);
        if r[1] < 0 {
            continue;
        }
        let z = &mut all[r[2] as usize];
        assert_eq!(z[0], r[1]);
        assert_eq!(z[1], r[4]);
        assert!(z[2..].iter().copied().eq(ty.iter().map(|&q| q as i64)));
        z.clear();
    }
    let mut w = std::io::BufWriter::new(File::create(format!("{d}/outside-active.txt")).unwrap());
    let mut n = 0;
    for (id, z) in all.iter().enumerate() {
        if z.is_empty() {
            continue;
        }
        write!(w, "0 {} {} 0 {}", z[0], id, z[1]).unwrap();
        for t in &z[2..] {
            write!(w, " {t}").unwrap();
        }
        writeln!(w).unwrap();
        n += 1;
    }
    w.flush().unwrap();
    println!("uncovered active {n}");
    assert_eq!(n, 231);
}
fn decode<const N: usize, const K: usize, T: Copy>(
    path: &str,
    from: fn([u8; K]) -> T,
) -> Vec<[T; N]> {
    let s = std::fs::read(path).unwrap();
    assert_eq!(s.len() % (N * K), 0);
    s.chunks_exact(N * K)
        .map(|r| std::array::from_fn(|j| from(r[j * K..(j + 1) * K].try_into().unwrap())))
        .collect()
}
fn edges(path: &str) -> Vec<[u32; 3]> {
    let e = decode(&format!("{path}/wide.edges"), u32::from_le_bytes);
    assert_eq!(e[0], [104290, 654907, 28997079]);
    assert_eq!(e[1], [0; 3]);
    assert_eq!(e.len(), 28997080);
    e
}
fn emit<const N: usize, const K: usize, T: Copy>(out: &[[T; N]], path: &str, to: fn(T) -> [u8; K]) {
    let mut v = std::io::BufWriter::with_capacity(1 << 20, File::create(path).unwrap());
    for row in out {
        for &t in row {
            v.write_all(&to(t)).unwrap();
        }
    }
    v.flush().unwrap()
}
fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    assert_eq!(args.len(), 3, "input directory, stage");
    let dir = &args[1];
    let file = format!("{dir}/{}.bin", args[2]);
    match args[2].as_str() {
        "active" => common_active(dir),
        "e3ghost" => e3ghost(dir, &file),
        "e3exact" => e3exact(dir, &file),
        "ei3" => ei3(dir, &file),
        "ei3exact" => ei3exact(dir, &file),
        "e4exact" => e4exact(dir, &file),
        "minhighfull" => minhighfull(dir, &file),
        _ => panic!("unknown table"),
    }
}
