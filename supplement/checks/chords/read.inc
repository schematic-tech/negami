fn levels(dir: &str) -> HashMap<usize, (usize, bool, Key)> {
    let mut parts = HashMap::new();
    for line in BufReader::new(File::open(format!("{dir}/parts.txt")).unwrap())
        .lines()
        .map(Result::unwrap)
    {
        let l = line.replace(['[', ']', ','], " ");
        let mut words = l.split_ascii_whitespace();
        let id = words.next().unwrap().parse::<usize>().unwrap();
        let site = words.next().unwrap().parse::<usize>().unwrap();
        let s = words.next().unwrap().parse::<i32>().unwrap();
        let turn = std::array::from_fn(|_| words.next().unwrap().parse::<u16>().unwrap());
        assert!(words.next().is_none() && s.abs() == 1);
        assert!(parts.insert(id, (site, s > 0, turn)).is_none());
    }
    parts
}
fn visit(dir: &str, mut emit: impl FnMut(usize, [i32; 7])) {
    use std::io::Read;
    let p = File::open(format!("{dir}/obs.bin")).unwrap();
    assert_eq!(p.metadata().unwrap().len(), 5_552_512 * 28);
    let mut file = BufReader::with_capacity(1 << 20, p);
    let mut raw = [0u8; 28];
    for i in 0..5_552_512 {
        file.read_exact(&mut raw).unwrap();
        let t =
            std::array::from_fn(|j| i32::from_le_bytes(raw[4 * j..4 * j + 4].try_into().unwrap()));
        emit(i, t);
    }
}
