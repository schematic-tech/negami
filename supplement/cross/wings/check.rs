// Verify the triangle and quadrangle wing transfers independently.
mod transfer {
    include!("basis.rs");

    pub fn run(work: &std::path::Path) {
        std::env::set_current_dir(work.join("d")).unwrap();
        let a = Model::new();
        let data = Data::read(&a);
        let sides = read("wide.sides").unwrap();
        assert_eq!(sides.len(), 16 * 28_997_079);
        let live = sides
            .chunks_exact(16)
            .map(|r| i64::from_le_bytes(r[..8].try_into().unwrap()) != i64::MAX)
            .collect::<Vec<_>>();
        drop(sides);
        audit_contacts(&a, &data, &live);
        let prices = Costs::read();
        let high = high_options(&a, &data, &prices);
        wings(&a, &data, &prices, &live, high);
        println!("PASS");
    }
}
fn main() {
    let mut args = std::env::args_os().skip(1);
    let work = std::path::PathBuf::from(args.next().expect("supply the work directory"))
        .canonicalize()
        .unwrap();
    assert!(args.next().is_none());
    transfer::run(&work);
}
