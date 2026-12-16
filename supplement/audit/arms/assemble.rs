// Reuse the U480 and fourth angular price definitions. The appended
// module evaluates one complete marked quadrangle at its literal corners.
fn main() {
    let path = std::path::Path::new("supplement").canonicalize().unwrap();
    let pfile = std::path::Path::new(&std::env::args().nth(1).unwrap())
        .canonicalize()
        .unwrap();
    let mut s = include_str!("../../lib/ledger/ledger.rs").to_owned();
    let fix = format!("#[path = \"{}/", path.display());
    s = s.replace("#[path = \"../../", &fix);
    println!("mod ledger {{\n{s}\n{}\n}}", include_str!("mark.inc"));
    println!(
        "#[path=\"{}/lib/turns/support.rs\"] mod support;",
        path.display()
    );
    println!("#[path=\"{}\"] mod prices;", pfile.display());
    println!("{}", include_str!("scan.inc"));
}
