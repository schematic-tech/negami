//! Reuse the map, initial charges and catalogues.
fn main() {
    let root = std::path::Path::new("supplement").canonicalize().unwrap();
    let prefix = format!("#[path = \"{}/", root.display());
    let ledger = include_str!("../../lib/ledger/ledger.rs");
    let kernel = ledger.split_once("const PL:").unwrap().0;
    println!(
        "{}",
        kernel
            .replace("pub(super) mod four", "mod four")
            .replace("#[path = \"../../", &prefix)
    );
    println!(
        "#[path = \"{}/lib/prices/schedule.rs\"] mod sch;",
        root.display()
    );
    let previous = include_str!("../../lib/mixed/mixed.inc");
    println!("{}", previous.split_once("fn one_high(").unwrap().0);
    println!("{}", include_str!("mixed.inc"));
    println!("{}", include_str!("angles.inc"));
}
