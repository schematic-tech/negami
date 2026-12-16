//! Assemble the exterior three-low comparison using the common price functions.
fn main() {
    println!("#![allow(dead_code)]");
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
    println!(
        "{}",
        include_str!("../../lib/prices/mixed.inc")
            .split_once("fn one_high(")
            .unwrap()
            .0
    );

    let c = include_str!("../../checks/grants/common.inc");
    let start = c.split_once("fn decode").unwrap().1;
    println!("fn decode{}", start.split_once("fn emit").unwrap().0);
    println!(
        "#[path = \"{}/lib/openings/WPrices.rs\"] mod wprice;",
        root.display()
    );
    println!("{}", include_str!("exterior.inc"));
}
