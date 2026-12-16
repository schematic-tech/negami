// Build the passive two-high-corner certificate against the published
// four-record ledger, as in owner-dynamic-angular and donor-bonuses.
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
    let old = include_str!("../../lib/mixed/mixed.inc");
    println!("{}", old.split_once("fn two_high(").unwrap().0);
    let mixed = include_str!("../../lib/prices/mixed.inc");
    println!("{}", mixed.split_once("fn one_high(").unwrap().0);
    println!("{}", include_str!("passive.inc"));
}
