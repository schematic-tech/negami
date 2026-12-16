// Run from the workspace root. Everything up to base_step is taken
// verbatim apart from module paths and documentation comments.
fn main() {
    let src = include_str!("../../lib/ledger/ledger.rs");
    let root = std::fs::canonicalize("supplement").unwrap();
    let prefix = src.split_once("const PL: i64").unwrap().0;
    println!("#[allow(dead_code)] mod inspection {{");
    for l in prefix.lines() {
        if !l.starts_with("//!") {
            println!("{}", l.replace("\"../../", &format!("\"{}/", root.display())));
        }
    }
    println!("{}", include_str!("compare.rs"));
    println!("}}");
}
