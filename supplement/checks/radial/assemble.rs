//! Build either the radial checker, the marked increment checker, or the crossing checker.
fn main() {
    let root = std::path::Path::new("supplement").canonicalize().unwrap();
    let prefix = format!("#[path = \"{}/", root.display());
    let lift = |v: &str| v.replace("#[path = \"../../", &prefix);
    let base = include_str!("../../lib/radial/common.inc");
    match std::env::args().nth(1).unwrap().as_str() {
        "Q" => {
            println!("{}", lift(base));
            println!("{}", include_str!("marked.inc"));
        }
        "M" => {
            let ledger = include_str!("../../lib/ledger/ledger.rs");
            let t = include_str!("../../checks/marked-bounds/marked.inc")
                .split_once("pub fn exec(")
                .unwrap()
                .0;
            let output = format!(
                "#![allow(dead_code)]\nmod ledger {{\n{ledger}\n{t}\n{}\n}}\nstruct Owner{{data:Vec<u16>,shift:i64,tag:i32}}\nfn main(){{ledger::compute();}}",
                include_str!("cross.inc")
            );
            println!("{}", lift(&output));
        }
        "R" => {
            println!("{}", lift(base));
            println!(
                "#[path = \"{}/lib/quads/pricer.rs\"] mod four;",
                root.display()
            );
            println!(
                "{}",
                include_str!("../../lib/radial/levels.inc")
            );
            println!(
                "{}",
                include_str!("../../lib/radial/prices.inc")
            );
            println!(
                "{}",
                include_str!("../../lib/radial/paired.inc")
            );
            println!("{}", include_str!("quadrangles.inc"));
            let head = include_str!("../../checks/angular/correction.rs")
                .split_once("fn triangles(")
                .unwrap()
                .0;
            let t = include_str!("../../lib/mixed/mixed.inc")
                .split_once("#[derive(Default)]\nstruct Catalog")
                .unwrap()
                .0;
            let t=t.replace("for line in sch::input(dir, name) {",r#"for line in std::io::BufReader::new(std::fs::File::open(format!("{dir}/{name}")).unwrap()).lines().map(Result::unwrap) {"#);
            assert!(t.contains("{dir}/{name}"));
            println!("mod costs{{\n{}", lift(head));
            println!(
                "#[path = \"{}/lib/mixed/schedule.rs\"] mod sch;",
                root.display()
            );
            println!(
                "{}\n{}\n}}",
                t.replace("use std::sync::atomic::{AtomicUsize, Ordering};", ""),
                include_str!("triangle.inc")
            );
            println!("{}", include_str!("main.inc"));
        }
        _ => panic!("expected R, M or Q"),
    }
}
