//! Instantiate the two initial ledgers with conditional high-to-high tests.
fn main() {
    let root = std::path::Path::new("supplement").canonicalize().unwrap();
    let prefix = format!("#[path = \"{}/", root.display());
    let token = std::env::args().nth(1).unwrap();
    let common = include_str!("read.inc");
    match token.as_str() {
        "T" => {
            let head = include_str!("../../checks/angular/correction.rs")
                .split_once("fn triangles(")
                .unwrap()
                .0;
            let t = include_str!("../../lib/mixed/mixed.inc")
                .split_once("fn two_high(")
                .unwrap()
                .0;
            let t=t.replace("for line in sch::input(dir, name) {",r#"for line in std::io::BufReader::new(std::fs::File::open(format!("{dir}/{name}")).unwrap()).lines().map(Result::unwrap) {"#);
            assert!(t.contains("{dir}/{name}"));
            println!(
                "#![allow(dead_code)]\n{}",
                head.replace("#[path = \"../../", &prefix)
            );
            println!(
                "#[path = \"{}/lib/mixed/schedule.rs\"] mod sch;",
                root.display()
            );
            println!("{t}\n{common}\n{}", include_str!("witness.inc"));
        }
        "Q" => {
            let head = include_str!("../../lib/triangles/check.rs")
                .split_once("fn parse<const K:")
                .unwrap()
                .0;
            let ledger = include_str!("../../lib/ledger/ledger.rs");
            let t = include_str!("../../checks/marked-bounds/marked.inc")
                .split_once("pub fn exec(")
                .unwrap()
                .0;
            let body = head.replace(
                "#[path = \"../../lib/ledger/ledger.rs\"]\nmod ledger;",
                &format!(
                    "mod ledger {{\n{ledger}\n{t}\n{common}\n{}\n}}",
                    include_str!("marked.inc")
                ),
            );
            println!(
                "#![allow(dead_code)]\n{}",
                body.replace("#[path = \"../../", &prefix)
            );
            println!("fn main(){{ledger::compute();}}");
        }
        _ => panic!("choose T or Q"),
    }
}
