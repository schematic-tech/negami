//! Rebuild the ID28 ledger and append the explicit marked-turn tests.
fn main() {
    let path = std::path::Path::new("supplement").canonicalize().unwrap();
    let prefix = format!("#[path = \"{}/", path.display());
    let head = include_str!("../../lib/triangles/check.rs")
        .split_once("fn parse<const K:")
        .unwrap()
        .0;
    let ledger = include_str!("../../lib/ledger/ledger.rs");
    let caps = include_str!("marked.inc");
    let body = head.replace(
        "#[path = \"../../lib/ledger/ledger.rs\"]\nmod ledger;",
        &format!("mod ledger {{\n{ledger}\n{caps}\n}}"),
    );
    println!(
        "#![allow(dead_code)]\n{}",
        body.replace("#[path = \"../../", &prefix)
    );
    println!(
        "{}",
        r#"
fn main(){
 let dir=std::env::args().nth(1).unwrap();
 let a=Atlas::new(&dir);let edges=a.edges();assert_eq!(edges.len(),28997079);
 let side=ledger::evaluate(&dir,&a.rows,&edges,4);
 assert_eq!(side.iter().skip(1).filter(|z|z[0]!=i64::MAX).count(),19354374);
 ledger::exec(&dir,&edges,&side);
 println!("PASS");
}
"#
    );
}
