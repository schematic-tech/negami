// Include the released opening functions unchanged, except for resolving
// paths to their sources here. The Rust module gets a test interface so
// its private fields can be held fixed while varying the two transfers.
fn main() {
    let root = std::path::Path::new("supplement").canonicalize().unwrap();
    let target = root.join("checks/openings");
    let local = root.join("cross/wings");
    let primary = include_str!("../../checks/openings/check.rs");
    let mut paths = 0;
    println!("#![allow(dead_code)]\nmod literal {{");
    for line in primary.lines() {
        if let Some(name) = line
            .strip_prefix("#[path = \"")
            .and_then(|s| s.strip_suffix("\"]"))
        {
            println!("#[path = {:?}]", target.join(name).canonicalize().unwrap());
            paths += 1;
        } else if let Some(name) = line
            .strip_prefix("include!(\"")
            .and_then(|s| s.strip_suffix("\");"))
        {
            println!("include!({:?});", target.join(name));
            paths += 1;
        } else {
            println!("{line}");
        }
    }
    assert_eq!(paths, 4);
    println!("include!({:?});\n}}", local.join("trial.rs"));
    println!("mod comparison {{\nuse super::literal;");
    println!(
        "include!({:?});",
        root.join("cross/wings/basis.rs")
    );
    println!("include!({:?});", local.join("dispatch.rs"));
    println!("}}\nfn main() {{comparison::run()}}");
}
