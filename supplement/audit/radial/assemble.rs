// Compose with the independent native-incidence enumeration and the initial ledger.
fn main() {
    let root = std::path::Path::new("supplement").canonicalize().unwrap();
    let source = format!(
        "{}\n{}",
        include_str!("../../audit/levels/fields.rs"),
        match std::env::args().nth(1).as_deref() {
            Some("HH") => include_str!("chord.inc"),
            Some("IQ") => include_str!("isolated.inc"),
            Some("MQ") => include_str!("mixed.inc"),
            Some("PW") => include_str!("shared.inc"),
            _ => panic!("expected HH, IQ, MQ or PW"),
        }
    );
    let mixed = format!(
        "mod ledger {{\n{}\n{}\n}}",
        include_str!("../../lib/ledger/ledger.rs"),
        include_str!("../../audit/chords/squares.inc")
    );
    let source = source
        .replace("/* LEDGER */", &mixed)
        .replace("/* ADJUST */", include_str!("adjust.inc"));
    print!(
        "{}",
        source.replace("#[path = \"../../", &format!("#[path = \"{}/", root.display()))
    );
}
