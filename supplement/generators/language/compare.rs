// Compare the independent generator's four outputs to the deployed tables.
#[allow(dead_code)]
#[path = "../../lib/quads/pricer.rs"]
mod four;
#[allow(dead_code)]
#[path = "../../lib/triples/pricer.rs"]
mod three;
use std::{env, fmt::Write, fs::read, path::PathBuf};

fn tabulate<const N: usize>(keys: &[[u16; N]]) -> String {
    let mut sorted = keys.to_vec();
    sorted.sort_unstable();
    assert!(sorted.windows(2).all(|p| p[0] != p[1]));
    let mut text = String::new();
    for row in sorted {
        for (i, x) in row.into_iter().enumerate() {
            if i > 0 {
                text.push(' ')
            }
            write!(text, "{x}").unwrap();
        }
        text.push('\n')
    }
    text
}
fn main() {
    let path = PathBuf::from(env::args().nth(1).expect("generator output directory"));
    for (name, data) in [
        (
            "dictionary.tsv",
            include_bytes!("../../generated/dictionary.tsv")
                .as_slice(),
        ),
        (
            "arc-orbits.tsv",
            include_bytes!("../../generated/arc-orbits.tsv")
                .as_slice(),
        ),
    ] {
        assert_eq!(read(path.join(name)).unwrap(), data, "{name}")
    }
    for (name, data) in [
        ("fit3.tsv", tabulate(three::prepare().terms())),
        ("fit4.tsv", tabulate(four::prepare().terms())),
    ] {
        assert_eq!(read(path.join(name)).unwrap(), data.as_bytes(), "{name}")
    }
    println!("all four tables agree byte for byte")
}
