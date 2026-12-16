//! Strengthen the dynamic mixed verifier to test both unilateral
//! half charges. Read its generated source on standard input.
use std::io::{self, Read};
fn main() {
    let mut src = String::new();
    io::stdin().read_to_string(&mut src).unwrap();
    let old = "low.amount[x.id] - high.amount[y.id] - high.amount[z.id]";
    assert_eq!(src.matches(old).count(), 1);
    print!(
        "{}",
        src.replace(
            old,
            "low.amount[x.id] - 2 * high.amount[y.id].min(high.amount[z.id])"
        )
    );
}
