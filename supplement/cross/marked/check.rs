//! Independent check of the marked-walk part of the integer certificate.
//! The input directory is read-only. All numerical output goes to stdout.
include!("common.rs");
include!("windows.rs");
include!("walks.rs");
include!("high.rs");
include!("long.rs");
fn main() {
    std::env::set_current_dir(std::env::args_os().nth(1).expect("input directory")).unwrap();
    let d = Globe::new();
    {
        let f = Fit::new(&d);
        let mut m = Bounds::read(&d, &f);
        m.arcs();
        m.test_old(&d, &f);
        m.test_d4(&f);
        m.test_high(&d, &f);
    }
    check_long(&d);
    println!("Independent marked walks, high corner and long inequalities PASS");
}
