//! Independent check of the all-low proposition from the release inputs.
//! Run replay.sh with the absolute path of a completed release work directory.
mod model;
mod sides;
mod walks;

fn main() {
    let inputs = std::env::args_os().nth(1).expect("release data directory");
    std::env::set_current_dir(inputs).unwrap();
    let book = model::Book::read();
    let register = model::Register::read();
    book.check_contacts(&register);
    sides::verify(&book, &register);
    walks::verify(&book, register);
    println!("PASS");
}
