fn main() {
    let z = Setup::new();
    let out = std::env::args().nth(2).unwrap();
    let a = Net::prepare(&z, &out);
    if std::env::args().nth(3).as_deref() == Some("profiles") {
        return;
    }
    let edges = Edges::read();
    let mut pw = Tape::new(&format!("{out}.pwb"));
    a.w(&z, &mut pw);
    a.p3(&z, &edges, &mut pw);
    pw.finish();
    let mut iq = Tape::new(&format!("{out}.iq"));
    a.nonpair(&z, &mut iq);
    a.q2(&z, &edges, &mut iq);
    iq.finish();
    drop(edges);
    let mut tape = Tape::new(&format!("{out}.hh"));
    costs::compute(&z, &a, &mut tape);
    tape.finish();
}
