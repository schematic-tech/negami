//! Exhaustive independent pricing of all mixed-face gains.
//! Provide the work directory of the main verification. The default
//! of twelve workers can be lowered by the replay script.
include!("core.rs");

include!("catalog.rs");
include!("tjoin.rs");
include!("pairs.rs");
include!("singletons.rs");

include!("marks.rs");
include!("marked_donors.rs");
include!("quadrangles.rs");
include!("conditional.rs");
include!("winputs.rs");
include!("warms.rs");
include!("wchecks.rs");
include!("sentinels.rs");

fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    assert_eq!(args.len(), 3, "usage: check WORK THREADS");
    let jobs = args[2].parse().unwrap();
    assert!((1..=12).contains(&jobs));
    let work = Path::new(&args[1]);
    let d = &work.join("d");
    let o = &Geo::new(&work.join("base/language-tables"));
    let low = &Low::new(d, o);
    let s = &Search { d, o, low, jobs };
    check_sentinels(s);
    let mut prices = Tables::read(o, d);
    let m = &Marks::new(s, &prices);
    prices.arms(o);
    prices.patha(o);
    prices.pathb(o);
    let q = &prices;
    check_contacts(s, q);
    {
        let index = &Catalogue::new(s, q);
        let solver = Triangle {
            d,
            o,
            low,
            q,
            index,
        };
        solver.pair_checks(jobs);
        solver.singleton_checks(jobs);
        println!("Triangle checks PASS");
    }
    let quad = &Quad { s, m, q };
    {
        let dues = &MarkedDonors::new(s, m);
        quad.one_low(dues);
        quad.two_lows(dues);
        quad.conditional(dues);
        println!("Marked singleton and pair checks PASS");
    }
    walls(quad);
    println!("All short-face gain checks PASS");
}
