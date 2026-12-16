// Concluding arithmetic of the manuscript. No stored walk counts or LP output.
type Z = i128;

fn exact(a: Z, b: Z) -> Z {
    assert!(b > 0);
    assert_eq!(a % b, 0);
    a / b
}

fn main() {
    let d0: Z = 199_584_000_000_000;
    let unit = exact(12 * d0, 1_000_000_000);
    let lambda: Z = 179_625_600_000;
    let scale = exact(lambda, unit);
    let d1: Z = 28_800_000;
    assert_eq!(unit, 2_395_008);
    assert_eq!(scale, 75_000);
    assert_eq!(exact(lambda, d1), 6_237);
    let q: Z = 87_041_200_000;
    let c0 = 1_000_000_000 - 209_000;
    let t = exact(38 * d0, 1_000);
    let b = exact(85 * d0, 1_000);
    let initial_allowance = exact(12 * (t + b), unit);
    assert_eq!(initial_allowance, 123_000_000);

    // No division of the rational coefficients W_k until after scaling.
    let w = |k: Z| -> Z {
        assert!(k >= 5);
        let c = match k {
            5 => 389_897_680_506_708,
            _ => exact(9 * d0 * k, 16),
        };
        3 * c0 * lambda * (k - 4) - 12 * c * scale
            - k * (initial_allowance * lambda - 3 * q * scale)
    };

    let x = 7_499_259 + 11_558_373;
    let a = x + 67_000_000;
    let sphere = 24 * c0 * lambda;
    let increment = 3 * c0 * lambda - 12 * exact(9 * d0, 16) * scale
        - (initial_allowance * lambda - 3 * q * scale);
    assert_eq!(increment, w(7) - w(6));
    assert!(sphere > 0);
    assert_eq!(x, 19_057_632);
    assert_eq!(a, 86_057_632);
    println!("U {unit} lambda {lambda} D1 {d1} c0 {c0}");
    println!("X {x} A {a} sphere*lambda {sphere}");
    for (name, full, positions) in [("5", w(5), 5), ("6", w(6), 6), ("step", increment, 1)] {
        let remaining = full - positions * a * lambda;
        assert!(full > positions * 86_273_270 * lambda);
        assert!(remaining > 0);
        println!("{name} W*lambda {full} residual {remaining}");
    }
    println!("Strict contradiction coefficients PASS");
}
