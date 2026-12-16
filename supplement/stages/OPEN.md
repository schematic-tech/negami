# Prices at low runs and on long walks

The driver runs `open.sh` after the donor, radial and exterior tests.
`ledger-duty.sh` checks the boundary payments at triangles. The
[three-low test](three-low.sh) constructs both lists of directed arms
at each marked middle turn and checks the allowances of Appendix E.
The files in `three-low/` record the 13,811,017 arms, both fourth-corner
calculations and a separate scan of the high cases.

## Opening costs

[check.rs](../checks/openings/check.rs) attaches the two wing accounts.
[fees.rs](../lib/openings/fees.rs) reads `angle.fees`. An entry is
`i b j p q z` in the notation of Appendix G. The side is 0 before the
low slot and 1 after. Use the name `0 0 0` for a default. Use `0 p 0`
for a triangle with two lows and `j p q` for a quadrangle with three.
At a named exposure a zero entry overrides the default. A missing
default contributes zero. Work in units of 1/179,625,600,000 parts
per billion and double the costs for the opening comparisons.

[mixed.rs](../lib/openings/mixed.rs) compares the singleton, pair,
selected three-low and long cases. On a three-low run the exterior
fee is evaluated at each end using the actual directed arm codes,
including on the complementary products in
[WPrices.rs](../lib/openings/WPrices.rs). The signs are native at
each low slot. The [gain check](../cross/all-gains/README.md)
independently evaluates every product using the same input fees.

## Results

`open/check.log` gives the counts, minima and attaining cases. The
opening audits separately check wing compatibility, singletons,
pairs and three-low runs. The [summation](../cross/final-sum/README.md)
independently recomputes the 36 classes and the six totals of §10.
