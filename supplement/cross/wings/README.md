# Independent wing and transfer checks

Run from `$work/source` after the opening tests.

```sh
bash supplement/cross/wings/replay.sh "$work"
```

The first executable reads the declarations, contact list, physical
word tables and W, Z, X and Y prices. It checks the native side
conventions, classifies all eligible pairs of wings, and bounds the
cost of each centre by the contributions from the two sides. The
geometry test accounts for 28,997,078 raw contacts and their
19,354,374 eligible entries.

The second executable evaluates the opening functions twice at
identical arguments, once with the wing and exterior fees and once
with these terms zeroed. [dispatch.rs](dispatch.rs) reconstructs their
contribution directly from the prices and checks each difference,
including zero overrides and both physical ends of a contact.
It covers 98,143,458 evaluations. The totals by sign are in
`dispatch.txt`. The exterior budget for these costs is tested
separately in [potentials.rs](../../checks/exterior/potentials.rs).
