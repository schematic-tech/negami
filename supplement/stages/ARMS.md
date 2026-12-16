# Radial prices, donor budgets and exterior records

Run `bash supplement/stages/arms.sh "$work"` from
`$work/source` after `base.sh`. Use the same absolute
work directory. This stage needs the completed register in
`one/register` and the low, high and exterior lists in `d/`.
The script `open.sh` consumes the resulting files.

The driver checks local price bounds on all 104290 low declarations.
The 14004-row selection only determines where finer observations are
used. Each step uses the same deployed integer prices.

## Order of the checks

1. Check the three copies of the low register, the selection,
   the 877-row set and the observation lists. Decode
   the additional label lists, current values, donor requests
   and exterior prices. Recheck the chart matches for the
   signed triangular transfers in `active.trade` and verify
   both turn coordinates for the 1285490 requests for a
   quadrangle with two adjacent lows and two highs.
2. Compute the levels on both sides of every low to high contact.
   The `profiles` pass needs the prices and conditional request
   names. It reads neither of the marked payment tables that the
   donor verifier will compute. It emits the exact list of 2662
   positive charges needed on contacts with two marked sides.
3. Pass this list to the donor verifier. Enumerate the 8,051 distinct
   ordered transitions in `active.arms` from `active.links`, the high
   readings and the raw contacts. Check uniqueness of the duty key
   for each transition, determine the exterior spending
   exceptions, and check the cyclic expense maxima for all 542030
   high declarations. This step also checks the signed exterior
   prices and generates the high arm allowances for quadrangles.
4. Compute the marked increments using those allowances, pooling
   the two high allowances by their minimum when the two exposed
   radial side indices coincide. Compute the
   refined conditional costs on the 3587 prescribed crossings.
   Run the radial verifier in full. Its charge list and individual
   upper bounds must match the preliminary results byte for byte.
   The complete run also maximizes the applicable signed prices
   over aligned high readings on triangles and quadrangles.
5. [The exterior verifier](../checks/exterior/potentials.rs) reads
   `certificate/exterior/fees.txt` through its copy `d/angle.fees`.
   It reconstructs the low slots of the named triangles and quadrangles.
   Each registered exterior declaration receives one set of corrections
   for all its turns, including reflected matches. The resource is the
   ordinary remainder of the face, using the actual flanks and tag.
   Omitted declarations share one system. A turn incident with a
   distinguished slot can draw another 17,000,000 once. There are 22 such named turns. The weighted
   register guarantees 34,000,000 per such slot for an omitted owner.
   The verifier checks every resulting inequality in doubled integer
   units. See `arms/potentials.log` for the placement counts.

## Audits and scheduling

The exterior test can overlap the radial and high-owner computations.
`NEGAMI_SERIAL=1` serializes them. `arms-audit.sh` checks reflected
pairs, reconstructs the high bills from incidences, recomputes the
radial bounds and verifies the exterior side amounts and cancellation
masks. The audit outputs are in `arms/audit/`. The driver compares
the exact numerical transcripts with their reference files.
