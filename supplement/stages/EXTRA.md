# Interface checks

The driver runs [extra.sh](extra.sh) after the opening calculations.
All four programs use exact integers and compare their output with
reference transcripts. Their logs are in `extra/`.

* [Assembly](../audit/assembly/check.rs) tests low balances, exposed
  levels, omitted comparisons and the coefficients for long walks.
* [Capacity](../checks/openings/capacity.rs) checks that the conditional
  payments from actual ordered transitions are compatible with the
  singleton and pair requests and signed high transfers.
* [Opening domain](../audit/openings/check.rs) verifies the fixed
  direct-reversal convention, the supports of the direct and conditional
  amounts, the singleton reach observations and the addresses in the
  exterior fee table. It checks all 65 defaults, 292 triangular entries
  and 17 quadrangular entries against the contact and turn geometry.
* [Exterior budget](../checks/openings/budget.rs) checks the rate,
  allocation and transfer masks for the ordinary exterior payments.

The assembly and capacity programs receive a private view of the
required tables in which `low.txt` names the sparse closed prices.
The declaration list is `below`.
