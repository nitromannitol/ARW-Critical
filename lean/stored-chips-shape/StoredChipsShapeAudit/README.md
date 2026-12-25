# The statement with Mathlib only

The theorem of this folder is restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what is
restated. The vocabulary restates the definitions that the statement uses, under their library names. To read what is
claimed, the challenge and the vocabulary are enough.

A site of `ℤ^d` holds a height in `{0, ..., B}`. A particle that arrives at a site changes its height by a
rule with bounded storage, and the particles that are not stored jump to uniform nearest neighbours.

| Theorem | Claim |
| --- | --- |
| `shape` | every rule with bounded storage, every `d ≥ 1`: on every nonempty finite set the driven chain has exactly one stationary law; the Poisson threshold `ρ_c` lies in `(0, B]` and is the density of the stationary laws; almost surely the piles of `n` particles at the origin have finite range, lie between the balls of radii `(r ± ε) n^(1/d)`, have rescaled jump counts that converge to an explicit profile (in `L¹`, locally uniformly off the origin, and uniformly for `d = 1`), and have heights that converge weakly to `ρ_c` on the ball of radius `r` |

The ball of radius `r` has volume `1/ρ_c`. The piles of all `n` use the same randomness at the sites. That the
profile is the least nonnegative supersolution is not part of the statement.

| File | Role |
| --- | --- |
| [`Challenge.lean`](Challenge.lean) | The theorem, with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| [`Vocabulary/Statements.lean`](Vocabulary/Statements.lean) | The rule, the driven chain, the Poisson threshold, the piles and the profile. The rule and the chain are those of [`stored-chips`](../../stored-chips/StoredChips/Statements.lean). |
| [`Solution.lean`](Solution.lean) | The same statement, proved from the library. |
| [`comparator.json`](comparator.json) | The modules, the theorem name and the permitted axioms. |
| [`Axioms.lean`](Axioms.lean) | The axiom report of the theorem. |

Run `./scripts/run_comparators.sh` from the folder `stored-chips-shape`.
