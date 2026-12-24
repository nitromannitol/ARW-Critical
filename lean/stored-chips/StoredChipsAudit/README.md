# The statement with Mathlib only

The theorem of this folder is restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what is
restated. The vocabulary restates the definitions that the statement uses, under their library names. To read what is
claimed, the challenge and the vocabulary are enough.

| Theorem | Claim |
| --- | --- |
| `density_theorem` | every rule with bounded storage, every `d ≥ 1`: on every nonempty finite set the driven chain has one stationary law, and on cubes the average height concentrates exponentially in the volume at one number `ρ` |

| File | Role |
| --- | --- |
| [`Challenge.lean`](Challenge.lean) | The theorem, with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| [`Vocabulary/Statements.lean`](Vocabulary/Statements.lean) | The rule, stabilization, the driven chain and concentration, from [`StoredChips/Statements.lean`](../StoredChips/Statements.lean). |
| [`Solution.lean`](Solution.lean) | The same statement, proved from the library. |
| [`comparator.json`](comparator.json) | The modules, the theorem name and the permitted axioms. |
| [`Axioms.lean`](Axioms.lean) | The axiom report of the theorem. |

Run `./scripts/run_comparators.sh` from the folder `stored-chips`.
