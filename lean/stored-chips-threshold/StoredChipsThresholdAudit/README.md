# The statement with Mathlib only

The theorems of this folder are restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what is
restated. The vocabulary restates the definitions that the statement uses, under their library names. To read what is
claimed, the challenge and the vocabulary are enough.

A site of `ℤ^d` holds a height in `{0, ..., B}`. A particle that arrives at a site changes its height by a
rule with bounded storage, and the particles that are not stored jump to uniform nearest neighbours.

| Theorem | Claim |
| --- | --- |
| `threshold_and_fixation` | every rule with bounded storage, every `d ≥ 1`: on every nonempty finite set the driven chain has exactly one stationary law; the Poisson threshold `ρ_c` lies in `(0, B]` and the average height on cubes concentrates at it, exponentially in the volume; for independent, identically distributed inputs of mean `p` with a finite exponential moment there is almost sure fixation for `p < ρ_c`, and for `p > ρ_c`, if every value has positive probability, fixation does not hold almost surely |
| `fixation_threshold_full` | for the same inputs there is almost sure fixation for `p < ρ_c`, and for `p > ρ_c`, if every value has positive probability, fixation fails almost surely |

| File | Role |
| --- | --- |
| [`Challenge.lean`](Challenge.lean) | The theorems, with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| [`Vocabulary/Statements.lean`](Vocabulary/Statements.lean) | The rule, the driven chain, stabilization, the Poisson threshold and fixation for a general input law. The rule and the chain are those of [`stored-chips`](../../stored-chips/StoredChips/Statements.lean). |
| [`Vocabulary/AlmostSure.lean`](Vocabulary/AlmostSure.lean) | Almost sure failure of fixation above the threshold. |
| [`Solution.lean`](Solution.lean) | The same statements, proved from the library. |
| [`comparator.json`](comparator.json) | The modules, the theorem names and the permitted axioms. |
| [`Axioms.lean`](Axioms.lean) | The axiom report of the theorems. |

Run `./scripts/run_comparators.sh` from the folder `stored-chips-threshold`.
