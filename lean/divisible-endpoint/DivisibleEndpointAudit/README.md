# The statement with Mathlib only

The statement of the library is restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what
is restated. To read what is claimed, the challenge and the vocabulary are enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The statement, spelled out, with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/Basic.lean`, `Scenery.lean`, `Setting.lean` | The definitions that the statement uses, one file for each file of the library they come from. |
| `Solution.lean` | The same statement, proved by the library theorem. |
| `comparator.json` | The modules, the theorem name and the permitted axioms. |
| `Axioms.lean` | The axiom report of the theorem and of the steps under it. |

Run `./scripts/run_comparators.sh` from the folder `divisible-endpoint`.
