# The statements with Mathlib only

Three statements are restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the
library is what is restated. To read what is claimed, `Challenge.lean` and `Vocabulary.lean` are
enough.

The definitions are written for an interval of `ℤ` and are not those of the libraries; `Solution.lean`
proves that they give the same laws and the same limit.

| File | Role |
| --- | --- |
| `Challenge.lean` | The existence of the limit, the variance of `{1, ..., n}` divided by `n` tending to 0, and the bound `C n ^ (2 β)` with `β < 1/2`, each with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary.lean` | The chain on an interval, its final law, the limit, and the number of particles. |
| `Solution.lean` | The same statements, proved from the library. |
| `comparator.json` | The modules, the theorem names and the permitted axioms. |

Run `./scripts/run_comparators.sh` from the folder `arw-hyperuniformity-d1`.
