# The statements with Mathlib only

The seven theorems are restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the
library is what is restated. To read what is claimed, `Challenge.lean` and `Vocabulary.lean` are
enough.

The definitions are written for the sites of an interval and are not those of the libraries;
`Solution.lean` proves that they give the same laws and the same critical density.

| File | Role |
| --- | --- |
| `Challenge.lean` | The theorems, each with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary.lean` | The chain on an interval, its stationary laws, the observables, and the critical density on the line. |
| `Solution.lean` | The same statements, proved from the library. |
| `comparator.json` | The modules, the theorem names and the permitted axioms. |

Run `./scripts/run_comparators.sh` from the folder `arw-paired-d1`.
