# The statements with Mathlib only

The statements of the library are restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what
is restated. To read what is claimed, the challenge and the vocabulary are enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The four theorems, each with the intentional `sorry` of a challenge. |
| `Vocabulary/Statements.lean` | The statements and the definitions that they use. **Read this file.** |
| `Vocabulary/Site.lean` | The lattice `ℤ^d` and its unit vectors. |
| `Solution.lean` | The same theorems, proved by the library theorems. |
| `comparator.json` | The modules, the theorem names and the permitted axioms. |
| `Axioms.lean` | The axiom report of the theorems of the library and of the lemmas on the way. |

Run `./scripts/run_comparators.sh` from the folder `directed-sandpile`.
