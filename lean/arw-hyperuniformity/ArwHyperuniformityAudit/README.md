# The statements with Mathlib only

The four theorems of this folder are restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what
is restated. The vocabulary has one file for each module that it copies from, because Lean names some parts of a
definition after the module that holds it. To read what is claimed, the challenge and the vocabulary are enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The four theorems, with the intentional `sorry`s of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/Statements.lean` | The statements, as in `Hyperuniformity/LowerStatements.lean`. |
| `Vocabulary/Wired.lean` | Definitions of `ArwDensity/Defs.lean`, in [`arw-density`](../../arw-density). |
| `Vocabulary/Network.lean` | Definitions of `ArwMonotonicity/Statements.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Solution.lean` | The same statements, proved from the library. |
| `comparator.json` | The modules, the theorem names and the permitted axioms. |
| `Axioms.lean` | The axiom report. |

Run `./scripts/run_comparators.sh` from the folder `arw-hyperuniformity`.
