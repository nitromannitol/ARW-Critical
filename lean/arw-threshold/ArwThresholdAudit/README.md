# The statements with Mathlib only

The four theorems of this folder are restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what
is restated. The vocabulary has one file for each module of the libraries that it copies from, because Lean names some
parts of a definition after the module that holds it. To read what is claimed, the challenge and the vocabulary are
enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The four theorems, with the intentional `sorry`s of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/ThresholdStatements.lean` | Definitions of `Threshold/Statements.lean`, in this library. |
| `Vocabulary/ThresholdCorollaries.lean` | Definitions of `Threshold/Corollaries.lean`, in this library. |
| `Vocabulary/Defs.lean` | Definitions of `ArwDensity/Defs.lean`, in [`arw-density`](../../arw-density). |
| `Vocabulary/BStatements.lean` | Definitions of `ArwMonotonicity/BStatements.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Vocabulary/Absorption.lean` | Definitions of `ArwMonotonicity/Absorption.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Vocabulary/Grid.lean` | Definitions of `ArwMonotonicity/Grid.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Vocabulary/Statements.lean` | Definitions of `ArwMonotonicity/Statements.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Solution.lean` | The same statements, proved from the library. |
| `comparator.json` | The modules, the theorem names and the permitted axioms. |
| `Axioms.lean` | The axiom report of the four theorems. |

Run `./scripts/run_comparators.sh` from the folder `arw-threshold`.
