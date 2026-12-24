# The statement with Mathlib only

The theorem of this folder is restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what
is restated. The vocabulary has one file for each module of the libraries that it copies from, because Lean names some
parts of a definition after the module that holds it. To read what is claimed, the challenge and the vocabulary are
enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The theorem, with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/Final.lean` | Definitions of `ArwInterface/Final.lean`, in this library. |
| `Vocabulary/Root.lean` | Definitions of `ArwInterface/Root.lean`, in this library. |
| `Vocabulary/OdometerStatements.lean` | Definitions of `ArwInterface/Statements.lean`, in this library. |
| `Vocabulary/Limit.lean` | Definitions of `ArwInterface/Limit.lean`, in this library. |
| `Vocabulary/Facts.lean` | Definitions of `ArwInterface/Facts.lean`, in this library. |
| `Vocabulary/Model.lean` | Definitions of `ArwInterface/Model.lean`, in this library. |
| `Vocabulary/Hyperuniformity.lean` | Definitions of `HyperuniformD1/Statements.lean`, in [`arw-hyperuniformity-d1`](../../arw-hyperuniformity-d1). |
| `Vocabulary/Defs.lean` | Definitions of `ArwDensity/Defs.lean`, in [`arw-density`](../../arw-density). |
| `Vocabulary/BStatements.lean` | Definitions of `ArwMonotonicity/BStatements.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Vocabulary/Absorption.lean` | Definitions of `ArwMonotonicity/Absorption.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Vocabulary/Grid.lean` | Definitions of `ArwMonotonicity/Grid.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Vocabulary/Statements.lean` | Definitions of `ArwMonotonicity/Statements.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Solution.lean` | The same statement, proved from the library. |
| `comparator.json` | The modules, the theorem name and the permitted axioms. |
| `Axioms.lean` | The axiom report of the theorem. |

Run `./scripts/run_comparators.sh` from the folder `arw-interface`.
