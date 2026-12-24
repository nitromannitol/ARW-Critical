# The statement with Mathlib only

The theorem is the half on activated random walk of the main theorem of the text. It has no hypotheses beyond `d ≥ 2`
and a finite sleep rate `lam > 0`. The half on the stochastic sandpile and the identity of `ρ_c` with the stationary
density are not in it; see the main README.

It is restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what
is restated. The vocabulary has one file for each module of the libraries that it copies from, because Lean names
some parts of a definition after the module that holds it. To read what is claimed, the challenge and the vocabulary are enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The theorem, with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/PointStatements.lean` | Definitions of `ArwPoint/PointStatements.lean`, in this library. |
| `Vocabulary/PointSource.lean` | Definitions of `ArwPoint/PointSource.lean`, in this library. |
| `Vocabulary/Defs.lean` | Definitions of `ArwDensity/Defs.lean`, in [`arw-density`](../../arw-density). |
| `Vocabulary/BStatements.lean` | Definitions of `ArwMonotonicity/BStatements.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Vocabulary/Absorption.lean` | Definitions of `ArwMonotonicity/Absorption.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Vocabulary/Grid.lean` | Definitions of `ArwMonotonicity/Grid.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Vocabulary/Statements.lean` | Definitions of `ArwMonotonicity/Statements.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Solution.lean` | The same statement, proved from the library. |
| `comparator.json` | The modules, the theorem name and the permitted axioms. |
| `Axioms.lean` | The axiom report of the theorem. |

Run `./scripts/run_comparators.sh` from the folder `arw-point-source`.
