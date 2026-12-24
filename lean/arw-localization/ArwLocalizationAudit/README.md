# The statement with Mathlib only

The theorem is the main theorem of the text for activated random walk, for `d ≥ 2`. It has no hypotheses beyond
`d ≥ 2`, a finite sleep rate `lam > 0` and a density `p` with `0 < p < rhoC d lam`. The text also states it for `d = 1`;
see the main README.

It is restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what
is restated. The vocabulary has one file for each module of the libraries that it copies from, because Lean names some
parts of a definition after the module that holds it. To read what is claimed, the challenge and the vocabulary are
enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The theorem, with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/LocalizationStatements.lean` | Definitions of `Localization/Statements.lean`, in this library; `shift` of `ArwDensity/Defs.lean`. |
| `Vocabulary/SpreadStatementsInner.lean` | Definitions of `Spread/StatementsInner.lean`, in [`arw-spread`](../../arw-spread). |
| `Vocabulary/SpreadStatements.lean` | Definitions of `Spread/Statements.lean`, in [`arw-spread`](../../arw-spread). |
| `Vocabulary/Defs.lean` | Definitions of `ArwDensity/Defs.lean`, in [`arw-density`](../../arw-density). |
| `Vocabulary/BStatements.lean` | Definitions of `ArwMonotonicity/BStatements.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Vocabulary/Absorption.lean` | Definitions of `ArwMonotonicity/Absorption.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Vocabulary/Grid.lean` | Definitions of `ArwMonotonicity/Grid.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Vocabulary/Statements.lean` | Definitions of `ArwMonotonicity/Statements.lean`, in [`arw-monotonicity`](../../arw-monotonicity). |
| `Solution.lean` | The same statement, proved from the library. |
| `comparator.json` | The modules, the theorem name and the permitted axioms. |
| `Axioms.lean` | The axiom report of the theorem. |

Run `./scripts/run_comparators.sh` from the folder `arw-localization`.
