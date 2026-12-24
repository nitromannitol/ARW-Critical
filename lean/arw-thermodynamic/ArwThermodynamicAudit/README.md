# The statements with Mathlib only

The theorems have no hypotheses beyond `d ≥ 1` and, for activated random walk, a finite sleep rate `lam > 0`; see the
main README for what is and what is not formalized.

They are restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what
is restated. To read what is claimed, the challenge and the vocabulary are enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The two density theorems and the positivity of the threshold, each with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/Thermodynamic.lean` | The definition of this library that the statement on activated random walk uses. |
| `Vocabulary/Sandpile.lean` | The definitions of this library that the statement on the sandpile uses. |
| `Vocabulary/Defs.lean` | The definitions of [`arw-density`](../../arw-density) that they use. |
| `Vocabulary/Grid.lean`, `BStatements.lean`, `Absorption.lean`, `Statements.lean` | The definitions of [`arw-monotonicity`](../../arw-monotonicity) that they use, divided as in that library. |
| `Solution.lean` | The same statements, proved from the library. |
| `comparator.json` | The modules, the theorem names and the permitted axioms. |
| `Axioms.lean` | The axiom report of the theorems and of the steps under them. |

Run `./scripts/run_comparators.sh` from the folder `arw-thermodynamic`.
