# The statements with Mathlib only

The density conjecture is stated here without hypotheses beyond `d ≥ 1` and a finite sleep rate `lam > 0`; see the
first paragraphs of the main README for what `rhoC` is and what is not formalized.

Nine theorems of the library are restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what
is restated. To read what is claimed, the challenge and the vocabulary are enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The nine statements, spelled out, each with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/Density.lean` | The definitions of this library that the statements use. |
| `Vocabulary/Network.lean` | The definitions of the library in [`arw-monotonicity`](../../arw-monotonicity) that they use. |
| `Solution.lean` | The same statements, proved by the library theorems. |
| `comparator.json` | The modules, the theorem names and the permitted axioms. |
| `Axioms.lean` | The axiom report of the main theorems and of the steps under them. |

Run `./scripts/run_comparators.sh` from the folder `arw-density`.
