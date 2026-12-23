# The statements with Mathlib only

The statements have no hypotheses beyond `d ≥ 1` and a finite sleep rate `lam > 0`; see the first paragraphs of the
main README for what `rhoC` is and what is not formalized.

The six statements of the library are restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what
is restated. To read what is claimed, the challenge and the vocabulary are enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The six statements, spelled out, each with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/Hockey.lean` | The definitions of this library that the statements use. |
| `Vocabulary/Density.lean` | The definitions of [`arw-density`](../../arw-density) that they use. |
| `Vocabulary/Network.lean` | The definitions of [`arw-monotonicity`](../../arw-monotonicity) that they use. |
| `Solution.lean` | The same statements, proved by the library theorem. |
| `comparator.json` | The modules, the theorem names and the permitted axioms. |
| `Axioms.lean` | The axiom report of the theorem and of the steps under it. |

Run `./scripts/run_comparators.sh` from the folder `arw-hockey-stick`.
