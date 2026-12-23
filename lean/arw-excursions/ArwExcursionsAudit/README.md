# The statements with Mathlib only

The statement has no hypotheses beyond `d ≥ 2` and a finite sleep rate `lam > 0`; see the main README for what is and
what is not formalized.

It is restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what
is restated. To read what is claimed, the challenge and the vocabulary are enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The theorem and the fact that its measure is a probability, each with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/Excursions.lean` | The definitions of this library that the statements use. |
| `Vocabulary/PointSource.lean` | The definitions of the point source (`PointSource.lean`) that they use. |
| `Vocabulary/Density.lean` | The definitions of [`arw-density`](../../arw-density) that they use. |
| `Vocabulary/Network.lean` | The definitions of [`arw-monotonicity`](../../arw-monotonicity) that they use. |
| `Solution.lean` | The same statements, proved from the library. |
| `comparator.json` | The modules, the theorem names and the permitted axioms. |
| `Axioms.lean` | The axiom report of the theorem and of the steps under it. |

Run `./scripts/run_comparators.sh` from the folder `arw-excursions`.
