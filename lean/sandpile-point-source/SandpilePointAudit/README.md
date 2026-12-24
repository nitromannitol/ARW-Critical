# The statement with Mathlib only

The theorem of this folder is restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what is
restated. The vocabulary restates the definitions that the statement uses, under their library names. To read what is
claimed, the challenge and the vocabulary are enough.

| Theorem | Claim |
| --- | --- |
| `point_source_sandpile` | the shape of the point source of the stochastic sandpile on `ℤ^d`, every `d ≥ 2` |

| File | Role |
| --- | --- |
| `Challenge.lean` | The theorem, with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/Grid.lean` | The sites of `ℤ^d` and their neighbours, from [`arw-monotonicity`](../../arw-monotonicity). |
| `Vocabulary/PointSource.lean` | Euclidean space and the volume of the unit ball, from [`arw-point-source`](../../arw-point-source). |
| `Vocabulary/PointStatements.lean` | Ball, radius, profile, `MainFor`, the sandpile and its threshold `rhoCS`, from the same folder. |
| `Solution.lean` | The same statement, proved from the library. |
| `comparator.json` | The modules, the theorem name and the permitted axioms. |
| `Axioms.lean` | The axiom report of the theorem. |

Run `./scripts/run_comparators.sh` from the folder `sandpile-point-source`.
