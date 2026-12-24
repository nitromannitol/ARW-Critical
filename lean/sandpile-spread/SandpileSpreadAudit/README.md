# The statement with Mathlib only

The theorem of this folder is restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what is
restated. The vocabulary restates the definitions that the statement uses, under their library names. To read what is
claimed, the challenge and the vocabulary are enough.

| Theorem | Claim |
| --- | --- |
| `subcritical_sandpile` | the stochastic sandpile on `ℤ^d`, every `d ≥ 2`: concentration of the stationary density around `ρ_c`, the tail and the moments of the odometer below `ρ_c`, and confinement |

| File | Role |
| --- | --- |
| `Challenge.lean` | The theorem, with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/SpreadStatements.lean` | The parts of the theorem, from [`SandpileSpread/Statements.lean`](../SandpileSpread/Statements.lean). |
| `Vocabulary/Sandpile.lean` | The driven chain of the sandpile and its stationary laws, from [`arw-thermodynamic`](../../arw-thermodynamic). |
| `Vocabulary/Law.lean` | The joint law of the Poisson numbers and the directions, from [`critical-densities`](../../critical-densities). |
| `Vocabulary/PointStatements.lean` | The sandpile, its odometer and its threshold `rhoCS`, from [`arw-point-source`](../../arw-point-source). The ball, the radius, the profile and `MainFor` in this file are not used here. |
| `Vocabulary/PointSource.lean` | Euclidean space, from the same folder; only the unused definitions need it. |
| `Vocabulary/Defs.lean` | The box and the number of occupied sites, from [`arw-density`](../../arw-density). |
| `Vocabulary/Grid.lean` | The sites of `ℤ^d` and their neighbours, from [`arw-monotonicity`](../../arw-monotonicity). |
| `Solution.lean` | The same statement, proved from the library. |
| `comparator.json` | The modules, the theorem name and the permitted axioms. |
| `Axioms.lean` | The axiom report of the theorem. |

Run `./scripts/run_comparators.sh` from the folder `sandpile-spread`.
