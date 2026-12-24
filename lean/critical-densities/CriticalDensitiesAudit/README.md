# The statements with Mathlib only

The theorems of this folder are restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what is
restated. The vocabulary restates the definitions that the statements use, under their library names; it also holds a
few definitions of the same modules that no statement uses, so that the two sides give the same names to what Lean
generates. To read what is claimed, the challenge and the vocabulary are enough.

| Theorem | Claim |
| --- | --- |
| `expansion_arw` | the expansion of the critical density of activated random walk, with its coefficients of degrees 0, 1 and 2 |
| `lower_driven_ssm` | the lower bound for the density of the driven sandpile on large cubes, `d ≥ 2`; not for its fixation threshold |
| `expansion_ssm` | the expansion of the fixation threshold of the stochastic sandpile, with its coefficients of degrees 0, 1 and 2 |
| `strict_ssm` | fixation of the sandpile below the lower bound, and the bound for its threshold, `d ≥ 2` |
| `strict_ssm_all` | the same two statements in every dimension `d ≥ 1` |

| File | Role |
| --- | --- |
| `Challenge.lean` | The theorems, with the intentional `sorry`s of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/Network.lean` | Definitions of [`arw-monotonicity`](../../arw-monotonicity). |
| `Vocabulary/Density.lean` | Definitions of `ArwDensity/Defs.lean` in [`arw-density`](../../arw-density), among them `rhoC`. |
| `Vocabulary/Sampler.lean`, `Green.lean`, `Thermo.lean` | Definitions of [`arw-stacks`](../../arw-stacks): the driven sandpile. |
| `Vocabulary/PointStatements.lean` | `Concentrates`, the sandpile odometer and its threshold `rhoCS`, from [`arw-point-source`](../../arw-point-source). |
| `Vocabulary/HighDimStatements.lean` | Definitions of `HighDim/Statements.lean` and `HighDim/Ident/Statements.lean`, in this library. |
| `Solution.lean` | The same statements, proved from the library. |
| `comparator.json` | The modules, the theorem names and the permitted axioms. |
| `Axioms.lean` | The axiom report of the theorems. |

Run `./scripts/run_comparators.sh` from the folder `critical-densities`. To add a theorem, state it at the end of
`Challenge.lean` and of `Solution.lean`, add its name to `comparator.json`, and add to `Vocabulary/` the definitions it
uses. `python3 scripts/check_pair.py` checks that the three agree and that the challenge imports only Mathlib.
