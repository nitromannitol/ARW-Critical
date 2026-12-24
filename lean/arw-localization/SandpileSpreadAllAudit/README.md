# The statement with Mathlib only

The theorem is the stochastic sandpile half of the main theorem of the text on spread below the critical density, for
every `d ≥ 1`: concentration of the stationary density around `ρ_c`, the tail and the moments of the odometer below
`ρ_c`, and confinement. It includes `0 < ρ_c ≤ 1` and that the driven chain has exactly one stationary law. There are no
hypotheses beyond `d ≥ 1`. The half on activated random walk is in [`ArwSpreadAllAudit`](../ArwSpreadAllAudit).

It is restated here and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what
is restated. The vocabulary is that of the audit of the folder [`sandpile-spread`](../../sandpile-spread), which states the same theorem for
`d ≥ 2`; it imports only Mathlib. To read what is claimed, the challenge and that vocabulary are enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The theorem, with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| [`SandpileSpreadAudit/Vocabulary/`](../../sandpile-spread/SandpileSpreadAudit/Vocabulary) | The definitions of the statement, over Mathlib. |
| `Solution.lean` | The same statement, proved from the library. |
| `comparator.json` | The modules, the theorem name and the permitted axioms. |
| `Axioms.lean` | The axiom report of the theorem. |

Run `./scripts/run_comparators.sh` from the folder `arw-localization`.
