# The statement with Mathlib only

The theorem is the activated random walk half of the main theorem of the text on spread below the critical density, for
every `d ≥ 1`. It has no hypotheses beyond `d ≥ 1` and a finite sleep rate `lam > 0`. The half on the stochastic sandpile
is in [`SandpileSpreadAllAudit`](../SandpileSpreadAllAudit).

It is restated here and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what
is restated. The vocabulary is that of the audit of the folder [`arw-spread`](../../arw-spread), which states the same theorem for
`d ≥ 2`; it imports only Mathlib. To read what is claimed, the challenge and that vocabulary are enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The theorem, with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| [`ArwSpreadAudit/Vocabulary/`](../../arw-spread/ArwSpreadAudit/Vocabulary) | The definitions of the statement, over Mathlib. |
| `Solution.lean` | The same statement, proved from the library. |
| `comparator.json` | The modules, the theorem name and the permitted axioms. |
| `Axioms.lean` | The axiom report of the theorem. |

Run `./scripts/run_comparators.sh` from the folder `arw-localization`.
