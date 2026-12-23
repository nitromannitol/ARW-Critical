# The statements with Mathlib only

A check for [leanprover/comparator](https://github.com/leanprover/comparator): three theorems, stated without the library.

| File | Content |
|---|---|
| `Vocabulary/Growth.lean` | The lattice, lists of departures and the aggregate. It imports only Mathlib. |
| `Vocabulary/Aligned.lean` | The rotors of this theorem and the statements. It imports only the file above. |
| `Challenge.lean` | The three theorems, each with one intentional `sorry`. |
| `Solution.lean` | The same theorems, proved by the library. |
| `comparator.json` | The names of the theorems and the permitted axioms. |
| `Axioms.lean` | The axiom report of the 92 main theorems and lemmas of the library. |

The comparator checks that both files state the same theorems with the same definitions all the way down, that only
`propext`, `Classical.choice` and `Quot.sound` are used, and that the Lean kernel and nanoda, an independent implementation of
the kernel, accept the proofs.

From the folder `lean/aligned-rotor`:

```bash
lake build AlignedRotor AlignedRotorAudit
bash scripts/run_comparators.sh
```

The build prints one warning for each `sorry` of `Challenge.lean`.
