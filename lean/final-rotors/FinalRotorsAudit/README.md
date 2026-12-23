# The statements with Mathlib only

A check for [leanprover/comparator](https://github.com/leanprover/comparator): three theorems, stated without the library.

| File | Content |
|---|---|
| `Vocabulary/Growth.lean` | The lattice, lists of departures and the aggregate. It imports only Mathlib. |
| `Vocabulary/Aligned.lean` | All rotors north and the particles released one after another. It imports only the file above. |
| `Vocabulary/Final.lean` | The final rotors, the exceptional set and the two statements. It imports only the file above. |
| `Challenge.lean` | The three theorems, each with one intentional `sorry`. |
| `Solution.lean` | The same theorems, proved by the library. |
| `comparator.json` | The names of the theorems and the permitted axioms. |

`density` and `process` are the theorem of this folder, for the aggregate and for the particles released one after
another. `release` is proved in [`lean/aligned-rotor`](../../aligned-rotor/README.md):
every released particle stops, so that the second statement is about a process that exists and its sets are the finite
sets of the first.

The comparator checks that both files state the same theorems with the same definitions all the way down, that only
`propext`, `Classical.choice` and `Quot.sound` are used, and that the Lean kernel and nanoda, an independent implementation
of the kernel, accept the proofs.

From the folder `lean/final-rotors`:

```bash
lake build FinalRotors FinalRotorsAudit
bash scripts/run_comparators.sh
```

The build prints one warning for each `sorry` of `Challenge.lean`.
