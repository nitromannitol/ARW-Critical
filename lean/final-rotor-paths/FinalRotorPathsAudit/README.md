# The statement with Mathlib only

A check for [leanprover/comparator](https://github.com/leanprover/comparator): one theorem, stated without the library.

| File | Content |
|---|---|
| `Vocabulary/Growth.lean` | The lattice, lists of departures and the aggregate. It imports only Mathlib. |
| `Vocabulary/Paths.lean` | All rotors north, the final rotors, the exceptions, the two flows and the statement. It imports only the file above. |
| `Challenge.lean` | The theorem, with one intentional `sorry`. |
| `Solution.lean` | The same theorem, proved by the library. |
| `comparator.json` | The name of the theorem and the permitted axioms. |

`cardinal` is the theorem of this folder. That the aggregate with all rotors north exists, and that releasing the
particles one after another gives it, is proved in [`lean/aligned-rotor`](../../aligned-rotor/README.md).

The comparator checks that both files state the same theorem with the same definitions all the way down, that only
`propext`, `Classical.choice` and `Quot.sound` are used, and that the Lean kernel and nanoda, an independent implementation
of the kernel, accept the proof.

From the folder `lean/final-rotor-paths`:

```bash
lake build FinalRotorPaths FinalRotorPathsAudit
bash scripts/run_comparators.sh
```

The build prints one warning for the `sorry` of `Challenge.lean`.
