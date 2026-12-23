# The statements with Mathlib only

A check for [leanprover/comparator](https://github.com/leanprover/comparator): five theorems, stated without the library.

| File | Content |
|---|---|
| `Vocabulary/Growth.lean` | The lattice, lists of departures and the aggregate. It imports only Mathlib. |
| `Vocabulary/Sectors.lean` | The rotors, the released particles, the first entry, the sectors and the four statements. It imports only the file above. |
| `Challenge.lean` | The five theorems, each with one intentional `sorry`. |
| `Solution.lean` | The same theorems, proved by the library. |
| `comparator.json` | The names of the theorems and the permitted axioms. |

`sectors`, `unique`, `rate` and `proportions` are the four theorems of this folder. `release` is proved in
[Aligned-Rotor-Aggregation](https://github.com/nitromannitol/Aligned-Rotor-Aggregation): every released particle stops, so
that the first entries are about a process that exists.

The comparator checks that both files state the same theorems with the same definitions all the way down, that only
`propext`, `Classical.choice` and `Quot.sound` are used, and that the Lean kernel and nanoda, an independent implementation of
the kernel, accept the proofs.

From the folder `lean/rotor-sectors`:

```bash
lake build FourSectors FourSectorsAudit
bash scripts/run_comparators.sh
```

The build prints one warning for each `sorry` of `Challenge.lean`.
