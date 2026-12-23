# The statements with Mathlib only

A check for [leanprover/comparator](https://github.com/leanprover/comparator): thirteen theorems, stated without the libraries.

| File | Content |
|---|---|
| `Vocabulary.lean` | The lattice, the two odometers, the burning test, the random field and eleven statements. It imports only Mathlib. |
| `CloseCountVocabulary.lean` | The definitions on `CloseCount` and the two statements about it. It imports only `Vocabulary.lean`. |
| `Challenge.lean` | The thirteen theorems, each with one intentional `sorry`. |
| `Solution.lean` | The same theorems, proved by the library. |
| `comparator.json` | The names of the theorems and the permitted axioms. |

| Statement | Theorem | Content |
|---|---|---|
| `TheoremTwo` | `theoremTwo` | exactly one of `Subq` almost surely, and `Quad c` almost surely for some `c > 0` |
| `Exclusive` | `exclusive` | the two alternatives exclude each other for every single configuration |
| `InteriorRecurrent` | `interiorRecurrent` | under `Quad c`, the stabilized pile passes the burning test at depth `εn`, with either boundary condition, for all sets in a box at once |
| `Trimming` | `trimming` | if `Quad c` holds almost surely, one deterministic sequence `k_n = o(n)` is a sufficient depth for all these sets |
| `SubqOfNotRec` | `subqOfNotRec` | if `Rec` or `RecOpen` fails with positive probability, then `Subq` almost surely |
| `CloseCountOfQuad` | `closeCount_of_quad` | under `Quad c`, both `CloseCount` and `CloseCountOpen` hold for every bounded `W` whose boundary has volume zero |
| `SubqOfNotCloseCount` | `subq_of_not_closeCount` | if this conclusion fails with positive probability, then `Subq` almost surely |
| `TheoremOne` | `theoremOne` | the case of bounded i.i.d. heights in the plane with mean in `[2, 3]`, not stabilizable and with `Rec` failing almost surely: `Subq` almost surely |
| `RoundedLimit` | `roundedLimit` | under `Subq`, for every bounded `W` whose boundary has volume zero, `v_n(⌊ny⌉)/n²` tends to `0` uniformly in `y`, for every way of rounding |
| `SinkIsCount`, `OpenIsCount` | `sinkIsCount`, `openIsCount` | `w_A` and `v_n` are the counts of a finite legal sequence of topplings and the least stabilizing functions |
| `ConstantHeight`, `ConstantFull` | `constantHeight`, `constantFull` | the constant height `d` is recurrent and has subquadratic growth; the constant height `2d` has quadratic growth |

**Close to recurrent** is meant as `Rec` and `RecOpen`, or, counted in sites, as `CloseCount` and `CloseCountOpen`, in
`Vocabulary.lean` and `CloseCountVocabulary.lean`; [`../README.md`](../README.md) says what is not covered. The library theorem
`burnTest_iff_recurrent`, which speaks of a definition of the library, is not repeated here.

The comparator checks that both files state the same theorems with the same definitions all the way down, that only
`propext`, `Classical.choice` and `Quot.sound` are used, and that the Lean kernel and nanoda, an independent implementation of
the kernel, accept the proofs.

From the folder `lean/odometer-growth`:

```bash
lake build OdometerGrowth OdometerGrowthAudit
bash scripts/run_comparators.sh
```

The build prints one warning for each `sorry` of `Challenge.lean`.
