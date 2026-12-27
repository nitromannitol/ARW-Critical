# Comparing the four statements

`Vocabulary.lean` imports only Mathlib and repeats the definitions. `Propositions.lean` repeats the four propositions, in a file of their own as in the library.
`Challenge.lean` imports only that vocabulary. Its four intentional `sorry` proofs
are outside the default build. `Solution.lean` imports the production library and
proves the same headers using the four `_holds` theorems. Keep the two import trees separate.

From the package directory run `python3 -I scripts/check_pair.py` to check imports,
headers and configuration. Run `lake build AlternatingSpinners AlternatingSpinnersAudit`,
then `bash scripts/run_comparators.sh`. Set `COMPARATOR_BIN`, `COMPARATOR_LANDRUN`,
`COMPARATOR_LEAN4EXPORT` and `COMPARATOR_NANODA` to the executables pinned in the
[workflow](../../../.github/workflows/alternating-spinners-comparator.yml).

The comparator checks the statements and their dependencies with Lean kernel replay
and NanoDa. The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`.
The default log is `.lake/comparator-logs/AlternatingSpinnersAudit.log`.
