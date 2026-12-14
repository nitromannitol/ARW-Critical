# Lean formalizations

Formal proofs of results in this repository, in one Lean 4 project that uses Mathlib. A complete formalization counts as verification and is recorded in [VERIFIED.md](../VERIFIED.md).

- Use one file per paper, named after it. For example, `lean/ArwCritical/Monotonicity.lean` formalizes [monotonicity](../results/02-wired-limit/monotonicity.pdf).
- A file states the main theorem of the paper and proves it with no `sorry` and no axioms beyond Lean's standard ones (`propext`, `Classical.choice`, `Quot.sound`).
- The first lines of each file say who produced it, and with which AI model if any.
- The first formalization sets up the Lake project here. A GitHub check that builds the project and checks the axioms will be added at the same time.
