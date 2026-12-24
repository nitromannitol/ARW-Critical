# Activated random walk with two-sided stacks, in Lean 4

[![CI of arw-incompressibility](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility.yml)
[![Comparator audit of arw-incompressibility](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility-comparator.yml)

A library in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It holds the lemmas which the proofs of
[`arw-incompressibility`](../arw-incompressibility) and [`arw-thermodynamic`](../arw-thermodynamic) take from a representation of activated random walk by two-sided
stacks of instructions on a finite set: the terminal law, the bounds on the Green function of the cube, the net of
potentials, the estimate for events which depend on disjoint cubes, and the concentration of the density on cubes.

The folder states no result of its own. What is proved for whom, and which statements have been compared with Mathlib
only, is said in the folders which use it. It has no `sorry` and no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`, and it is built and checked by the checks of those folders.

AI agents directed by Ahmed Bou-Rabee wrote the Lean statements and proofs. No person has read the argument, and no
person has yet compared the statements with the literature.

It requires [`arw-density`](../arw-density) as a path requirement, and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`. Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`.

## Licence

Apache 2.0, see `LICENSE`.
