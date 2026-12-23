# Verified proofs

A proof counts as verified when a person has read and checked it, or when a Lean formalization of it in [lean](lean) builds with no `sorry` and no axioms beyond Lean's standard ones.

No result in this repository has yet been verified by a person. The rows below say what has been verified, and how.

When you have checked a proof, add a row. Say how it was verified, what was checked (the whole proof or particular sections), and anything you found. Report a possible error in an [issue](https://github.com/nitromannitol/ARW-Critical/issues/new/choose) as well.

| Paper | Verified by | How | What was checked | Notes |
|---|---|---|---|---|
| [monotonicity](results/02-wired-limit/monotonicity.pdf) | Lean | Lean, [lean/arw-monotonicity](lean/arw-monotonicity): builds with no `sorry` and only the three standard axioms; a comparator audit against restatements that use only Mathlib | Theorem 1.1 and Corollary 1.2 | The law of the final configuration is defined as the absorption law of the chain of jumps and sleep attempts; that it is the law of the process in continuous time is not formalized. `π_V` is the law from one active particle on every site; it is proved stationary, but not to be the only stationary law of the chain that adds at a uniformly random site. No person has compared the Lean statements with the paper. |
| [wired](results/02-wired-limit/wired.pdf) | Lean | Lean, [lean/arw-monotonicity](lean/arw-monotonicity): builds with no `sorry` and only the three standard axioms; a comparator audit against restatements that use only Mathlib | Theorem 1.1 and Theorem 2.1 only | Theorem 1.2 (fluctuations in dimension one) and its proof are not checked. The law of the final configuration is defined as the absorption law of the chain of jumps and sleep attempts; that it is the law of the process in continuous time is not formalized. `π_V` is the law from one active particle on every site; it is proved stationary, but not to be the only stationary law of the chain that adds at a uniformly random site. No person has compared the Lean statements with the paper. |
| none in this repository: ball limit for a sandpile on a periodic graph | Lean | [lean/periodic-sandpiles](lean/periodic-sandpiles), Lean 4.32.0; comparator | `Sphere.counterexample`, for `d = 4` with the source at the hub | no rate; the radius is not computed |
| none in this repository: irrational growth matrices on the square lattice | Lean | [lean/periodic-sandpiles](lean/periodic-sandpiles), Lean 4.32.0; comparator | `Square.unit_family`, `Square.all_unit_boundary`, the example `square_lattice_counterexample` | `Square.segment`, the weighted versions and the integer cap are proved in Lean but not checked by the comparator |
