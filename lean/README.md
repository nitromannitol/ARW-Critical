# Lean formalizations

Formal proofs of results in this repository, in Lean 4 with Mathlib. A complete formalization counts as verification and is recorded in [VERIFIED.md](../VERIFIED.md).

- Each folder here is a Lake project of its own, with its Lean version, Mathlib version, manifest, comparator audit, licence and README.
- A folder states theorems and proves them with no `sorry` and no axioms beyond Lean's standard ones (`propext`, `Classical.choice`, `Quot.sound`); the table says what is not covered. The only `sorry`s are the intentional ones in the challenge files of the comparator audits.
- The README of each folder says who produced it, and with which AI model if any.
- Each folder has its own GitHub checks: one builds it and checks the axioms, and one compares its statements with restatements that use only Mathlib. They run when that folder changes, or by hand.

To build a folder, run `lake exe cache get` and `lake build` in it.

## Results

| Result | Paper | Lean theorem | What is proved | Not covered | Checks |
|---|---|---|---|---|---|
| Monotonicity in the number of particles | [monotonicity](../results/02-wired-limit/monotonicity.pdf), Theorem 1.1; [wired](../results/02-wired-limit/wired.pdf), Theorem 2.1 | [`inputMonotonicity`](arw-monotonicity/ArwMonotonicity/Main.lean) | For every finite network and all `h ≤ h'` on `V`: `L_V(h) ≤ L_V(h')` in stochastic order. | The process in continuous time. | [![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity.yml) [![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity-comparator.yml) |
| Monotonicity in the domain | [monotonicity](../results/02-wired-limit/monotonicity.pdf), Theorem 1.1; [wired](../results/02-wired-limit/wired.pdf), Theorem 2.1 | [`domainMonotonicity`, `wiredDomination`](arw-monotonicity/ArwMonotonicity/Main.lean) | For every finite network, every `U ⊂ V` and every `h`: `L_U(h restricted to U)` is at most the restriction of `L_V(h)` to `U`. On `ℤ^d`, for every `d ≥ 1`, `λ > 0` and all finite `U ⊂ V`: `π_U` is at most the restriction of `π_V` to `U`. | The process in continuous time. | [![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity.yml) [![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity-comparator.yml) |
| Infinite-volume limit | [monotonicity](../results/02-wired-limit/monotonicity.pdf), Corollary 1.2; [wired](../results/02-wired-limit/wired.pdf), Theorem 1.1 | [`wiredLimit`](arw-monotonicity/ArwMonotonicity/Main.lean) | For every `d ≥ 1` and `λ > 0` there is a translation invariant probability law `π` on `{0,1}^{ℤ^d}` such that for every finite `W ⊂ ℤ^d` and every `σ ∈ {0,1}^W`, `π_V(the configuration equals σ on W)` tends to `π(the configuration equals σ on W)` as `V` increases over the finite subsets of `ℤ^d`, ordered by inclusion. | The process in continuous time. That `π_V = L_V(1)` is the only stationary law of the chain which adds at one fixed site (Levine and Silvestri, Proposition 10) is not proved here. The fluctuation bound in dimension one, Theorem 1.2 of wired. | [![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity.yml) [![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-monotonicity-comparator.yml) |

### Definitions for activated random walk

A **finite network** is a finite set `V` of sites with jump probabilities `P_ij ≥ 0` and sleep rates `λ_i > 0`, such that `Σ_j P_ij ≤ 1`, `P_ii = 0` and `P^n → 0`. An active particle at `i` jumps at rate 1, to `j` with probability `P_ij` and out of the system with the remaining probability; alone on its site, it falls asleep at rate `λ_i`; a sleeper wakes when another particle arrives. For `h : V → {0, 1, 2, …}`, `L_V(h)` is the law of the final configuration when `h(v)` active particles start at each `v` and no particle is asleep, and `π_V = L_V(1)`. For two laws `μ`, `ν` on `{0,1}^V`, `μ` is at most `ν` in stochastic order if `∫ f dμ ≤ ∫ f dν` for every increasing `f : {0,1}^V → ℝ`. In Lean, `L_V(h)` is defined as the absorption law of the chain of jumps and sleep attempts. On `ℤ^d`, a finite set `V` is the network with `P_ij = 1/(2d)` between nearest neighbours in `V` and `λ_i = λ`.

[arw-monotonicity/README.md](arw-monotonicity/README.md) lists the other theorems of the folder, among them the stationarity of `π_V`, and gives the credit.

## Licence

The code in each folder is under the Apache License 2.0, the `LICENSE` file of the folder. The rest of the repository is licensed as [LICENSE.md](../LICENSE.md) says.
