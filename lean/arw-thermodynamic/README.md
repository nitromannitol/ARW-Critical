# Density theorems for activated random walk and the stochastic sandpile on cubes, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-thermodynamic.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-thermodynamic.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-thermodynamic-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-thermodynamic-comparator.yml)

A formalization in Lean 4 with Mathlib of the main theorem of this text:

> **AI-generated text, unverified.** *A limiting density and exponential concentration for the driven stochastic
> sandpile.* [PDF](../../results/01-density-conjecture/thermodynamic.pdf),
> [source](../../results/01-density-conjecture/thermodynamic.tex).

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Drop particles one at a time at random sites of a cube, let the system settle after each one, and remove the particles that
leave the cube. After a long time the number of particles fluctuates around a typical value. The theorems say that this
number, divided by the volume, is close to a constant when the cube is large. The probability of a deviation of fixed size
is exponentially small in the volume.

This is proved for two models, activated random walk and the stochastic sandpile, in every dimension `d ≥ 1`. Nothing is
assumed. For activated random walk the constant is identified with a critical density, which is defined from finite boxes.
The density conjecture asks for this identification; [Scope](#scope) says what is left open about `ρ_c`. **For the sandpile the constant is not identified with a
critical density.**

## The paper

Both models live on a finite set `V ⊂ ℤ^d`, and every site of `V` holds some number of particles. Both have a *driven
chain*. One step of it adds a particle at a uniformly chosen site of `V` and lets the system settle. After each step a site
holds at most one particle, so a state of the chain records which sites are occupied. A law on these states is *stationary*
if one step of the chain does not change it.

Below, `C_n = {0, …, n−1}^d` is the cube of side `n`, and `N` is the number of particles in it.

### Activated random walk

An active particle jumps to a uniformly chosen nearest neighbour at rate 1. When it is alone on its site, it also falls
asleep at rate `λ > 0`. A sleeping particle does not move, and it wakes when another particle arrives. A particle that
leaves `V` is removed. The driven chain adds an active particle, and the system has settled when every particle is asleep.

The *critical density* `ρ_c` is defined from finite boxes. Put independent Poisson(`r`) numbers of active particles on the
sites of `[−n, n]^d` and let the system settle. Count the jumps and sleep attempts at the origin. The number `ρ_c` is the
supremum of the `r` for which this count stays bounded in probability as `n` grows.

**Theorem 1.** Let `d ≥ 1` and `0 < λ < ∞`. Then `ρ_c` lies in `[0, 1]`. For every `n ≥ 1` the driven chain on `C_n` has
exactly one stationary law `π_n`. For every `δ > 0` there are `c > 0` and `n_0 ≥ 1` such that for all `n ≥ n_0`

    π_n( |N / n^d − ρ_c| > δ ) ≤ exp(−c n^d).

The constants `c` and `n_0` depend on `d`, `λ` and `δ`.

### The stochastic sandpile

A site with at least two particles *topples*: two of its particles jump, each to an independent uniformly chosen nearest
neighbour. A particle that leaves `V` is removed. The system has settled when no site holds two particles.

**Theorem 2.** Let `d ≥ 1`. There is a number `ρ` in `[0, 1]`, depending on `d` only, with the following properties. For
every `n ≥ 1` the driven chain on `C_n` has exactly one stationary law `π_n`. For every `δ > 0` there are `c > 0` and
`n_0 ≥ 1` such that for all `n ≥ n_0`

    π_n( |N / n^d − ρ| > δ ) ≤ exp(−c n^d).

The constants `c` and `n_0` depend on `d` and `δ`.

**It is not claimed that `ρ` is a critical density of the sandpile**, neither a fixation threshold nor any other. The text
calls such an identification a separate problem, and it is one here too. The identification in Theorem 1 does not carry
over.

## The main theorems in Lean

| Theorem | Statement in Lean | Proved by | File |
| --- | --- | --- | --- |
| 1 | `ArwThermodynamic.DensityTheoremAll` | `ArwThermodynamic.densityTheoremAll` | [`Thermodynamic/Main.lean`](Thermodynamic/Main.lean) |
| 2 | `ArwThermodynamic.Sandpile.SandpileDensityTheorem` | `ArwThermodynamic.Sandpile.sandpileDensityTheorem` | [`Thermodynamic/Sandpile/Main.lean`](Thermodynamic/Sandpile/Main.lean) |

The statement for activated random walk is in [`Thermodynamic/Statements.lean`](Thermodynamic/Statements.lean):

```lean
def DensityTheoremAll : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    (rhoC d lam : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ n : ℕ, 1 ≤ n → ∃! p, IsStationary d lam (cube d n) p) ∧
      ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
        ∀ p, IsStationary d lam (cube d n) p →
          ∑ x ∈ Finset.univ.filter (fun x => δ < |(occ x : ℝ) / (n : ℝ) ^ d - rhoC d lam|), p x
            ≤ Real.exp (-c * (n : ℝ) ^ d)
```

The statement for the sandpile is in
[`Thermodynamic/Sandpile/Statements.lean`](Thermodynamic/Sandpile/Statements.lean):

```lean
def SandpileDensityTheorem : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∃ ρ ∈ Set.Icc (0 : ℝ) 1,
    (∀ n : ℕ, 1 ≤ n → ∃! p : (cube d n → Bool) → ℝ, IsStationary p) ∧
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
      ∀ p : (cube d n → Bool) → ℝ, IsStationary p →
        ∑ x ∈ Finset.univ.filter (fun x => δ < |(occ x : ℝ) / (n : ℝ) ^ d - ρ|), p x
          ≤ Real.exp (-c * (n : ℝ) ^ d)
```

**How to read them.**

* A state `x` tells for every site whether it is occupied, and `occ x` is the number of occupied sites. `p x` is the
  probability of `x`, so the sum is the probability of a deviation larger than `δ`.
* `IsStationary` says that `p` is a probability law that one step of the driven chain does not change. Each of the two
  statement files has its own version, for its own model.
* `cube d n` is `C_n`, and `rhoC` is `ρ_c`. Both are defined in [`arw-density`](../arw-density), as is the driven chain of
  activated random walk. The driven chain of the sandpile is defined in the statement file.
* The definition of the sandpile topples one site at a time, in an order that is fixed but not specified.

`ArwThermodynamic.DensityTheorem` is Theorem 1 for `d ≥ 2` only. Other folders of this repository use it.

## All numbered results

| Text | Lean | Content |
| --- | --- | --- |
| Theorem 1.1, activated random walk | `densityTheoremAll` | Theorem 1, which also says that the constant is `ρ_c` |
| Theorem 1.1, the stochastic sandpile | `sandpileDensityTheorem` | Theorem 2 |

**The steps of the Lean proof.** Both proofs represent the system by a stack of random instructions at every site.

| Step | Activated random walk | Stochastic sandpile |
| --- | --- | --- |
| The density concentrates along one sequence of cubes | `FirstARWAll_proved` | `FirstSSM_proved` |
| It concentrates along all cubes, with the rate `exp(−c n^d)` | `ThermoARWAll_holds` | `ThermoSSM_holds` |
| The final law of the stacks is a law of the original model | `StatWired_holds` | `statInvariant_holds` |
| The constant is `ρ_c` | `RhoIdent_holds` | not claimed |
| There is only one stationary law | `driven_stationary` | `stationaryUnique_holds` |

* The first two steps are proved in [`arw-stacks`](../arw-stacks). In `d = 1` their estimates use other sizes of the cubes.
* In the third step, the law for activated random walk is that of the sleeping particles when one active particle starts at
  every site. For the sandpile it is a stationary law of the driven chain.
* The fourth step uses the theorem `density_conjecture_holds` of [`arw-density`](../arw-density), and `driven_stationary`
  is also proved there.

The steps of the Lean proof have not been compared one by one with those of the text.

## Scope

* The text states that some density `ρ` exists for both models, and calls its identification with a critical density a
  separate problem. The Lean theorem makes this identification for activated random walk only.
* For the sandpile, nothing identifies `ρ` with a critical density. In particular `ρ = ρ_c` is not claimed.
* `ρ_c` is defined from finite boxes. That it equals the fixation threshold of the system on `ℤ^d` in continuous time is
  **not formalized**.
* The text takes the cube `{1, …, n}^d`, a translate of `C_n`.
* Only cubes are treated, and no values of `c` and `n_0` are given.
* Nothing is said on either process in continuous time, and nothing for `λ = ∞`.
* What is checked is the two theorems above, and not every remark of the text. No person has checked the text.
* No claim of novelty is made.

**Relation to the literature.** For activated random walk the question is the density conjecture. The README of
[`arw-density`](../arw-density) gives its sources; see also the paper of L. Levine and V. Silvestri listed below.

Convergence in probability of the density on lattice cubes, for every `d ≥ 1` and every finite sleep rate, is also stated
by Y. Shmalo, *The density and hockey-stick limits for activated random walk on lattice cubes*,
[10.5281/zenodo.25160335](https://doi.org/10.5281/zenodo.25160335), Theorem 1. We have not checked that proof.

## Checking the proofs

* The theorems have no hypotheses beyond `d ≥ 1` and, for activated random walk, `λ > 0`.
* The library contains no `sorry`. Its theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
* [`ArwThermodynamicAudit/`](ArwThermodynamicAudit/README.md) restates the two theorems using only Mathlib. It adds the
  statement that `ρ_c > 0`. Its file `Challenge.lean` has three intentional `sorry`s, one for each statement to be proved.
* [leanprover/comparator](https://github.com/leanprover/comparator) checks that the library proves exactly these
  statements.
* The CI workflow builds this library and `arw-stacks`, checks the axioms and rejects warnings in both.

To run the comparator, which needs bubblewrap:

```bash
./scripts/run_comparators.sh
```

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get
lake build Thermodynamic ArwStacks
python3 -I scripts/check_axioms.py
```

Three folders of this repository are needed beside this one. [`arw-stacks`](../arw-stacks) requires
[`arw-density`](../arw-density), which requires [`arw-monotonicity`](../arw-monotonicity). The libraries also use
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

The required library `arw-monotonicity` gives three warnings: in `Sampling.lean` an unreferenced variable name, in
`Root.lean` a deprecated lemma name, and in `BeforeCone.lean` an unused simp argument.

## Repository layout

| Path | Content |
| --- | --- |
| `Thermodynamic/Statements.lean`, `Main.lean` | the statement and the theorem for activated random walk |
| `Thermodynamic/Sandpile/Statements.lean`, `Main.lean` | the same for the stochastic sandpile |
| `Thermodynamic/Root.lean`, `Thermodynamic/Sandpile/Root.lean` | the proofs that the steps give the theorems |
| `ArwThermodynamicAudit/` | the theorems restated using only Mathlib |
| `scripts/` | the checks that CI runs |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel. No person has read the argument, and no person has yet compared the
Lean statements with the literature.

## Authors and citation

The author of the formalization is Ahmed Bou-Rabee.

* The identification of the density with `ρ_c` is the theorem of [`arw-density`](../arw-density). Its README gives the
  credit for the conjecture and for the facts that the theorem uses.
* L. Levine and V. Silvestri, *Universality conjectures for activated random walk*, Probab. Surv. 21 (2024), 1-27,
  [arXiv:2306.01698](https://arxiv.org/abs/2306.01698).
* N. Forien, *A new proof of superadditivity and of the density conjecture for Activated Random Walks on the line*,
  [arXiv:2502.02579](https://arxiv.org/abs/2502.02579): the method of the monotonicity in the domain.
* L. Levine and F. Liang, *Exact sampling and fast mixing of activated random walk*, Electron. J. Probab. 29 (2024),
  [arXiv:2110.14008](https://arxiv.org/abs/2110.14008): the stationary law from one particle per site.
* The facts used from the libraries: see the READMEs of [`arw-density`](../arw-density) and
  [`arw-monotonicity`](../arw-monotonicity).

## License

Apache 2.0, see [`LICENSE`](LICENSE).
