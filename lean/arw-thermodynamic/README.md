# Density theorems for activated random walk and the stochastic sandpile on cubes, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-thermodynamic.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-thermodynamic.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-thermodynamic-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-thermodynamic-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It formalizes the main theorem of this text in every
`d ≥ 1`, for activated random walk and for the stochastic sandpile:

> **AI-generated text, unverified.** *A limiting density and exponential concentration for the driven stochastic
> sandpile.* [PDF](../../results/01-density-conjecture/thermodynamic.pdf),
> [source](../../results/01-density-conjecture/thermodynamic.tex).

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder. What is checked is the two theorems stated
below, and not every remark of the text (see [What neither theorem says](#what-neither-theorem-says)).

## Activated random walk

**The model.** Activated random walk on a finite set `V ⊂ ℤ^d`. An active particle jumps to a uniformly chosen nearest
neighbour at rate 1. When it is alone on its site, it also falls asleep at rate `λ > 0`. A sleeping particle does not
move, and it wakes when another particle arrives. A particle which leaves `V` is removed. One step of the
*driven chain* adds an active particle at a uniformly chosen site of `V` and lets the system settle; a state records
which sites hold a sleeper.

### The theorem

Let `d ≥ 1` and `0 < λ < ∞`, let `C_n = {0, …, n−1}^d`, let `N` be the number of particles, and let `ρ_c` be the
fixation threshold `rhoC` of [`arw-density`](../arw-density#the-critical-density), which is defined from finite boxes.
Then `ρ_c` lies in `[0, 1]`, and for every `n ≥ 1` the driven chain on `C_n` has exactly one stationary law `π_n`. For
every `δ > 0` there are `c > 0` and `n_0 ≥ 1` such that for all `n ≥ n_0`

    π_n( |N / n^d − ρ_c| > δ ) ≤ exp(−c n^d).

The constants depend on `d`, `λ` and `δ`. The text takes the cube `{1, …, n}^d`, a translate of `C_n`.

**The density is `ρ_c`.** The text proves that some density `ρ` exists and calls its identification with a critical
density a separate problem. Here `ρ = ρ_c`: the identification uses the theorem `density_conjecture_holds` of
[`arw-density`](../arw-density).

### The statement in Lean

`DensityTheoremAll` in [`Thermodynamic/Statements.lean`](Thermodynamic/Statements.lean), namespace `ArwThermodynamic`;
[`ArwThermodynamic.densityTheoremAll`](Thermodynamic/Main.lean) proves it.

```lean
def IsStationary (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (p : (V → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ driven d lam V p = p

def DensityTheoremAll : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    (rhoC d lam : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ n : ℕ, 1 ≤ n → ∃! p, IsStationary d lam (cube d n) p) ∧
      ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
        ∀ p, IsStationary d lam (cube d n) p →
          ∑ x ∈ Finset.univ.filter (fun x => δ < |(occ x : ℝ) / (n : ℝ) ^ d - rhoC d lam|), p x
            ≤ Real.exp (-c * (n : ℝ) ^ d)
```

`driven`, `cube`, `occ` and `rhoC` are those of [`arw-density`](../arw-density). `DensityTheorem` and `densityTheorem` are
the same statement for `d ≥ 2`; other folders use them.

### The steps of the Lean proof

1. The density concentrates along one sequence of cubes (`FirstARWAll_proved` in [`arw-stacks`](../arw-stacks)).
2. From that sequence to all cubes, with the rate `exp(−c n^d)` (`ThermoARWAll_holds` in `arw-stacks`).
3. The terminal law of the representation by stacks is the law `π_V` of the sleeping particles when one active particle
   starts at every site of `V` (`StatWired_holds`).
4. The number to which the density concentrates is `ρ_c` (`RhoIdent_holds`, from `density_conjecture_holds`).
5. `π_V` is the only stationary law of the driven chain (`driven_stationary` of `arw-density`).

In `d = 1` the estimates of steps 1 and 2 use other sizes of the cubes; the steps are the same.

The steps of the Lean proof have not been compared one by one with those of the text.

## The stochastic sandpile

**The model.** The stochastic sandpile on a finite set `V ⊂ ℤ^d`. A site with at least two particles topples: two of
its particles jump, each to an independent uniformly chosen nearest neighbour, and a particle which leaves `V` is
removed. A configuration is stable if no site holds two particles. One step of the *driven chain* adds a particle at a
uniformly chosen site of `V` and topples until the configuration is stable.

### The theorem

Let `d ≥ 1`. There is a number `ρ` in `[0, 1]`, depending on `d` only, such that for every `n ≥ 1` the driven chain on
`C_n` has exactly one stationary law `π_n`, and for every `δ > 0` there are `c > 0` and `n_0 ≥ 1` such that for all
`n ≥ n_0`

    π_n( |N / n^d − ρ| > δ ) ≤ exp(−c n^d).

The constants `c` and `n_0` depend on `d` and `δ`.

**It is not claimed that `ρ = ρ_c`.** The number `ρ` is not identified with a critical density of the sandpile, neither
with a fixation threshold nor with any other. The text calls such an identification a separate problem, and it is one
here too. What is proved for activated random walk above does not carry over.

### The statement in Lean

`SandpileDensityTheorem` in [`Thermodynamic/Sandpile/Statements.lean`](Thermodynamic/Sandpile/Statements.lean),
namespace `ArwThermodynamic.Sandpile`;
[`ArwThermodynamic.Sandpile.sandpileDensityTheorem`](Thermodynamic/Sandpile/Main.lean) proves it.

```lean
def SandpileDensityTheorem : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∃ ρ ∈ Set.Icc (0 : ℝ) 1,
    (∀ n : ℕ, 1 ≤ n → ∃! p : (cube d n → Bool) → ℝ, IsStationary p) ∧
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
      ∀ p : (cube d n → Bool) → ℝ, IsStationary p →
        ∑ x ∈ Finset.univ.filter (fun x => δ < |(occ x : ℝ) / (n : ℝ) ^ d - ρ|), p x
          ≤ Real.exp (-c * (n : ℝ) ^ d)
```

`IsStationary` and the driven chain of the sandpile are defined in the same file: `step` topples one unstable site,
`ends m y` is the probability that toppling from `m` ends with the occupied sites `y`, and `driven` adds one particle at
a uniform site.

### The steps of the Lean proof

1. The density concentrates along one sequence of cubes (`FirstSSM_proved` in [`arw-stacks`](../arw-stacks)).
2. From that sequence to all cubes, with the rate `exp(−c n^d)` (`ThermoSSM_holds` in `arw-stacks`).
3. The terminal law of the representation by stacks is a stationary law of the driven chain (`statInvariant_holds`).
4. The driven chain has at most one stationary law (`stationaryUnique_holds`).

In `d = 1` the estimates of steps 1 and 2 use other sizes of the cubes; the steps are the same.

The steps of the Lean proof have not been compared one by one with those of the text.

## What neither theorem says

* For the sandpile, nothing identifies `ρ` with a critical density; in particular `ρ = ρ_c` is not claimed.
* Cubes only, and no values of `c` and `n_0`.
* Nothing on either process in continuous time, and nothing for `λ = ∞`. `ρ_c` is defined from finite boxes.
* No person has checked the text.
* No claim of novelty is made.

## Relation to the literature

For activated random walk the question is the density conjecture; see [Credit](../arw-density#credit) in the README of
`arw-density`, and L. Levine and V. Silvestri, *Universality conjectures for activated random walk*, Probab. Surv. 21
(2024), 1-27, [arXiv:2306.01698](https://arxiv.org/abs/2306.01698). Convergence in probability of the density on lattice
cubes, for every `d ≥ 1` and every finite sleep rate, is also stated by Y. Shmalo, *The density and hockey-stick limits
for activated random walk on lattice cubes*, [10.5281/zenodo.25160335](https://doi.org/10.5281/zenodo.25160335),
Theorem 1. We have not checked that proof. No person has compared the Lean statement with the literature.

## Where to read

* `Thermodynamic/Statements.lean` and `Thermodynamic/Sandpile/Statements.lean`: the two statements.
* `Thermodynamic/Root.lean` and `Thermodynamic/Sandpile/Root.lean`: the proofs that the steps 3 and 4 give the
  theorems.
* [`arw-stacks`](../arw-stacks): the representation by stacks of instructions and the lemmas on it.
* [`ArwThermodynamicAudit/`](ArwThermodynamicAudit/README.md): the theorems restated using only Mathlib.
  `./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
  library proves them.

The theorems have no hypotheses beyond `d ≥ 1` and, for activated random walk, `λ > 0`. They use only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Libraries used

[`arw-stacks`](../arw-stacks), the folder beside this one, as a path requirement; it requires
[`arw-density`](../arw-density), which requires [`arw-monotonicity`](../arw-monotonicity), in the same way. Mathlib at
`065356127b1d`, and [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## How this was made

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
No person has read the argument, and no person has yet compared the Lean statements with the literature.

## Credit

* The identification of the density with `ρ_c` is the theorem of [`arw-density`](../arw-density); the credit for the
  conjecture and for the facts which that theorem uses is given in its [README](../arw-density#credit).
* N. Forien, *A new proof of superadditivity and of the density conjecture for Activated Random Walks on the line*,
  [arXiv:2502.02579](https://arxiv.org/abs/2502.02579): the method of the monotonicity in the domain.
* L. Levine and F. Liang, *Exact sampling and fast mixing of activated random walk*, Electron. J. Probab. 29 (2024),
  [arXiv:2110.14008](https://arxiv.org/abs/2110.14008): the stationary law from one particle per site.
* The facts used from the libraries: see the READMEs of [`arw-density`](../arw-density) and
  [`arw-monotonicity`](../arw-monotonicity).

## Build

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`.

From this folder:

```bash
lake exe cache get
lake build Thermodynamic ArwStacks
python3 -I scripts/check_axioms.py
```

Apart from the intentional `sorry`s of `ArwThermodynamicAudit/Challenge.lean`, the files of this folder and of
`arw-stacks` build without warnings. The other libraries give three warnings, which are not changed here:
in `ArwMonotonicity/Sampling.lean` an unreferenced variable name, in `ArwMonotonicity/Root.lean` a deprecated lemma
name, and in `ArwMonotonicity/BeforeCone.lean` an unused simp argument.

## Licence

Apache 2.0, see `LICENSE`.
