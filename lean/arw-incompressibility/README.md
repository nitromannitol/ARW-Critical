# Incompressibility of activated random walk, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It formalizes the main theorem of this text:

> **AI-generated text, unverified.** *Incompressibility of stationary activated random walk.*
> [PDF](../../results/05-incompressibility/incompressibility.pdf),
> [source](../../results/05-incompressibility/incompressibility.tex).

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder. What is checked is the theorem stated
below, and not every remark of the text (see [What this does not say](#what-this-does-not-say)).

**The model.** Activated random walk on `ℤ^d`, `d ≥ 2`. An active particle jumps to a uniformly chosen nearest
neighbour at rate 1. When it is alone on its site, it also falls asleep at rate `λ > 0`. A sleeping particle does not
move, and it wakes when another particle arrives. On a finite set `U` a particle which leaves `U` is removed. `π_U` is
the law of the set of sleeping particles when one active particle starts at every site of `U` and the system settles.

## The theorem

Let `d ≥ 2` and `0 < λ < ∞`. As `U` increases, `π_U` has a limit `π` on `{0,1}^{ℤ^d}`: a translation invariant
probability law under which every event on finitely many sites has the limit of its probabilities under `π_U`. Let
`ρ = π(the origin is occupied)`, let `B_L = {1, …, L}^d` and let `N_L` be the number of particles in `B_L`.

For every `δ > 0` there are `c > 0` and `L_0 ≥ 1` such that:

1. for every `L ≥ 1`, `π(N_L ≥ (ρ + δ) L^d) ≤ exp(−c L^d)`, and the same under `π_U` for every finite `U ⊇ B_L`;
2. for every `L ≥ L_0`, `π(N_L ≤ (ρ − δ) L^d) ≤ exp(−c L^d)`, and the same under `π_U` for every finite `U ⊇ B_L`.

The constants depend on `d`, `λ` and `δ`, and not on `L` or `U`.

## The statement in Lean

`Incompressibility` in [`Incompressibility/Statements.lean`](Incompressibility/Statements.lean), namespace
`ArwIncompressibility`; [`ArwIncompressibility.incompressibility_holds`](Incompressibility/Main.lean) proves it,
together with four statements which its proof passes through.

```lean
def Incompressibility : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    (∃ μ : Measure (Site d → Bool), IsWiredLimit d lam μ) ∧
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → ∀ δ : ℝ, 0 < δ →
      ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℕ, 1 ≤ L0 ∧
        (∀ L : ℕ, 1 ≤ L →
          μ.real (upperEv d L (dens d μ + δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d)) ∧
          ∀ U : Finset (Site d), pcube d L ⊆ U →
            wiredPr lam U (upperEv d L (dens d μ + δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d))) ∧
        (∀ L : ℕ, L0 ≤ L →
          μ.real (lowerEv d L (dens d μ - δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d)) ∧
          ∀ U : Finset (Site d), pcube d L ⊆ U →
            wiredPr lam U (lowerEv d L (dens d μ - δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d)))
```

`wired d lam U` (the law `π_U`) is that of [`arw-monotonicity`](../arw-monotonicity); `IsWiredLimit` and `dens` are
those of [`arw-density`](../arw-density).

## How the proof differs from the text

* The text proves that `r^-2 max |G(η − ρ)|` tends to `0` in probability, where `G` is the Green function of the cube
  of side `r`, by reflection, compactness and a harmonic limit. The Lean proof shows that `r^-2` times the average of
  `|G(η − ρ)|` tends to `0` in mean, by expanding in the product sines of the cube. The average is what the next step
  uses here.
* The upper bound on cubes of polynomial size, with the net of potentials and the detection of a net element, is not
  proved for this theorem alone: it follows from a more general lemma, proved in [`arw-stacks`](../arw-stacks).
* Where the text uses convergence which is uniform over translates, the Lean proof uses one inequality: every copy in
  the concentric half contains a fixed box around its corner, and for an increasing event the wired law there is
  smaller.

## What this does not say

* `π_U` is here the law from one active particle at every site. That it is the stationary law of the wired chain, as the
  text describes it, is not part of the statement. The folder [`arw-density`](../arw-density) proves that it is the only
  stationary law of the chain which adds at a uniformly random site (`driven_stationary`).
* Nothing on the process in continuous time.
* No values of `c` and `L_0`, and nothing on the variance of the number of particles.
* The lower bounds are stated for `L ≥ L_0` only.
* Nothing in dimension one or for `λ = ∞`.
* No person has checked the text, and it has had no separate referee report.
* No claim of novelty is made.

## Relation to the literature

The incompressibility conjecture is in Section 4 of L. Levine and V. Silvestri, *Universality conjectures for activated
random walk*, Probab. Surv. 21 (2024), 1-27, [arXiv:2306.01698](https://arxiv.org/abs/2306.01698). The text says which
part of it the upper bounds give. No person has compared the Lean statement with the conjecture.

## Where to read

* `Incompressibility/Statements.lean`: the definitions and the statements.
* `Incompressibility/Pieces.lean`: the statements of the steps.
* `Incompressibility/Root.lean`: the proof that the steps give the theorem.
* [`arw-stacks`](../arw-stacks): the representation by stacks of instructions and the lemmas on it.
* [`ArwIncompressibilityAudit/`](ArwIncompressibilityAudit/README.md): the theorem restated using only Mathlib.
  `./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
  library proves it.

The theorem has no hypotheses beyond `d ≥ 2` and `λ > 0`. It uses only the axioms `propext`, `Classical.choice` and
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

* N. Forien, *A new proof of superadditivity and of the density conjecture for Activated Random Walks on the line*,
  [arXiv:2502.02579](https://arxiv.org/abs/2502.02579): the method of the monotonicity in the domain.
* L. Levine and F. Liang, *Exact sampling and fast mixing of activated random walk*, Electron. J. Probab. 29 (2024),
  [arXiv:2110.14008](https://arxiv.org/abs/2110.14008): the stationary law from one particle per site.
* L. Levine and V. Silvestri, [arXiv:2306.01698](https://arxiv.org/abs/2306.01698): the question.
* The facts used from the libraries: see the READMEs of [`arw-density`](../arw-density) and
  [`arw-monotonicity`](../arw-monotonicity).

## Build

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`.

From this folder:

```bash
lake exe cache get
lake build Incompressibility ArwStacks
python3 -I scripts/check_axioms.py
```

Apart from the intentional `sorry`s of `ArwIncompressibilityAudit/Challenge.lean`, the files of this folder and of
`arw-stacks` build without warnings; the lake file of `arw-stacks` switches off the linter for unused section variables.
The other libraries give three warnings, which are not changed here:
in `ArwMonotonicity/Sampling.lean` an unreferenced variable name, in `ArwMonotonicity/Root.lean` a deprecated lemma
name, and in `ArwMonotonicity/BeforeCone.lean` an unused simp argument.

## Licence

Apache 2.0, see `LICENSE`.
