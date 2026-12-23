# Activated random walk from a point source: the radial gap, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-excursions.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-excursions.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-excursions-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-excursions-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It formalizes the main theorem of this text:

> **AI-generated text, unverified.** *A logarithmic lower bound on the radial gap for activated random walk from a point
> source.* [PDF](../../supplementary/point-source/excursions.pdf),
> [source](../../supplementary/point-source/excursions.tex).

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder. What is checked is the theorem stated
below, and not every remark of the text (see [What this does not say](#what-this-does-not-say)).

**The model.** Activated random walk on `ℤ^d`, `d ≥ 2`. An active particle jumps to a uniformly chosen nearest
neighbour at rate 1. When it is alone on its site, it also falls asleep at rate `λ > 0`. A sleeping particle does not
move, and it wakes when another particle arrives. Here `n` active particles start at the origin.

## The theorem

Let `d ≥ 2` and `0 < λ < ∞`. Let `A` be the set of sites visited until every particle sleeps, `F` the set `A` together
with the finite components of its complement, `R = max_{x ∈ A} |x|`, `I(D) = min_{x ∉ D} |x|` and
`v(D) = (#D / ω_d)^{1/d}`, where `ω_d` is the volume of the unit ball. Put `r = (n / (ρ_c ω_d))^{1/d}`. For a unit
vector `u` let `a(u) > 0` solve `(1/d) Σ_i cosh(a(u) u_i) = 1 + λ`, let `b = 1/a`, let `b̄` be the average of `b` over
the unit sphere and `b_* = 1 / arcosh(1 + dλ)`.

There are `c > 0`, `C` and `n_0` such that for every `n ≥ n_0`, with probability at least `1 − exp(−c (log n)^3)`:

1. `R − I(A) ≥ R − I(F) ≥ (d−1) b_* log r − C log log r`;
2. `R − v(A) ≥ R − v(F) ≥ (d−1) b̄ log r − C log log r`;
3. the same two bounds hold with `R` in place of `r` on the right.

So the gap between the outer and the inner radius of the visited set is at least of order `log n`, also after all
holes are filled.

**The threshold.** `ρ_c` is `rhoC` of the library [`arw-density`](../arw-density). For `s ≥ 0` put independent
Poisson(`s`) numbers of active particles on the sites of the box `[−k, k]^d` and let the system settle; `ρ_c` is the
supremum of the `s` for which the number of instructions (jumps and sleep attempts) used at the origin is tight in `k`.
The text speaks of the fixation threshold for the system on `ℤ^d` in continuous time. **That the two numbers are equal
is read off the literature (L. T. Rolla, [arXiv:1906.05037](https://arxiv.org/abs/1906.05037), Theorem 2.7 with
Corollary 2.8, and Theorem 2.13) and is not formalized.**

**The randomness and the visited set.** Every site carries an independent sequence of instructions, each a sleep
attempt or a jump. `A` is the set of sites at which the odometer of this system is not zero. The process in continuous
time is not constructed.

## The statement in Lean

In [`ArwExcursions/Statements.lean`](ArwExcursions/Statements.lean), namespace `ArwExcursions`;
[`ArwExcursions.pointSourceGap_holds`](ArwExcursions/Main.lean) proves it:

```lean
theorem pointSourceGap_holds : PointSourceGapStatement
```

```lean
/-- The event of Theorem `main`, with `r` as in l.48. -/
def Good (C : ℝ) (n : ℕ) (ins : Site d → ℕ → Instr d) : Prop :=
  let A := visited d n ins
  let F := filled d A
  let r : ℝ := ((n : ℝ) / ((rhoC d lam : ℝ) * ballVol d)) ^ ((d : ℝ)⁻¹)
  let R := outRad d A
  A.Finite ∧ F.Finite ∧
  R - inRad d F ≤ R - inRad d A ∧ R - volRad d F ≤ R - volRad d A ∧
  (d - 1) * bStar d lam * Real.log r - C * Real.log (Real.log r) ≤ R - inRad d F ∧
  (d - 1) * bBar d lam * Real.log r - C * Real.log (Real.log r) ≤ R - volRad d F ∧
  (d - 1) * bStar d lam * Real.log R - C * Real.log (Real.log R) ≤ R - inRad d F ∧
  (d - 1) * bBar d lam * Real.log R - C * Real.log (Real.log R) ≤ R - volRad d F

/-- Theorem `main` (l.61-69). The bound is on the outer measure of the bad set, so no measurability is claimed
and none is needed. The first two conjuncts keep `r` from being read through a division by zero. -/
def PointSourceGapStatement : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
    ∃ c : ℝ, 0 < c ∧ ∃ (C : ℝ) (n0 : ℕ), ∀ n : ℕ, n0 ≤ n →
      instrMeasure d lam {ins | ¬ Good d lam C n ins}
        ≤ ENNReal.ofReal (Real.exp (-c * (Real.log n) ^ 3))
```

`visited`, `instrMeasure` and `ballVol` are in [`PointSource.lean`](PointSource.lean); `rhoC` and `odometer` are those
of [`arw-density`](../arw-density). The probability bound is on the outer measure of the set where `Good` fails.

## How the proof differs from the text

* The bound on the number of shell sites that are reached is proved another way (`ArwExcursions/Shell.lean`). The text
  bounds the chance of leaving the ball during a trial by an exponential martingale, stopped when the particle sleeps or
  crosses a level, and multiplies one factor for each trial. The Lean proof uses one potential: the exponential of `s`
  times the number of reached shell sites, times, while a trial is running, a function of the starting site and the
  present site of its particle. It is zero once a reached site leaves the ball, and its mean does not increase at any
  single instruction.
* The union over the radius `m` is bounded by comparison with `Σ m⁻²`, where the text groups the terms dyadically.
* For the inner radius the text compares volumes over a cap around a coordinate vector. The Lean proof counts lattice
  points of the same layer over the same cap.
* The unit cubes around the sites are taken half open, so that the cubes of a finite set of `N` sites have volume
  exactly `N`.
* That finitely many particles stabilize, which the text cites from Rolla's survey, is proved here
  (`ArwExcursions/Stabilizes.lean`), as is the form of least action which is used.

## What this does not say

* Nothing on the process in continuous time, and nothing on the equality of `rhoC` with its fixation threshold.
* No upper bound on the gap.
* The short proof of the logarithmic gap with a smaller constant, which opens the second section of the text, is not
  formalized on its own.
* That `b_*` is the maximum of `b` is neither stated nor used.
* The disproof of the order `√(log r)` in dimensions three and higher follows from item 1 and is not stated in Lean.
* No claim of novelty is made.

## Relation to the literature

* The question is entry 1 of [`CONJECTURES.md`](../../CONJECTURES.md): whether the gap has the same order as for
  internal DLA.
* The point source and the ball of volume `n/ρ_c` are studied by L. Levine and V. Silvestri,
  [arXiv:2306.01698](https://arxiv.org/abs/2306.01698).
* For internal DLA the upper bounds are of order `log r` in the plane and `√(log r)` above it: D. Jerison, L. Levine and
  S. Sheffield, [arXiv:1010.2483](https://arxiv.org/abs/1010.2483) and
  [arXiv:1012.3453](https://arxiv.org/abs/1012.3453); A. Asselah and A. Gaudillière,
  [arXiv:1011.4592](https://arxiv.org/abs/1011.4592). Lower bounds for internal DLA:
  [arXiv:1111.4233](https://arxiv.org/abs/1111.4233).

The bibliography of the text has the full list.

## Where to read

* `ArwExcursions/Statements.lean`: the definitions and the statements.
* `ArwExcursions/Root.lean`: the statements of the steps, and the proof that they give the theorem.
* `ArwExcursions/Shell.lean`: the probability estimate, few visits to the shell.
* `ArwExcursions/GeometryFill.lean`, `GeometryVolume.lean`, `GeometryInner.lean`: from few visits to the two radii.
* [`ArwExcursionsAudit/`](ArwExcursionsAudit/README.md): the theorem restated using only Mathlib.
  `./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
  library proves it.

The theorem has no hypotheses beyond `d ≥ 2` and `λ > 0`. It uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Libraries used

[`arw-density`](../arw-density), the folder beside this one, as a path requirement; it requires
[`arw-monotonicity`](../arw-monotonicity) in the same way. Mathlib at `065356127b1d`, and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## How this was made

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
No person has read the argument, and no person has yet compared the Lean statements with the literature.

## Credit

* L. T. Rolla, *Activated random walks on Z^d*, Probab. Surv. 17 (2020), 478-544,
  [arXiv:1906.05037](https://arxiv.org/abs/1906.05037): the site-wise representation, least action and abelianness,
  and `0 < ρ_c ≤ 1`.
* R. Dickman, L. T. Rolla and V. Sidoravicius, *Activated random walkers: facts, conjectures and challenges*,
  J. Stat. Phys. 138 (2010), 126-142, [arXiv:0910.2725](https://arxiv.org/abs/0910.2725): the sleep rule.
* L. Levine and V. Silvestri, *Universality conjectures for activated random walk*, Probab. Surv. 21 (2024), 1-27,
  [arXiv:2306.01698](https://arxiv.org/abs/2306.01698).
* The facts used from the libraries: see the READMEs of [`arw-density`](../arw-density) and
  [`arw-monotonicity`](../arw-monotonicity).

## Build

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`.

From this folder:

```bash
lake exe cache get
lake build
python3 -I scripts/check_axioms.py
```

Apart from the intentional `sorry`s of `ArwExcursionsAudit/Challenge.lean`, the files of this folder build without
warnings. The libraries it requires give three warnings, which are not changed here:
in `ArwMonotonicity/Sampling.lean` an unreferenced variable name, in `ArwMonotonicity/Root.lean` a deprecated lemma
name, and in `ArwMonotonicity/BeforeCone.lean` an unused simp argument.

## Licence

Apache 2.0, see `LICENSE`.
