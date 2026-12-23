# Extremal inputs for activated random walk on an interval, sleep rates at least 1/2, in Lean 4

**The answer formalized here is for sleep rates `λ ≥ 1/2`. For smaller rates nothing is formalized.**

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-extremal-interval.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-extremal-interval.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-extremal-interval-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-extremal-interval-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It formalizes part of this text:

> **AI-generated text, unverified.** *Extremal inputs for activated random walk on an interval.*
> [PDF](../../supplementary/stationary-state/extremal-interval.pdf),
> [source](../../supplementary/stationary-state/extremal-interval.tex).

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder. What is checked is the theorem stated
below, which is weaker than the theorem of the text (see [What this does not say](#what-this-does-not-say)).

**The model.** Activated random walk on the interval `{1, …, n}`. Every site has a stack of independent instructions:
sleep with probability `λ/(1+λ)`, and a jump to each of the two neighbours with probability `1/(2(1+λ))`. A site with
an active particle can use its next instruction. A sleep has an effect only on a particle which is alone, a sleeping
particle wakes when another one arrives, and a particle which leaves the interval is removed. An *input* puts finitely
many active particles on the sites. It may be chosen after looking at the stacks, and all inputs read the same stacks
from the top. A site is *visited* if it holds an active particle at some time, initial particles included.

**The question** ([CONJECTURES.md, item 2](../../CONJECTURES.md#2-extremal-inputs-on-an-interval)). Let `X_n` be the
least number of particles of an input which visits every site, and `Y_n` the greatest number of particles of an input
which visits neither endpoint. Do `X_n/n` and `Y_n/n` both converge to the stationary density `ρ` of activated random
walk?

## The theorem

Let `λ ≥ 1/2`. Then `X_n/n` and `Y_n/n` converge almost surely to numbers `x` and `y`, and `x < 1 = y`. So the answer is
no: the two limits are not both equal to `ρ`, whatever the value of `ρ`.

**Why `x < 1`** (this argument is valid for every `λ > 0`).

1. `X_(m+n)` of the stacks is at most `X_m` plus `X_n` of the stacks shifted by `m`, and the shift preserves their
   law. Hence `E X_(2k) ≤ k E X_2`, and so `x ≤ E X_2 / 2`.
2. On two sites one particle at each site visits both, so `X_2 ≤ 2` for all stacks.
3. Suppose that the instruction on top of the stack of the left site is a jump to the right. Put one particle on the
   left site and none on the right. The left site is visited at the start, and toppling it once brings the particle to
   the right site. So `X_2 ≤ 1`.
4. This happens with probability `1/(2(1+λ))`, so `E X_2 ≤ 2 − 1/(2(1+λ))`.
5. Hence `x ≤ 1 − 1/(4(1+λ)) < 1`. At `λ = 1/2` the bound is `5/6`.

The text proves `x < 1` differently: it bounds `x` by an explicit constant `C/D`, obtained from a covering procedure.
**That bound is not formalized.**

**Why `y = 1`.** This follows the text. Two sweeps across the interval, one from each end, choose for every site the
number of instructions that it uses and whether a particle stays there. From these numbers one reads off an input for
which no legal run visits an endpoint, and `n` minus its number of particles is `o(n)` in mean. The sweeps are controlled
by a random walk whose drift is nonnegative when `λ ≥ 1/2`.

## The statement in Lean

`AnswerNoAtRateHalf` in [`ExtremalInterval/Statements.lean`](ExtremalInterval/Statements.lean), namespace
`ArwExtremal`; [`ArwExtremal.answerNoAtRateHalf_holds`](ExtremalInterval/Main.lean) proves it.

```lean
def IsLimits (lam x y : ℝ) : Prop :=
  (∀ᵐ I ∂instrMeasure lam, Tendsto (fun n : ℕ => (Xn n I : ℝ) / n) atTop (𝓝 x)) ∧
  (∀ᵐ I ∂instrMeasure lam, Tendsto (fun n : ℕ => (Yn n I : ℝ) / n) atTop (𝓝 y))

def AnswerNoAtRateHalf : Prop :=
  ∀ lam : ℝ, 1 / 2 ≤ lam → ∃ x y : ℝ, IsLimits lam x y ∧ x < 1 ∧ y = 1 ∧
    ¬ (x = rho lam ∧ y = rho lam)
```

The interval `{1, …, n}` is `cube 1 n` in Lean, with coordinates `0, …, n − 1`. The stacks, the legal runs and the
density `rhoC` are those of [`arw-density`](../arw-density); `rho` is `rhoC` in dimension one. The text defines `ρ`
through the chain which adds particles at random sites; the last clause of the statement holds for any real number in
the place of `rho lam`, because `x < y`.

`Visits V I z x` says that some legal run from the input `z` puts an active particle at `x`; the empty run counts.
`Xn` is the infimum of a set which is never empty. `Yn` is the supremum of a set which contains `0` and is almost surely
bounded.

## How the proof differs from the text

* `x < 1` is proved by the two-site argument above, not by the bound `x ≤ C/D`.
* The sweeps count instructions where the text counts jumps.
* The two limits exist by the subadditive ergodic theorem on blocks, as in the text.

## What this does not say

* Nothing for `λ < 1/2`.
* The bound `x ≤ C/D` is not formalized. The Lean bound `x ≤ 1 − 1/(4(1+λ))` is much weaker.
* `x > 0` is not formalized.
* No comparison of `x` with `ρ` is formalized.
* The text also states convergence in `L¹`; the Lean statement has almost sure convergence only.
* Nothing on other boundary conditions, on higher dimensions or on the process in continuous time.
* No person has checked the text, and it has had no separate referee report.
* No claim of novelty is made.

## Relation to the literature

The question was recorded by Ahmed Bou-Rabee on 13 February 2025, together with the two gluing inequalities. The density
conjecture on the line was proved by C. Hoffman, T. Johnson and M. Junge
([arXiv:2406.01731](https://arxiv.org/abs/2406.01731)); the present statement does not use it. The present statement is
about an input chosen after the stacks, while their bounds are for an input fixed in advance. No person has compared the
Lean statement with the literature.

## Where to read

* `ExtremalInterval/Statements.lean`: the definitions and the statement.
* `ExtremalInterval/Pieces.lean`: the statements of the steps.
* `ExtremalInterval/Root.lean`: the proof that the steps give the theorem.
* `ExtremalInterval/TwoSite.lean` and `ExtremalInterval/XValue.lean`: the bound `x < 1`.
* [`ArwExtremalIntervalAudit/`](ArwExtremalIntervalAudit/README.md): the theorem restated using only Mathlib.
  `./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
  library proves it.

The theorem has no hypotheses beyond `λ ≥ 1/2`. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Libraries used

[`arw-excursions`](../arw-excursions), the folder beside this one, as a path requirement (termination of the run and the
least action principle); it requires [`arw-density`](../arw-density), which requires
[`arw-monotonicity`](../arw-monotonicity), in the same way. Mathlib at `065356127b1d`, and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79` (the subadditive ergodic theorem and zero-one laws).

## How this was made

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
No person has read the argument, and no person has yet compared the Lean statements with the literature.

## Credit

* L. T. Rolla and V. Sidoravicius, *Absorbing-state phase transition for driven-dissipative stochastic dynamics on Z*,
  Invent. Math. 188 (2012), [arXiv:0908.1152](https://arxiv.org/abs/0908.1152): the abelian property and least action.
* C. Hoffman, T. Johnson and M. Junge, [arXiv:2406.01731](https://arxiv.org/abs/2406.01731), Lemma 2.3: the comparison
  behind the quota inequality.
* The facts used from the libraries: see the READMEs of [`arw-excursions`](../arw-excursions) and
  [`arw-density`](../arw-density).

## Build

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`.

From this folder:

```bash
lake exe cache get
lake build ExtremalInterval
python3 -I scripts/check_axioms.py
```

## Licence

Apache 2.0, see `LICENSE`.
