# Extremal inputs for activated random walk on an interval, sleep rates at least 1/2, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-extremal-interval.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-extremal-interval.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-extremal-interval-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-extremal-interval-comparator.yml)

A formalization in Lean 4 with Mathlib of part of this text:

> **AI-generated text, unverified.** *Extremal inputs for activated random walk on an interval.*
> [PDF](../../supplementary/stationary-state/extremal-interval.pdf),
> [source](../../supplementary/stationary-state/extremal-interval.tex).

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Activated random walk is a system of particles that jump at random and fall asleep when they are alone. Fix all its
randomness first, and then choose where the particles start on an interval of `n` sites. How few particles can visit every
site, and how many can avoid both endpoints? Ahmed Bou-Rabee asked whether both numbers, divided by `n`, converge to the
same limit, the stationary density of the model.

The answer is no. **It is formalized here for sleep rates `λ ≥ 1/2`. For smaller rates nothing is formalized.** For
`λ ≥ 1/2` the second limit is 1 and the first is smaller than 1. Nothing is assumed. The Lean theorem is weaker than the
theorem of the text, as explained under [Scope](#scope).

## The theorem

**The model.** The sites are `{1, …, n}`. Every site has a stack of independent random instructions. An instruction is
*sleep* with probability `λ/(1+λ)`, and a jump to each of the two neighbours with probability `1/(2(1+λ))`. A site with an
active particle can use its next instruction. A sleep has an effect only on a particle that is alone. A sleeping particle
wakes when another one arrives, and a particle that leaves the interval is removed.

**Inputs.** An *input* puts finitely many active particles on the sites. It may be chosen after looking at the stacks, and
all inputs read the same stacks from the top. A site is *visited* if it holds an active particle at some time. Particles
that are there at the start count.

**The question** ([CONJECTURES.md, item 2](../../CONJECTURES.md#2-extremal-inputs-on-an-interval-answered-no)). Let `X_n` be the least
number of particles of an input that visits every site. Let `Y_n` be the greatest number of particles of an input that
visits neither endpoint. Do `X_n/n` and `Y_n/n` both converge to the stationary density `ρ` of activated random walk?

**Theorem.** Let `λ ≥ 1/2`. Then `X_n/n` and `Y_n/n` converge almost surely to numbers `x` and `y`, and `x < 1 = y`.

So the two limits are not both equal to `ρ`, whatever the value of `ρ`.

**Why `x < 1`.** Look at two neighbouring sites.

* One particle on each site visits both, so `X_2 ≤ 2`.
* Suppose that the first instruction of the left site is a jump to the right. Then a single particle on the left site
  visits both sites, and `X_2 ≤ 1`. This has probability `1/(2(1+λ))`.
* Hence `E X_2 ≤ 2 − 1/(2(1+λ))`.
* Cut a long interval into pairs of sites. Inputs for the pairs together visit every site, so `x ≤ E X_2 / 2`.

This gives `x ≤ 1 − 1/(4(1+λ)) < 1`. At `λ = 1/2` the bound is `5/6`. The argument is valid for every `λ > 0`.

**Why `y = 1`.** Two sweeps across the interval, one from each end, choose the number of instructions that each site uses.
They also choose whether a particle stays there. From these numbers one reads off an input that never visits an endpoint,
and `n` minus its number of particles is `o(n)` in mean. The sweeps are controlled by a random walk whose drift is
nonnegative when `λ ≥ 1/2`. This is the only place that needs `λ ≥ 1/2`.

## The main theorems in Lean

| Statement in Lean | Proved by | File |
| --- | --- | --- |
| `AnswerNoAtRateHalf` | `ArwExtremal.answerNoAtRateHalf_holds` | [`ExtremalInterval/Main.lean`](ExtremalInterval/Main.lean) |

The statement is defined in [`ExtremalInterval/Statements.lean`](ExtremalInterval/Statements.lean), in the namespace
`ArwExtremal`:

```lean
def IsLimits (lam x y : ℝ) : Prop :=
  (∀ᵐ I ∂instrMeasure lam, Tendsto (fun n : ℕ => (Xn n I : ℝ) / n) atTop (𝓝 x)) ∧
  (∀ᵐ I ∂instrMeasure lam, Tendsto (fun n : ℕ => (Yn n I : ℝ) / n) atTop (𝓝 y))
```

```lean
def AnswerNoAtRateHalf : Prop :=
  ∀ lam : ℝ, 1 / 2 ≤ lam → ∃ x y : ℝ, IsLimits lam x y ∧ x < 1 ∧ y = 1 ∧
    ¬ (x = rho lam ∧ y = rho lam)
```

**How to read it.** `I` is the collection of all stacks, and `instrMeasure lam` is its law. `Xn n I` and `Yn n I` are `X_n`
and `Y_n`, and `rho lam` is `ρ`.

* The interval `{1, …, n}` has the coordinates `0, …, n − 1` in Lean.
* `Visits V I z x` says that some legal run from the input `z` puts an active particle at `x`. The run with no steps counts,
  so particles at the start count as visits.
* `Xn` is the infimum of a set that is never empty, because one particle on every site visits every site.
* `Yn` is the supremum of a set that contains `0` and is almost surely bounded.

## All numbered results

| Text | Lean | Content |
| --- | --- | --- |
| Theorem 1.1, the limits | `answerNoAtRateHalf_holds` | almost sure convergence, for `λ ≥ 1/2` |
| Theorem 1.1, `y = 1` | `answerNoAtRateHalf_holds` | for `λ ≥ 1/2`, as in the text |

The other parts of Theorem 1.1 are listed under [Scope](#scope). The bounds of the text on `x`, `y` and `ρ`, Propositions
3.3, 4.1 and 5.1, are not formalized.

**Where the proof differs from the text.**

* `x < 1` is proved by the argument on two sites above. The text bounds `x` by an explicit constant `C/D`, which comes from
  a covering procedure.
* The sweeps count instructions where the text counts jumps.
* The two limits exist by the subadditive ergodic theorem, as in the text.

## Scope

The text states `0 < x < ρ < y ≤ 1` for every finite `λ > 0`. It adds that `y = 1` for `λ ≥ 1/2` and `y < 1` for
`λ < 1/7`. The Lean theorem says less.

* It says nothing for `λ < 1/2`.
* The bound `x ≤ C/D` is not formalized. The Lean bound `x ≤ 1 − 1/(4(1+λ))` is much weaker.
* `x > 0` is not formalized.
* No comparison of `x` with `ρ` is formalized.
* The text also states convergence in `L¹`. The Lean statement has almost sure convergence only.
* Nothing is said on other boundary conditions, on higher dimensions or on the process in continuous time.

Two more points:

* The text defines `ρ` through the chain that adds particles at random sites. In Lean, `rho` is the critical density `rhoC`
  of [`arw-density`](../arw-density) in dimension one, which is defined from finite boxes. The two agree: the theorem
  `density_of_stationary` of that folder says that the mean densities of the stationary laws of the chain tend to `rhoC`.
  The last clause of the statement holds for any real number in the place of `ρ`, because `x < y`.
* No person has checked the text, and it has had no separate referee report. No claim of novelty is made.

**Relation to the literature.** The question was recorded by Ahmed Bou-Rabee on 13 February 2025, together with two
inequalities that compare an interval with its two parts. The density conjecture on the line was proved by C. Hoffman,
T. Johnson and M. Junge ([arXiv:2406.01731](https://arxiv.org/abs/2406.01731)), and the theorem here does not use it. Their
bounds are for an input fixed in advance, while here the input is chosen after the stacks.

## Checking the proofs

* The theorem has no hypotheses beyond `λ ≥ 1/2`.
* The library contains no `sorry`. Its theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
* [`ArwExtremalIntervalAudit/`](ArwExtremalIntervalAudit/README.md) restates the theorem using only Mathlib. It adds two
  statements that show that the definitions are not empty: the law of the stacks is a probability measure, and some input
  visits every site. Its file `Challenge.lean` has three intentional `sorry`s, one for each statement to be proved.
* [leanprover/comparator](https://github.com/leanprover/comparator) checks that the library proves exactly these
  statements.
* The CI workflow builds the library, checks the axioms of every theorem and rejects warnings in this library.

To run the comparator, which needs bubblewrap:

```bash
./scripts/run_comparators.sh
```

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get
lake build ExtremalInterval
python3 -I scripts/check_axioms.py
```

Three folders of this repository are needed beside this one. [`arw-excursions`](../arw-excursions) gives the termination of
the run and the least action principle. It requires [`arw-density`](../arw-density), which requires
[`arw-monotonicity`](../arw-monotonicity). The subadditive ergodic theorem and zero-one laws come from
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## Repository layout

| Path | Content |
| --- | --- |
| `ExtremalInterval/Statements.lean` | the definitions and the statement |
| `ExtremalInterval/Main.lean` | the theorem |
| `ExtremalInterval/Pieces.lean` | the statements of the steps |
| `ExtremalInterval/Root.lean` | the proof that the steps give the theorem |
| `ExtremalInterval/TwoSite.lean`, `XValue.lean` | the bound `x < 1` |
| `ArwExtremalIntervalAudit/` | the theorem restated using only Mathlib |
| `scripts/` | the checks that CI runs |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel. No person has read the argument, and no person has yet compared the
Lean statements with the literature.

## Authors and citation

The author of the formalization is Ahmed Bou-Rabee.

* L. T. Rolla and V. Sidoravicius, *Absorbing-state phase transition for driven-dissipative stochastic dynamics on Z*,
  Invent. Math. 188 (2012), [arXiv:0908.1152](https://arxiv.org/abs/0908.1152): the abelian property and least action.
* C. Hoffman, T. Johnson and M. Junge, [arXiv:2406.01731](https://arxiv.org/abs/2406.01731), Lemma 2.3: the comparison
  behind the inequality that bounds the number of instructions used at each site.
* The facts used from the libraries: see the READMEs of [`arw-excursions`](../arw-excursions) and
  [`arw-density`](../arw-density).

## License

Apache 2.0, see [`LICENSE`](LICENSE).
