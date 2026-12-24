# Long-range activated random walk: a survival threshold below one, and the critical density of a branching process (Lean 4)

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-longrange.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-longrange.yml)
[![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-longrange-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-longrange-comparator.yml)

> **AI-generated text, unverified.** *Long-range seeded activated random walk: a survival threshold
> below one.* [PDF](../../supplementary/seeded-arw/below-one.pdf),
> [source](../../supplementary/seeded-arw/below-one.tex),
> [check file](../../supplementary/seeded-arw/below-one-check.md). Produced with AI agents run by
> A. Bou-Rabee. Version of 24 December 2026.

> **AI-generated text, unverified.** *Seeded activated random walk with power-law steps as the
> exponent tends to zero.* [PDF](../../results/11-long-range/longrange.pdf),
> [source](../../results/11-long-range/longrange.tex).

AI models wrote the two texts, and no person has verified their proofs. AI agents directed by Ahmed
Bou-Rabee wrote the Lean statements and proofs, and the Lean kernel checks every proof in this
folder. The Lean code is by Ahmed Bou-Rabee.

There are two theorems. One follows the text `below-one` and is about the survival threshold. The
other is taken from the second text and is about a branching process only.

## What is proved

### A survival threshold below one

```lean
def BelowOneStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
    rhoStar d lam α < 1 ∧ ∃ r ∈ Set.Ico (0 : ℝ) 1, 0 < theta d lam α r

theorem BelowOne_holds : BelowOneStatement
```

The statement is in `LongRange/Statements.lean`, the theorem in `LongRange/ShortClose.lean`.

In words: take activated random walk on `Z^d` with sleep rate `lam`, whose jumps have law
proportional to `|y|^(-d-α)`. Start with one active particle at the origin and, at every other site,
one sleeping particle with probability `r`, independently. Let `theta d lam α r` be the probability
that infinitely many sites ever hold an active particle, and `rhoStar d lam α` the infimum of the `r`
at which it is positive. For every `d ≥ 1` and `lam > 0` there is `α₀ > 0` such that for every `α` in
`(0, α₀]` one has `rhoStar < 1`, with survival at some density below one.

### The critical density of the branching process

The process is the truncated-history branching process of `longrange.tex` (lines 103-105): a tree with
at most two children at each vertex, processed breadth first, each vertex a visit to a site of `Z^d`;
a visit looks only at the earlier visits below its ancestor `h` generations up. Let `r_h(α)` be
`rCrit d lam α h`, the infimum of the densities `r` at which the expected number of vertices is
infinite, let `s = lam / (1 + lam)`, `P = stepP α` the step law and `ε = eps d α` its normalizing
constant.

```lean
def RCritExpansionStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h →
    (∃ c : ℕ → ℝ, ∀ q : ℕ, 1 ≤ q → ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h - ∑ k ∈ Finset.range q, c k * α ^ k| ≤ C * α ^ q) ∧
    (∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h - sOf lam| ≤ C * eps d α) ∧
    (4 ≤ h → ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h -
          (sOf lam + sOf lam * (1 - sOf lam) * ∑' x : Site d, stepP α x * stepP α (-x))|
        ≤ C * eps d α ^ 3)

theorem rCrit_expansion : RCritExpansionStatement
```

The statement is in `LongRange/RootExpansionStatement.lean`, the theorem in
`LongRange/RootExpansion.lean`. In words: for every `d ≥ 1`, `lam > 0` and depth `h ≥ 1`, `r_h(α)` has
an expansion in powers of `α` to every order (the coefficients may depend on `d`, `lam` and `h`), and
`r_h(α) = s + O(ε)`; for `h ≥ 4`, `r_h(α) = s + s (1 - s) P^{*2}(0) + O(ε^3)`, where `P^{*2}(0)` is the
probability that two steps return.

**How `r_h` is defined.** The text defines `r_h` as the unique zero near `s` of a function `A_h(1)` of
the density, built from the mean operator of the process. The Lean statement uses the infimum above.
The two agree for small `α`: the theorem `rCrit_unique_zero` in `LongRange/RootUnique.lean` says that
there are `ρ` and `α₀` such that for every `α` in `(0, α₀]` the number `rCrit` is within `ρ` of `s`,
and a number `r` within `ρ` of `s` is a zero of `A_h(1)` (in Lean `branchA … r 1 h`) exactly when
`r = rCrit`. The text takes `h ≥ 4`; the expansion to every order and `r_h = s + O(ε)` are proved here for `h ≥ 1`.

### Checks

The theorems have no hypothesis beyond those in their statements. A build of this folder on
24 December 2026 compiled `LongRange` without a warning in it and reported no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. The files of `LongRange/` contain no `sorry`, no `axiom`
declaration and no `native_decide`. On the same files the checks in `scripts/` passed, and so did
`lake comparator`, run on a local machine: it compares the two theorems with restatements in
`LongRangeAudit/` which import only Mathlib.

## What is not proved

Of *Seeded activated random walk with power-law steps as the exponent tends to zero*
([longrange](../../results/11-long-range/longrange.pdf)) only two things are formalized: the bound
`rhoStar < 1`, and the statements above on the critical density `r_h` of the branching process.
**Nothing is proved here on the expansion of the survival threshold `rhoStar`** (written `ρ_⋆` in the
text): not that `rhoStar` is within `O(ε^q)` of `r_h`, not `rhoStar = s + s (1 - s) P^{*2}(0) + O(ε^3)`,
and no expansion of `rhoStar` in powers of `α`. So no part of Theorem 1.1 beyond `rhoStar < 1` is
proved, and nothing of the scaling theorem (Theorem 1.2). `Statements.lean` also defines, as propositions, `LocalizationStatement`,
`SecondOrderStatement`, `AllOrdersStatement`, `SusceptibilityStatement`, `MainStatement`,
`MeanFieldStatement`, `TailStatement`, `CriticalTailStatement`, `CriticalSurvivalStatement` and
`ScaleStatement`. None of them is proved here. (`MainStatement` is a conjunction which has
`BelowOneStatement` as one of its parts.)

The proof of `rhoStar < 1` is not the proof of that text. It runs repeated boxes and does not use an
asymptotic expansion of the threshold. Several files of `LongRange/` with names beginning `StageB`
also state steps toward the threshold as definitions; no theorem here proves those on the threshold.

The text [step](../../supplementary/seeded-arw/step.tex) of this repository treats the same model; for
each fixed small `α` it claims exact asymptotics of the survival probability just above the threshold,
of the critical tails and of the subcritical means. What it claims beyond `longrange.tex` is not
formalized here.

## Lemmas of `below-one.pdf` and theorems in Lean

This table is for `BelowOne_holds`. All files are in `LongRange/`; each theorem is in the file of the same name without `_holds`, and the
statements of these steps are in `ShortPieces.lean` (`WalkMassPiece`: in `Walk.lean`).

| Step of the text | Lean theorem | How Lean differs from the text |
|---|---|---|
| Lemma 1(a), (b), mass of the step law | `WalkMassPiece_holds` | proved for `α` in `(0, 1/4]`; shells of constant largest coordinate |
| Lemma 1(c), tail of the step law | `WalkTailPiece_holds` | proved for `α` in `(0, 1/4]`; cosets of `m Z^d` instead of dyadic shells |
| Choice of `α₀` | `SmallPiece_holds` | |
| Lemma 2, splitting | `SplitPiece_holds` | |
| Lemma 3, the marks have the law of the model | `EnvPiece_holds` | |
| Lemma 4, where a jump lands | `LandPiece_holds`, `EntrancePiece_holds` | |
| Lemmas 5, 10, 11, adaptive reading, queue, binomial | `PotentialPiece_holds` | one lemma on a potential |
| Lemma 6, one arrival | `ArrivalPiece_holds`, `HitPiece_holds` | |
| Lemma 7(a), where the processed sites lie | `ConfineOnePiece_holds`, `ConfineUpPiece_holds` | |
| Lemma 7, trials are well defined | `LocalOnePiece_holds`, `LocalUpPiece_holds` | |
| Lemma 8, same law everywhere | none | not formalized as stated: the induction carries a lower bound for every central entrance |
| Lemma 9, growth | `GrowthPiece_holds` | |
| Lemma 12, level one | `SurvivePiece_holds`, `LevelOneCountPiece_holds` | |
| Lemma 13, one level up | `BoxesPiece_holds`, `BoxesCountPiece_holds` | |
| Lemma 14, all levels | inside `belowOne_of_shortPieces` | |
| Lemma 15, the range is large | `RunOnePiece_holds`, `RunUpPiece_holds` | |
| Trials are measurable | `TrialMeasurablePiece_holds` | not a separate step in the text |
| Conclusion | `EndPiece_holds` | |

The root is `belowOne_of_shortPieces` in `ShortRoot.lean`, which derives the statement from the steps;
`ShortClose.lean` supplies them.

## Steps toward the critical density, and theorems in Lean

This table is for `rCrit_expansion`. Line numbers, here and in the comments of the files, are those of
`results/11-long-range/longrange.tex` (SHA-256 beginning `94b5a8f50f74`). Each theorem `X_holds` is in
the file `X.lean` of the folder named, unless a file is given.

| Step of the text | Lean theorem | Folder |
|---|---|---|
| Lines 103-105, the mean tree read off a process on states | `TreeMarkPiece_holds`, `TreeStatePiece_holds`, `TreeNewPiece_holds` | `LongRange/Tree/` |
| Lines 105-111, the mean operator | `OperatorPiece_holds` | `LongRange/Tree/` |
| Lines 107-112, the rank identities | `RankPiece_holds` | `LongRange/Tree/` |
| Lines 114-123, the linear system | `SystemPiece_holds`, `LaurentPiece_holds` | `LongRange/Tree/` |
| Lines 126-129, the expansion of `A_h` and its derivative | `ExpansionPiece_holds`, `DerivativePiece_holds` | `LongRange/Tree/` |
| Line 130, the zero of `A_h`; tori | `RootPiece_holds`, `TorusLimitPiece_holds` | `LongRange/Tree/` |
| Line 132, the eigenvalue near `1` | `SpectrumPiece_holds`, `GammaRootPiece_holds` | `LongRange/Tree/` |
| Lines 130-132, the zero is the critical density | `CritPiece_holds` | `LongRange/Tree/` |
| Lines 316-328, sums over graphs, analytic in `α` | `EpsAnalyticPiece_holds`, `BridgelessPiece_holds`, `GraphAnalyticPiece_holds` | `LongRange/Taylor/` |
| Lines 316-330, the expansion of `r_h` to every order | `MomentPiece_holds`, `TruncationPiece_holds`, `AnalyticApproxPiece_holds`, `RootExpansionPiece_holds` | `LongRange/Taylor/` |
| The same, assembled | `RootSeries_holds` (`StageBClosed.lean`) | `LongRange/` |
| Lines 294-304, the second order | `WindowPiece_holds`, `TreeSecondPiece_holds`, `InterpolatePiece_holds`, `RootEnd_holds` | `LongRange/Ident/` |
| Masses of the convolution powers of the step law | `WalkBoundPiece_holds` | `LongRange/Model/` |

## Libraries

Lean `leanprover/lean4:v4.35.0-rc2`, Mathlib, and the libraries on activated random walk named in
`NOTICE.md`, which also lists the commits and the code taken or adapted from them.

Two short lemmas under `LongRange/Tree/` have the same or nearly the same text as lemmas of
`lean/arw-high-dimension`. They are copied and that folder is not imported, since it requires further
libraries; `NOTICE.md` lists them.

## Related results

Expansions or rates for critical points in other models, from their abstracts:

- N. Kawamoto, arXiv:2306.13936: the rate at which the critical point of the self-avoiding walk with
  finite memory converges as the memory grows, for spread-out walks in dimensions above four.
- N. Kawamoto and A. Sakai, arXiv:2205.09451: the critical points of spread-out lattice trees and
  lattice animals in dimensions above eight, to second order in the range.
- H. Kaufman and J. Meisel, arXiv:2512.00720: the critical density of activated random walk as the
  sleep rate tends to zero or to infinity.

The following concern activated random walk with particles placed independently at a given density,
which is not the model with one active seed used here. From their abstracts:

- A. Asselah, N. Forien and A. Gaudillière, arXiv:2210.04779: for simple random walk on `Z^d`, the
  critical density is less than one in every dimension and for every sleep rate.
- N. Forien and A. Gaudillière, arXiv:2203.02476: the critical density on `Z^d` is less than one for a
  small sleep rate, in every dimension.
- L. Taggi, arXiv:1712.05292: it is less than one for every sleep rate on `Z^d` with `d ≥ 3`, and on
  graphs where the walk is transient.
- A. Stauffer and L. Taggi, arXiv:1512.02397: results on vertex-transitive graphs, among them that it
  is less than one for every sleep rate where simple random walk has positive speed.
