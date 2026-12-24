# A single active particle among Bernoulli sleepers: threshold and finite-scale bounds, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-threshold.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-threshold.yml)
[![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-threshold-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-threshold-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It formalizes Theorem 1.1 of this text:

> **AI-generated text, unverified.** *Threshold and finite-scale bounds for a single active particle among Bernoulli
> sleepers.* [PDF](../../results/10-seeded-arw-in-high-dimensions/threshold.pdf),
> [source](../../results/10-seeded-arw-in-high-dimensions/threshold.tex). Produced with AI agents run by A. Bou-Rabee.
> Version of 13 December 2026. Line numbers "l." below and in the Lean files are those of `threshold.tex` at commit
> `094d19ad1d9e35d47994b392df39a10264c8485d`.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

## The theorem

Activated random walk on `ℤ^d` with sleep rate `λ > 0`. At time zero there is one active particle at the origin, and
every other site holds one sleeping particle with probability `ρ` and nothing otherwise (a product measure). An active
particle jumps to a uniformly chosen neighbor at rate 1, falls asleep at rate `λ` when it is alone, and wakes when
another particle arrives. Lean works with stacks of instructions and legal topplings: each instruction is a sleep with
probability `s = λ/(1+λ)` and otherwise a jump to a uniformly chosen neighbor. The process in continuous time is not
formalized.

Write `u = 1 − s`, `J` for the total number of jumps, `R` for the number of sites that ever hold an active particle,
`θ(ρ) = P_ρ(R = ∞)` for the survival probability and `ρ_⋆ = inf {ρ ∈ [0,1] : θ(ρ) > 0}` for the survival threshold. So `ρ_⋆` is
the threshold for one active seed among sleepers.

Fix `λ > 0`. For all large `d`:

* `s + su/(2d) − C' √(log d) / d^(3/2) ≤ ρ_⋆ ≤ s + C/d < 1`;
* `c (ρ − s) ≤ θ(ρ) ≤ C' (ρ − s)` for every `ρ ∈ [s + C/d, 1]`.

For all `A, B > 0`, all large `d`, `s ≤ ρ ≤ s + B/d` and `1 ≤ n ≤ A d²`:

* `P_ρ(R ≥ n)` and `P_ρ(J ≥ n)` are of order `n^(−1/2)`.

The constants `c`, `C`, `C'` and the dimension `d₀` from which the statements hold depend on `λ`. **In the statement on
the critical window they, and `d₀`, may depend on `λ`, `A` and `B`.** No values are given.

Two consequences, also in the text: the survival probability is of the order of `ρ − ρ_⋆` for `ρ ≥ ρ_⋆ + C/d`, and the
two tails hold at `ρ = ρ_⋆` itself.

For the critical density of the initially active system, M. Junge, H. Kaufman and J. Meisel prove
`ρ_c = s + su/(2d) + O(d^(−2))` ([arXiv:2509.10616](https://arxiv.org/abs/2509.10616), Theorem 1), so the term
`su/(2d)` is known there; `ρ_⋆` above belongs to another initial condition, one active particle among sleepers.

## The statements in Lean

From [`Threshold/Statements.lean`](Threshold/Statements.lean), where `runList ω l` is the result of toppling the sites of
the list `l` in order:

```lean
def Legal (ω : Env d) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (h : k < l.length), 0 < actives ((runList ω (l.take k)).1 l[k])

noncomputable def J (ω : Env d) : ℕ∞ :=
  ⨆ (l : List (Site d)) (_ : Legal ω l), (jumpCount ω l : ℕ∞)

def Visited (ω : Env d) : Set (Site d) :=
  {x | ∃ l : List (Site d), Legal ω l ∧ 0 < actives ((runList ω l).1 x)}

noncomputable def R (ω : Env d) : ℕ∞ := (Visited ω).encard

noncomputable def theta (d : ℕ) (lam ρ : ℝ) : ℝ := (law d lam ρ).real {ω | R ω = ⊤}

noncomputable def rhoStar (d : ℕ) (lam : ℝ) : ℝ :=
  sInf {ρ : ℝ | ρ ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < theta d lam ρ}

def ThresholdStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ c C C' : ℝ, 0 < c ∧ 0 < C ∧ 0 < C' ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    (sOf lam + sOf lam * uOf lam / (2 * d)
        - C' * Real.sqrt (Real.log d) / (d : ℝ) ^ (3 / 2 : ℝ) ≤ rhoStar d lam ∧
      rhoStar d lam ≤ sOf lam + C / d ∧ sOf lam + C / d < 1) ∧
    ∀ ρ ∈ Set.Icc (sOf lam + C / d) 1,
      c * (ρ - sOf lam) ≤ theta d lam ρ ∧ theta d lam ρ ≤ C' * (ρ - sOf lam)

def CriticalStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ A B : ℝ, 0 < A → 0 < B →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ ρ ∈ Set.Icc (sOf lam) (sOf lam + B / d), ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ A * (d : ℝ) ^ 2 →
        (c * (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ (law d lam ρ).real {ω | (n : ℕ∞) ≤ R ω} ∧
          (law d lam ρ).real {ω | (n : ℕ∞) ≤ R ω} ≤ C * (n : ℝ) ^ (-(1 / 2) : ℝ)) ∧
        (c * (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ (law d lam ρ).real {ω | (n : ℕ∞) ≤ J ω} ∧
          (law d lam ρ).real {ω | (n : ℕ∞) ≤ J ω} ≤ C * (n : ℝ) ^ (-(1 / 2) : ℝ))
```

From [`Threshold/Corollaries.lean`](Threshold/Corollaries.lean):

```lean
def ThetaNearThresholdStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ c C C' : ℝ, 0 < c ∧ 0 < C ∧ 0 < C' ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    rhoStar d lam + C / d < 1 ∧
    ∀ ρ ∈ Set.Icc (rhoStar d lam + C / d) 1,
      c * (ρ - rhoStar d lam) ≤ theta d lam ρ ∧ theta d lam ρ ≤ C' * (ρ - rhoStar d lam)

def CriticalAtThresholdStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ A : ℝ, 0 < A →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ A * (d : ℝ) ^ 2 →
        (c * (n : ℝ) ^ (-(1 / 2) : ℝ)
            ≤ (law d lam (rhoStar d lam)).real {ω | (n : ℕ∞) ≤ R ω} ∧
          (law d lam (rhoStar d lam)).real {ω | (n : ℕ∞) ≤ R ω}
            ≤ C * (n : ℝ) ^ (-(1 / 2) : ℝ)) ∧
        (c * (n : ℝ) ^ (-(1 / 2) : ℝ)
            ≤ (law d lam (rhoStar d lam)).real {ω | (n : ℕ∞) ≤ J ω} ∧
          (law d lam (rhoStar d lam)).real {ω | (n : ℕ∞) ≤ J ω}
            ≤ C * (n : ℝ) ^ (-(1 / 2) : ℝ))
```

The proofs are `threshold_holds`, `critical_holds`, `thetaNearThreshold_holds` and `criticalAtThreshold_holds` in
[`Threshold/Main.lean`](Threshold/Main.lean).

`law d lam ρ` is the product of the sleepers and the instructions; the sleeper drawn at the origin is not used. A state of
a site is `none` (one sleeping particle) or `some k` (`k` active particles). `sOf lam` is `s` and `uOf lam` is `u`. The
definition of `rhoStar` would give `0` if `θ` vanished on all of `[0,1]`; `ThresholdStatement` also gives
`θ(ρ) ≥ c (ρ − s) > 0` on `[s + C/d, 1]` with `s + C/d < 1`, so for large `d` this case does not occur.

## What of the text is formalized

| Theorem 1.1 (l.47-61) | Lean | What differs |
| --- | --- | --- |
| "Fix `λ > 0`. Then there exist positive constants … for all sufficiently large `d`" | `∀ lam, 0 < lam → ∃ c C C', … ∃ d₀, ∀ d ≥ d₀` | |
| the bounds on `ρ_⋆` (l.49-51) | the inequalities on `rhoStar` in `ThresholdStatement` | the constant in `O_λ` and the upper constant on `θ` are one constant `C'` |
| the bounds on `θ` (l.53-55) | the inequalities on `theta` in `ThresholdStatement` | |
| "`θ(ρ) ≍ ρ − ρ_⋆` whenever `ρ ≥ ρ_⋆ + C/d`" (l.56) | `ThetaNearThresholdStatement` | `C` is chosen for this statement; `ρ ≤ 1` |
| the two tails for every fixed `A, B > 0` (l.56-59) | `CriticalStatement` | `d₀` is chosen after `λ`, `A` and `B` |
| "taking `B = C` yields" the tails at `ρ = ρ_⋆` (l.60) | `CriticalAtThresholdStatement` | |

The three lemmas of the text are proved in the following forms, which are not those of the text word for word. The
statements are in [`Threshold/Pieces.lean`](Threshold/Pieces.lean).

| Text | Lean | What differs |
| --- | --- | --- |
| Lemma 3.1, `l:empty` (l.101) | `EmptyMeanPiece_holds` | with the explicit error `2 √(2d log(2d/u))` |
| Lemma 4.1, `l:short` (l.153) | `ShortGoodPiece_holds`, `ShortHitPiece_holds` | stated for the walks that have a property `GoodSeg`; `ℓ` lies in `[εb/2, εb]` and the segments have lengths `ℓ, …, 2ℓ − 1` |
| Lemma 4.2, `l:segment` (l.178) | `SegmentStep_holds` | the same `ℓ` and lengths; stated with the weights of a followed step and of the endpoint as parameters |

On the way the library proves `survivalUpper_holds`, `θ(ρ) ≤ C (ρ − s)` for every `d ≥ 1` and every `ρ ∈ [s, 1]`,
which is a wider range than in Theorem 1.1.

The text passes from finite boxes to `ℤ^d`. In Lean `J` and `R` are defined directly on `ℤ^d`, by finite legal lists of
topplings; finite boxes are used inside the proofs.

## What is not proved here

* Activated random walk in continuous time.
* Any value of the constants or of `d₀`.
* The behaviour as `ρ` decreases to `ρ_⋆`, or as `n → ∞`, at a fixed dimension.
* The other texts of [that folder of results](../../results/10-seeded-arw-in-high-dimensions).

## Literature

For the stack construction the text refers to L. T. Rolla and V. Sidoravicius, *Invent. Math.* **188** (2012), 127–150
([arXiv:0908.1152](https://arxiv.org/abs/0908.1152)), and L. T. Rolla, *Probab. Surv.* **17** (2020), 478–544
([arXiv:1906.05037](https://arxiv.org/abs/1906.05037)); for weak stabilization to A. Stauffer and L. Taggi,
*Ann. Probab.* **46** (2018), 2190–2220, and to Section 7.2 of Rolla's survey. The Lean proof takes nothing from the
literature as a hypothesis; what it needs of these facts is defined or proved in this folder or in the libraries that it
requires.

The work of Junge, Kaufman and Meisel quoted above is *Electron. Commun. Probab.* **31** (2026), Paper No. 40
([arXiv:2509.10616](https://arxiv.org/abs/2509.10616)).

## Where to read

* `Threshold/Statements.lean`, `Threshold/Corollaries.lean`: the definitions and the four statements.
* `Threshold/Main.lean`: the four theorems.
* `Threshold/Pieces.lean`: the statements of the intermediate steps.
* `Threshold/Root.lean`: how the intermediate steps give the two main theorems.
* [`ArwThresholdAudit/`](ArwThresholdAudit/README.md): the four theorems restated using only Mathlib.
  `./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
  library proves them.

The four theorems have no hypotheses beyond those written in the statements. They use only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Libraries used

[`arw-density`](../arw-density), the folder beside this one, as a path requirement; it requires
[`arw-monotonicity`](../arw-monotonicity) in the same way. Mathlib at `065356127b1d`, and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`, which `arw-density` requires.

## How this was made

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
No person has read the argument, and no person has yet compared the Lean statements with the text or with the literature.

## Build

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`.

From this folder:

```bash
lake exe cache get
lake build Threshold
python3 -I scripts/check_axioms.py
```

## Licence

Apache 2.0, see `LICENSE`. Code taken from other folders of this repository is listed in `NOTICE`.
