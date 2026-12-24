# One active particle among sleepers: the survival threshold in high dimension

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-threshold.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-threshold.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-threshold-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-threshold-comparator.yml)

A Lean 4 formalization of Theorem 1.1 of this text:

> **AI-generated text, unverified.** *Threshold and finite-scale bounds for a single active particle among Bernoulli
> sleepers.* [PDF](../../results/10-seeded-arw-in-high-dimensions/threshold.pdf),
> [source](../../results/10-seeded-arw-in-high-dimensions/threshold.tex). Produced with AI agents run by A. Bou-Rabee.
> Version of 13 December 2026.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

In activated random walk, moving particles fall asleep when alone, and a sleeping particle wakes when another arrives.
Start one moving particle in a sea of sleeping ones. If the sleepers are dense enough, the activity may spread forever.
This folder locates the critical density of sleepers when the dimension `d` is large, to an error of order `1/d`. It also
gives the probability that the activity never stops, and the law of its size near the critical density. Everything is
proved without any assumed result.

## The theorem

### The model

Particles live on the lattice `ℤ^d`, and each is active or asleep. An active particle jumps to a uniformly chosen
neighbour at rate 1. When it is alone at its site, it also falls asleep at rate `λ > 0`. A sleeping particle does not move,
and it becomes active when another particle arrives.

At time zero there is one active particle at the origin. Every other site holds one sleeping particle with probability
`ρ`, independently, and is empty otherwise.

Lean describes the same system by instructions. Every site has a sequence of independent random instructions.
Each one is a sleep attempt with probability `s = λ/(1+λ)`, and otherwise a jump to a uniformly chosen neighbour. To
*topple* a site with an active particle is to use its next instruction.

### The quantities

* `R` is the number of sites that ever hold an active particle, and `J` is the total number of jumps.
* `θ(ρ)` is the *survival probability*: the probability that `R` is infinite.
* `ρ_⋆ = inf {ρ ∈ [0,1] : θ(ρ) > 0}` is the *survival threshold*.

Write `u = 1 − s`, where `s` is the probability of a sleep attempt above.

### The statement

**Theorem.** Fix `λ > 0`. There are positive constants `c`, `C`, `C'` such that, for all large `d`:

1. `s + su/(2d) − C' √(log d) / d^(3/2) ≤ ρ_⋆ ≤ s + C/d < 1`;
2. `c (ρ − s) ≤ θ(ρ) ≤ C' (ρ − s)` for every `ρ ∈ [s + C/d, 1]`.

Let also `A, B > 0`. For all large `d`, all `ρ ∈ [s, s + B/d]` and all integers `1 ≤ n ≤ A d²`:

3. `P_ρ(R ≥ n)` and `P_ρ(J ≥ n)` are both between `c n^(−1/2)` and `C n^(−1/2)`.

In items 1 and 2 the constants and the dimension from which the statements hold depend on `λ`. **In item 3 they may depend
on `λ`, `A` and `B`.** No values are given.

Two consequences, also in the text, for all large `d`:

4. `θ(ρ)` is of the order of `ρ − ρ_⋆` for every `ρ ∈ [ρ_⋆ + C/d, 1]`, and this range is not empty;
5. the two bounds of item 3 hold at `ρ = ρ_⋆` itself, for `1 ≤ n ≤ A d²`.

### What was known

For the system in which all particles are active at the start, M. Junge, H. Kaufman and J. Meisel prove that the critical
density is `s + su/(2d) + O(d^(−2))` ([arXiv:2509.10616](https://arxiv.org/abs/2509.10616), Theorem 1). So the term
`su/(2d)` is known there. The threshold `ρ_⋆` belongs to another initial condition, one active particle among sleepers.

## The main theorems in Lean

All four proofs are in [`Threshold/Main.lean`](Threshold/Main.lean), in the namespace `ArwThreshold`. The theorems have no
hypotheses beyond those written in the statements.

| Items | Lean declaration | Statement |
| --- | --- | --- |
| 1 and 2 | `threshold_holds` | `ThresholdStatement` in [`Statements.lean`](Threshold/Statements.lean) |
| 3 | `critical_holds` | `CriticalStatement` in [`Statements.lean`](Threshold/Statements.lean) |
| 4 | `thetaNearThreshold_holds` | `ThetaNearThresholdStatement` in [`Corollaries.lean`](Threshold/Corollaries.lean) |
| 5 | `criticalAtThreshold_holds` | `CriticalAtThresholdStatement` in [`Corollaries.lean`](Threshold/Corollaries.lean) |

The quantities are defined as follows. `runList ω l` is the result of toppling the sites of the list `l` in order, and
`law d lam ρ` is the joint law of the sleepers and the instructions.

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
```

Items 1, 2 and 3:

```lean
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

Items 4 and 5:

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

**How to read them.**

* `sOf lam` is `s` and `uOf lam` is `u`.
* The state of a site is `none` (one sleeping particle) or `some k` (`k` active particles).
* The law draws a sleeper at the origin too, but this one is not used.
* If `θ` vanished on all of `[0,1]`, the Lean definition would give `ρ_⋆ = 0`. For large `d` this does not occur:
  `ThresholdStatement` also gives `θ(ρ) > 0` on `[s + C/d, 1]`, and `s + C/d < 1`.

## All numbered results

| Theorem 1.1 of the text | Lean | What differs |
| --- | --- | --- |
| the bounds on `ρ_⋆` | `threshold_holds` | the constant in the error term and the upper constant on `θ` are one constant `C'` |
| the bounds on `θ` | `threshold_holds` | |
| `θ(ρ)` is of the order of `ρ − ρ_⋆` | `thetaNearThreshold_holds` | `C` is chosen for this statement; `ρ ≤ 1` |
| the two tails, for every fixed `A, B > 0` | `critical_holds` | `d₀` is chosen after `λ`, `A` and `B` |
| the tails at `ρ = ρ_⋆` | `criticalAtThreshold_holds` | |

The three lemmas of the text are proved in the forms below, which are not those of the text word for word. Their
statements are in [`Threshold/Pieces.lean`](Threshold/Pieces.lean).

| Text | Lean | What differs |
| --- | --- | --- |
| Lemma 3.1 | `EmptyMeanPiece_holds` | with the explicit error `2 √(2d log(2d/u))` |
| Lemma 4.1 | `ShortGoodPiece_holds`, `ShortHitPiece_holds` | stated for the walks that have a property `GoodSeg`; `ℓ` lies in `[εb/2, εb]`, and the segments have lengths `ℓ, …, 2ℓ − 1` |
| Lemma 4.2 | `SegmentStep_holds` | the same `ℓ` and lengths; the weights of a followed step and of the endpoint are parameters |

One bound holds in a wider range than in Theorem 1.1. For every `d ≥ 1` and every `ρ ∈ [s, 1]`, the library proves
`θ(ρ) ≤ C (ρ − s)`. This is `survivalUpper_holds` in [`SurvivalUpper.lean`](Threshold/SurvivalUpper.lean).

## Scope

* **Continuous time.** The process in continuous time is not formalized. Lean works with the instructions and with finite
  sequences of topplings in which every toppled site has an active particle.
* **Finite boxes.** The text passes from finite boxes to `ℤ^d`. In Lean `J` and `R` are defined directly on `ℤ^d`, and
  finite boxes are used inside the proofs.
* **Constants.** No value is given for the constants or for the dimension `d₀`.
* **Fixed dimension.** Nothing is proved on the behaviour as `ρ` decreases to `ρ_⋆`, or as `n → ∞`, at a fixed dimension.
* **Other texts.** The other texts of [that folder of results](../../results/10-seeded-arw-in-high-dimensions) are not
  treated here.

## Checking the proofs

* **No `sorry`.** The library has none. The audit file `Challenge.lean` contains one intentional `sorry` for each
  statement that it restates.
* **Standard axioms only.** The theorems use only `propext`, `Classical.choice` and `Quot.sound`.
* **Independent check of the statements.** [`ArwThresholdAudit/`](ArwThresholdAudit/README.md) restates the four theorems
  using only Mathlib. [leanprover/comparator](https://github.com/leanprover/comparator) checks that the library proves
  these restatements.
* **Continuous integration.** The **CI** workflow builds the library without warnings and checks the axioms. The
  **Comparator audit** workflow runs the comparator.
* No person has read the argument, and no person has yet compared the Lean statements with the text or with the
  literature.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get                    # prebuilt Mathlib
lake build Threshold                  # the library
python3 -I scripts/check_axioms.py    # the axioms of every theorem
./scripts/run_comparators.sh          # the comparator; it needs bubblewrap
```

The library requires [`arw-density`](../arw-density), the folder beside this one, which requires
[`arw-monotonicity`](../arw-monotonicity). Through them it uses
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## Repository layout

| Path | Content |
| --- | --- |
| `Threshold/Statements.lean`, `Corollaries.lean` | the definitions and the four statements |
| `Threshold/Main.lean` | the four theorems |
| `Threshold/Pieces.lean` | the statements of the intermediate steps |
| `Threshold/Root.lean` | how the intermediate steps give items 1, 2 and 3 |
| [`ArwThresholdAudit/`](ArwThresholdAudit/README.md) | the four theorems restated using only Mathlib |
| `scripts/` | the checks run by the workflows |
| [`formalization.yaml`](formalization.yaml) | description of the formalization in a standard form |

## Literature

* The stack construction: L. T. Rolla and V. Sidoravicius, *Invent. Math.* **188** (2012), 127–150
  ([arXiv:0908.1152](https://arxiv.org/abs/0908.1152)), and L. T. Rolla, *Probab. Surv.* **17** (2020), 478–544
  ([arXiv:1906.05037](https://arxiv.org/abs/1906.05037)).
* Weak stabilization: A. Stauffer and L. Taggi, *Ann. Probab.* **46** (2018), 2190–2220, and Section 7.2 of Rolla's
  survey.
* The critical density of the initially active system: M. Junge, H. Kaufman and J. Meisel, *Electron. Commun. Probab.*
  **31** (2026), Paper No. 40 ([arXiv:2509.10616](https://arxiv.org/abs/2509.10616)).

The Lean proof takes nothing from the literature as a hypothesis. What it needs of these facts is defined or proved in this
folder or in the libraries that it requires.

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed Bou-Rabee.
Every proof is checked by the Lean kernel.

## Authors and citation

The Lean development is by **Ahmed Bou-Rabee**. The text is AI-generated and is cited as at the top of this page.

## License

Apache License 2.0; see [`LICENSE`](LICENSE). Code taken from other folders of this repository is listed in
[`NOTICE`](NOTICE).
