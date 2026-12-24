# Seeded activated random walk in high dimension: survival, tails and an upper bound, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-high-dimension.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-high-dimension.yml)
[![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-high-dimension-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-high-dimension-comparator.yml)

A formalization in Lean 4 with Mathlib. Author of the Lean code: Ahmed Bou-Rabee.

It follows two texts:

> **AI-generated text, unverified.** *Seeded activated random walk on polynomial scales in the dimension.*
> Produced with AI agents run by A. Bou-Rabee. Version of 13 December 2026.
> [PDF](../../results/10-seeded-arw-in-high-dimensions/polynomial.pdf) ·
> [source](../../results/10-seeded-arw-in-high-dimensions/polynomial.tex)

> **AI-generated text, unverified.** *The survival threshold of seeded activated random walk to every fixed order in
> inverse dimension.* Produced with AI agents run by A. Bou-Rabee. Version of 13 December 2026.
> [PDF](../../results/10-seeded-arw-in-high-dimensions/orders.pdf) ·
> [source](../../results/10-seeded-arw-in-high-dimensions/orders.tex).
> Only the upper bound of its main theorem is proved here.

AI models wrote the texts, and no person has verified their proofs. AI agents directed by Ahmed Bou-Rabee wrote the
Lean statements and proofs, and the Lean kernel checks every proof in this folder.

Line numbers "l." are lines of `polynomial.tex` (SHA-256 beginning `c71f7bec56b3`) unless `orders.tex`
(beginning `173b5ae64274`) is named.

## The walk

Activated random walk on `ℤ^d` with sleep rate `λ > 0`. At time zero there is one active particle at the origin, with
no sleeper there, and every other site holds one sleeping particle with probability `r` and nothing otherwise,
independently. An active particle jumps to a uniformly chosen neighbour at rate 1, falls asleep at rate `λ` when it is
alone, and wakes when another particle arrives. Lean works with stacks of instructions and legal topplings: each
instruction is a sleep with probability `s = λ/(1+λ)` and otherwise a jump to a uniformly chosen neighbour. The process
in continuous time is not formalized.

Put `u = 1 − s`, `D = 2d` and `τ = 1/D`. Let `J` be the total number of jumps, `R` the number of sites that ever hold an
active particle, `θ(r) = P_r(R = ∞)` the survival probability and `ρ_⋆ = inf {r ∈ [0,1] : θ(r) > 0}` the survival
threshold. In Lean these are `J`, `R`, `theta`, `rhoStar`, `sOf`, `uOf` of `Threshold/Statements.lean`, the statement
file of the library [arw-threshold](../arw-threshold).

## The branching model and `r_h`

The results are stated around the critical density `r_h` of a branching model. Its particles form a binary tree,
explored in breadth-first order. A vertex looks up the state of its site only among the earlier vertices of the subtree
rooted `h` generations above it; if it finds none, the visit counts as new and an independent sleeper of density `r` is
drawn. Let `T_h` be the expected number of new visits.

**In Lean `r_h` (`rh d lam h`, [`HighDimSeeded/Model.lean`](HighDimSeeded/Model.lean)) is the infimum of the
densities `r ∈ [0,1]` at which `T_h` is infinite.** The text defines it as the root near `s` of `γ_h(r, 1, τ) = 1`,
where `γ_h` is the largest eigenvalue of the finite mean matrix `M_h` of the model (l.132). Lean does not take this as the
definition. It proves, for every `h ≥ 4` and large `d`, that an eigenvalue of `M_h` which has an eigenvector within
fixed bounds equals 1 at `r_h` (`rhRoot_holds : RhRootGoal`, in
[`HighDimSeeded/UpperClosed.lean`](HighDimSeeded/UpperClosed.lean)). That for `r` near `s` there is such an eigenvalue,
and only one, is a statement of its own, `PerronGoal`, also proved. Both `Goal` statements are defined in
[`HighDimSeeded/TailPieces.lean`](HighDimSeeded/TailPieces.lean).

It also proves `modelRational_holds : ModelRationalStatement`, in
[`HighDimSeeded/UpperClosed.lean`](HighDimSeeded/UpperClosed.lean): the two means of the model with finite lookback,
`T_h` and the expected number `J_h` of emitted jumps, are rational in `(r, p, τ)` with one common denominator, where `p`
is the probability that a jump is retained. More precisely, for each `h ≥ 4` there are polynomials `Δ`, `N_T`, `N_J`
such that for large `d`, for `r` near `s` and `p ∈ [0,1]`, `T_h` is finite exactly when `Δ > 0`, and then
`T_h = N_T/Δ` and `J_h = N_J/Δ`; moreover `Δ` vanishes at `(r_h, 1, τ)`.

## What is proved

Fix `λ > 0`. All statements are for large `d`.

1. **Expansion of `r_h`** (Theorem `t:main` (i), l.58). There are numbers `c_0, c_1, …`, depending on `λ` alone, with
   `c_0 = s`, `c_1 = su`, `c_2 = su(2 + u − 2su)`, such that for all `q ≥ 1` and `h ≥ max(4, 2q)`

   `r_h = c_0 + c_1 τ + … + c_q τ^q + O(τ^{q+1})`.

   **This is an asymptotic expansion with error `O(D^{-q-1})`. It does not claim that `r_h` is analytic in `1/D`, or
   that the series converges.**
2. **Survival above `r_h`** (Theorem `t:main` (i), l.58–61). Let `k ≥ 3`, `h` divisible by 4 and `h ≥ 1000(k+3)`. If
   `ε → 0` and `ε ≥ D^{-k}`, then `θ(r_h + ε)/ε → 1/s`.
3. **Tails** (Theorem `t:main` (ii), l.62–65). For the same `k` and `h`, for `X = J` and `X = R`, if `n → ∞` with
   `n ≤ D^{2k}`, `√n (r − r_h) → a` and `x > 0`, then

   `√n · P_r(X ≥ xn) → max(a,0)/s + (√(u/s)/(2√π)) ∫_x^∞ y^{-3/2} e^{-a² y/(4su)} dy`.
4. **Upper bound for the threshold** (Theorem `t:main` of `orders.tex`, l.58, upper half). For `q ≥ 4` and `h ≥ 2q`
   there are `C` and `d₀` with `ρ_⋆ ≤ r_h + C D^{-q}` for all `d ≥ d₀`.

**Nothing is assumed from the literature, and there is no other hypothesis than the ones written above.**

## The statements in Lean

The theorem is `upper_holds : UpperStatement`, in [`HighDimSeeded/UpperClosed.lean`](HighDimSeeded/UpperClosed.lean). The same file has
`tail_holds : WalkReadingStmt ∧ TailStatement`, where `WalkReadingStmt` says that `(R, J)` of the walk, with every
jump retained with probability `p`, has the law of the number of new visits and the number of emitted jumps of the
branching model with the whole history consulted. From
[`HighDimSeeded/Statements.lean`](HighDimSeeded/Statements.lean) and
[`HighDimSeeded/Interface.lean`](HighDimSeeded/Interface.lean):

```lean
/-- The upper part as a whole. -/
def UpperStatement : Prop :=
  RhExpansionStatement ∧ SurvivalStatement ∧ TailStatement ∧ UpperBoundStatement

/-- One sequence of coefficients, depending on `lam` alone, gives the expansion of `r_h` through
order `q` for every `h ≥ 2q`. -/
def RhExpansionStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ c : ℕ → ℝ,
    c 0 = sOf lam ∧ c 1 = sOf lam * uOf lam ∧
    c 2 = sOf lam * uOf lam * (2 + uOf lam - 2 * sOf lam * uOf lam) ∧
    ∀ q h : ℕ, 1 ≤ q → 4 ≤ h → 2 * q ≤ h → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |rh d lam h - ∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j| ≤ C * tauOf d ^ (q + 1)

/-- `θ(r_h + ε) ~ ε / s` whenever `ε → 0` with `ε ≥ D^{-k}`. -/
def SurvivalStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → (∀ᶠ d in atTop, tauOf d ^ k ≤ ε d) →
      Tendsto (fun d => theta d lam (rh d lam h + ε d) / ε d) atTop (𝓝 (1 / sOf lam))

/-- The limit of `√n · P(X ≥ x n)`. -/
noncomputable def tailLimit (lam a x : ℝ) : ℝ :=
  max a 0 / sOf lam + Real.sqrt (uOf lam / sOf lam) / (2 * Real.sqrt Real.pi) *
    ∫ y in Set.Ioi x, y ^ (-(3 / 2) : ℝ) * Real.exp (-(a ^ 2 * y) / (4 * sOf lam * uOf lam))

/-- The tail laws of the number of jumps and of the range, on the scales `n ≤ D^{2k}`. -/
def TailStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∀ (n : ℕ → ℕ), Tendsto n atTop atTop → (∀ᶠ d in atTop, (n d : ℝ) ≤ (2 * d : ℝ) ^ (2 * k)) →
    ∀ (r : ℕ → ℝ) (a : ℝ), Tendsto (fun d => Real.sqrt (n d) * (r d - rh d lam h)) atTop (𝓝 a) →
    ∀ x : ℝ, 0 < x →
      Tendsto (fun d => Real.sqrt (n d) *
          (law d lam (r d)).real {ω | ENNReal.ofReal (x * n d) ≤ (J ω : ℝ≥0∞)})
        atTop (𝓝 (tailLimit lam a x)) ∧
      Tendsto (fun d => Real.sqrt (n d) *
          (law d lam (r d)).real {ω | ENNReal.ofReal (x * n d) ≤ (R ω : ℝ≥0∞)})
        atTop (𝓝 (tailLimit lam a x))

/-- The survival threshold is at most `r_h + C D^{-q}`. -/
def UpperBoundStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → 2 * q ≤ h → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    rhoStar d lam ≤ rh d lam h + C * tauOf d ^ q
```

| Name | Meaning |
| --- | --- |
| `tauOf d` | `τ = 1/(2d)` |
| `rh d lam h` | `r_h`, as defined above |
| `theta d lam r`, `rhoStar d lam` | `θ(r)` and `ρ_⋆` of the walk |
| `law d lam r` | the law of the initial sleepers of density `r` and of the instructions |
| `J ω`, `R ω` | the numbers of jumps and of visited sites, in `ℕ ∪ {∞}` |

## Where the Lean statements say more or less than the text

| Text | Lines | In Lean |
| --- | --- | --- |
| `r_h` is the root near `s` of `γ_h = 1` | 132 | the infimum of the densities with `T_h` infinite; that the eigenvalue is 1 there is proved (`rhRoot_holds : RhRootGoal`) |
| The Taylor expansion of `r_h` through degree `k` does not depend on `h` | 58 | one sequence of coefficients and an error `O(D^{-q-1})`; no analyticity. It says more about the depth: every `q ≥ 1` and `h ≥ max(4, 2q)` |
| `θ(r_h + ε) ∼ ε/s` whenever `ε → 0` with `ε ≥ D^{-k}` | 58–61 | for sequences `ε(d)` with these two properties for all large `d` |
| `X ≥ xn` | 62–65 | read in `[0, ∞]`, so an infinite `X` counts |
| The activated random walk | | stacks of instructions and finite legal sequences of topplings, not the process in continuous time |
| The two-sided bound `\|ρ_⋆ − r_h\| ≤ C D^{-q}` | `orders.tex` 58 | the upper side only |

The constants `C` and the dimension `d₀` depend on `λ`, `q` and `h`. No values are given.

No person has compared the Lean statements with the texts.

## Statements of the texts and their Lean names

| Statement of the text | Lines | Lean |
| --- | --- | --- |
| `t:main` (i), the expansion | 58 | `RhExpansionStatement` |
| `t:main` (i), survival, and `pol:prop:surv` | 58–61, 209 | `SurvivalStatement` |
| `t:main` (ii) and `pol:prop:tails` (ii) | 62–65, 168 | `TailStatement`; `TailJGoal` |
| `pol:prop:tails` (i), survival in the truncated tree | 167 | `BranchSurvivalGoal` |
| `t:main` of `orders.tex`, upper bound | `orders.tex` 58 | `UpperBoundStatement` |
| Definition of `r_h` and the eigenvalue `γ_h` | 122–132 | `rh`, `PerronGoal`, `rhRoot_holds : RhRootGoal` |
| `pol:lem:compat`, rationality | 134–135 | `ModelRationalStatement`, at `τ = 1/(2d)` and for `r` near `s`; it does not say that `1/T_h = 0` exactly when `γ_h = 1` |
| `pol:lem:compat`, one expansion for all depths | 135 | `CompatStmt`: an implication whose conclusion concerns `r_h` only |
| `pol:lem:couple` | 150 | `CoupleGoal` |
| `pol:lem:stop` (i) | 189 | `StopExitGoal` |
| `pol:lem:stop` (ii) | 189 | `StopFrontierGoal` |
| What the trial of `pol:prop:surv` takes from the limit theorem | 209–238 | `LemmaPGoal` |
| `d4:lem:expansion` | 239 | `D4ExpansionGoal` |

The names ending in `Goal`, and `CompatStmt`, are statements proved on the way to the theorems above. They are defined in
`HighDimSeeded/TailPieces.lean` and `HighDimSeeded/UpperPieces.lean`, proved under `HighDimSeeded/Proofs/` and put
together in `HighDimSeeded/TailRoot.lean` and `HighDimSeeded/UpperRoot.lean`.

## How the proof differs from the text

The proof follows the sections of the text, with these differences.

* **The central limit step (l.220).** The text states a lower bound for the planar displacement of the branching model,
  uniformly in the dimension, referring to a normal approximation of martingales and Doob's inequality in a short sketch.
  No central limit theorem is proved here. Lean proves directly the lower bound, for the expected number of endpoints of
  the right size, that the trial needs (`LemmaPGoal`). The texts in this repository are not changed.
* **The losses and the percolation (l.228–236).** Some steps that are used there are not written out; the Lean proof
  supplies them.
* The tree is numbered as a binary heap, so that the order of the numbers is the breadth-first order.
* The walk is read through independent marks on the tree and the least action principle.
* The model with the whole history consulted (`h = ⊤`) is used as a separate object, whose law is that of the walk.

## What is not proved here

* The lower bound for `ρ_⋆`: the lower side of Theorem `t:main` of `orders.tex`, its bound on the expected range with
  additional arrivals, its corollary, and the section of `polynomial.tex` on the second-order lower bound (l.269 on).
* The expansion of `ρ_⋆` itself (`orders.tex` l.63–66), since it needs the lower side.
* The equality, for all depths, of the Taylor coefficients of `1/T_h` and `J_h/T_h` (l.135).
* Corollary `c:critical` of `polynomial.tex` (l.71), which carries the survival and tail laws over to `ρ_⋆` itself.
* Values of the constants and of the dimension from which the statements hold.
* Activated random walk in continuous time.

For the critical density of the initially active system, M. Junge, H. Kaufman and J. Meisel prove
`ρ_c = s + su/(2d) + O(d^{-2})` ([arXiv:2509.10616](https://arxiv.org/abs/2509.10616), Theorem 1); `r_h` and `ρ_⋆` here
belong to another initial condition, one active particle among sleepers. See also H. Kaufman and J. Meisel,
[arXiv:2512.00720](https://arxiv.org/abs/2512.00720).

## Where to read

| File | Contents |
| --- | --- |
| [`HighDimSeeded/Model.lean`](HighDimSeeded/Model.lean) | the branching model and `r_h` |
| [`HighDimSeeded/Statements.lean`](HighDimSeeded/Statements.lean), [`Interface.lean`](HighDimSeeded/Interface.lean) | the four statements |
| [`HighDimSeeded/UpperClosed.lean`](HighDimSeeded/UpperClosed.lean) | the theorems |
| [`HighDimSeeded/UpperRoot.lean`](HighDimSeeded/UpperRoot.lean), [`TailRoot.lean`](HighDimSeeded/TailRoot.lean) | how they follow from the intermediate statements |
| [`HighDimSeeded/Proofs/`](HighDimSeeded/Proofs) | the proofs of those |
| [`../critical-densities/HighDim/LoopBound.lean`](../critical-densities/HighDim/LoopBound.lean) | a walk estimate used here |
| [`ArwHighDimensionAudit/`](ArwHighDimensionAudit) | the statements restated, and the comparator setup |

The libraries used are Mathlib, [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a`, and the libraries [arw-threshold](../arw-threshold), [arw-density](../arw-density),
[arw-point-source](../arw-point-source), [arw-stacks](../arw-stacks) and
[critical-densities](../critical-densities) of this repository, with [arw-monotonicity](../arw-monotonicity),
[arw-thermodynamic](../arw-thermodynamic) and [arw-paired-d1](../arw-paired-d1), which these require. `Defs.lean`, `LoopBound.lean`, `Pieces.lean` and
`Statements.lean` under `HighDim/` come from critical-densities; the statements there concern critical densities and are
not results of this folder. See [`NOTICE`](NOTICE).

## How this was made

AI agents directed by Ahmed Bou-Rabee wrote the texts, the Lean statements and the Lean proofs; the Lean code was
written with models from Anthropic. The statements were written from fixed versions of the sources and read against them
by other AI agents before the proofs were begun. The Lean kernel checks the proofs; it does not check that the
statements say what the texts say.

## Build

The toolchain is Lean `leanprover/lean4:v4.35.0-rc2` with Mathlib at commit `065356127b1d`.

```
lake exe cache get
lake build
python3 -I scripts/check_axioms.py
```

`HighDimSeeded/` has no `sorry`, and every declaration in it uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Licence

Apache 2.0, see [`LICENSE`](LICENSE).
