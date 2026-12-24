# Activated random walk from one particle in high dimension, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-high-dimension.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-high-dimension.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-high-dimension-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-high-dimension-comparator.yml)

A formalization in Lean 4 with Mathlib of the main theorems of the first two texts, and of one theorem of the third:

> **AI-generated text, unverified.** *Seeded activated random walk on polynomial scales in the dimension.*
> Produced with AI agents run by A. Bou-Rabee. Version of 13 December 2026.
> [PDF](../../results/10-seeded-arw-in-high-dimensions/polynomial.pdf) ·
> [source](../../results/10-seeded-arw-in-high-dimensions/polynomial.tex)

> **AI-generated text, unverified.** *The survival threshold of seeded activated random walk to every fixed order in
> inverse dimension.* Produced with AI agents run by A. Bou-Rabee. Version of 13 December 2026.
> [PDF](../../results/10-seeded-arw-in-high-dimensions/orders.pdf) ·
> [source](../../results/10-seeded-arw-in-high-dimensions/orders.tex)

> **AI-generated text, unverified.** *High-dimensional asymptotic expansions for critical densities of two stochastic
> sandpiles.* Produced with AI agents run by A. Bou-Rabee. Version of 13 December 2026.
> [PDF](../../results/09-critical-densities-in-high-dimensions/driven.pdf) ·
> [source](../../results/09-critical-densities-in-high-dimensions/driven.tex)

AI models wrote the texts, and no person has verified their proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

One active particle walks on `ℤ^d` among sleeping particles of density `r` and wakes those that it meets. Above a
threshold density `ρ_⋆` the activity spreads to infinitely many sites with positive probability. As the dimension grows,
this folder proves an expansion of `ρ_⋆` in powers of `1/(2d)` to every finite order, with the first three coefficients.
It also proves the probability of survival just above `ρ_⋆` and the tail laws near it. No result from the literature is
assumed.

## The theorems

### The model

*Activated random walk* has a sleep rate `λ > 0`. An active particle jumps to a uniformly chosen nearest neighbour at
rate 1, falls asleep at rate `λ` when it is alone, and wakes when another particle arrives. At time zero there is one
active particle at the origin and no sleeper there. Every other site holds one sleeping particle with probability `r`,
independently.

Lean works with stacks of instructions at the sites and with finite legal sequences of topplings. An instruction is a
sleep with probability `s = λ/(1+λ)` and otherwise a jump to a uniform neighbour. The quantities below are defined by
these sequences, not by the process in continuous time.

* `J` is the total number of jumps, and `R` is the number of sites that ever hold an active particle.
* `θ(r) = P_r(R = ∞)` is the *survival probability*, and `ρ_⋆ = inf {r ∈ [0,1] : θ(r) > 0}` is the *survival threshold*.
* `u = 1 − s`, `D = 2d` and `τ = 1/D`.

### The comparison model

The results compare the walk with a branching model of bounded memory. Its vertices are visits to sites. They form a
tree, explored generation by generation. A visit does this:

* It looks for the last earlier visit to its site, only in the subtree rooted at its ancestor `h` generations above it
  (at the root, near the root). It finds `a` sleepers, `a = 0` or `1`: the number which that earlier visit left. If there
  is no such visit, it counts as *new*, and `a = 1` with probability `r`, independently.
* It leaves `b` sleepers, where `b = 1` with probability `s` and `b = 0` otherwise, independently.
* It has `1 + a − b` children, so at most two. Each child is a visit one uniform random step away.

Let `T_h` be the expected number of new visits. The critical density `r_h` of this model is the infimum of the
`r ∈ [0,1]` at which `T_h` is infinite.

### The statements

Fix `λ > 0`. The constants `C` and the dimension from which a statement holds may depend on `λ`, `q` and `h`.

1. **The threshold.** For `q ≥ 4` and `h ≥ 2q`, `|ρ_⋆ − r_h| ≤ C D^(−q)` for all large `d`.
2. **The expansion.** There are numbers `c_0, c_1, …`, depending on `λ` alone, such that for every `q`

   ```text
   ρ_⋆ = c_0 + c_1/D + … + c_q/D^q + O(D^(−q−1)),
   c_0 = s,   c_1 = su,   c_2 = su(2 + u − 2su).
   ```

   The same numbers give `r_h = c_0 + c_1/D + … + c_q/D^q + O(D^(−q−1))` for `q ≥ 1` and `h ≥ max(4, 2q)`. Both are
   asymptotic expansions with an error of order `D^(−q−1)`. **It is not claimed that `r_h` is analytic in `1/D`, or that
   either series converges.**
3. **Survival.** If `δ → 0` and `δ ≥ D^(−k)` for some fixed `k`, then `θ(ρ_⋆ + δ)/δ → 1/s`.
4. **Tails.** Let `X = J` or `X = R`. If `n → ∞` with `n ≤ D^(2k)`, `√n (r − ρ_⋆) → a` and `x > 0`, then

   ```text
   √n · P_r(X ≥ xn) → max(a,0)/s + (√(u/s)/(2√π)) ∫_x^∞ y^(−3/2) exp(−a² y/(4su)) dy.
   ```

5. **At the threshold.** `θ(ρ_⋆) = o(D^(−j))` for every `j`. If `n → ∞` with `n ≤ D^(2k)`, then
   `√n · P(X ≥ n) → 1/√(πλ)` at `r = ρ_⋆`, for `X = J` and `X = R`.
6. **Expected range below the threshold.** Put independent sleepers of density `r` at every site, the origin included,
   and add finitely many active particles, `|α|` in total. Let `q ≥ 4` and `h ≥ 2q`. For all large `d`, if
   `|r − s| ≤ 2/D` and `r < r_h − C D^(−q)`, then `(r_h − C D^(−q) − r) E_r[R] ≤ (1 + C/D) |α|`.
7. **Two critical densities.** Let `ρ_c` be the critical density of activated random walk started from independent
   Poisson numbers of active particles. Then `ρ_c − ρ_⋆ = s²u²/D² + O(D^(−3))`.

Statements 3 and 4 also hold with `r_h` in place of `ρ_⋆`, for `k ≥ 3` and `h` divisible by 4 with `h ≥ 1000(k + 3)`.

## The main theorems in Lean

| Theorem | Says | File |
| --- | --- | --- |
| `main_holds` | statements 1 to 7 | [`HighDimSeeded/Lower/Main.lean`](HighDimSeeded/Lower/Main.lean) |
| `upper_holds` | the expansion of `r_h`, survival and tails around `r_h`, and `ρ_⋆ ≤ r_h + C D^(−q)` | [`HighDimSeeded/UpperClosed.lean`](HighDimSeeded/UpperClosed.lean) |
| `tail_holds` | `(R, J)` has the law of the model with unlimited memory, and the tails around `r_h` | the same file |
| `modelRational_holds` | the means of the model are rational functions | the same file |
| `rhRoot_holds` | `r_h → s`, and the eigenvalue of the text is 1 at `r_h` | the same file |

```lean
theorem main_holds : LowerStatement ∧ SeededStatement ∧ SameExpansionStatement
```

`LowerStatement` is statement 6 with the bound `ρ_⋆ ≥ r_h − C D^(−q)`. It says little unless `r_h` is near `s`, which
`RhExpansionStatement` proves. `SeededStatement` collects statements 1 to 5 and 7 and Corollary 1.2 of the first text.
The third part joins the two expansions:

```lean
def SameExpansionStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ c : ℕ → ℝ, c 0 = sOf lam ∧ c 1 = sOf lam * uOf lam ∧
    c 2 = sOf lam * uOf lam * (2 + uOf lam - 2 * sOf lam * uOf lam) ∧
    (∀ q h : ℕ, 1 ≤ q → 4 ≤ h → 2 * q ≤ h → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |rh d lam h - ∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j| ≤ C * tauOf d ^ (q + 1)) ∧
    (∀ q h : ℕ, 4 ≤ q → 2 * q ≤ h → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |rhoStar d lam - rh d lam h| ≤ C * tauOf d ^ q) ∧
    ∀ q : ℕ, ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |rhoStar d lam - ∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j| ≤ C * tauOf d ^ (q + 1)

def GapStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    |(rhoC d lam : ℝ) - rhoStar d lam - sOf lam ^ 2 * uOf lam ^ 2 * tauOf d ^ 2|
      ≤ C * tauOf d ^ 3
```

| Name in Lean | Meaning |
| --- | --- |
| `sOf lam`, `uOf lam`, `tauOf d` | `s`, `u` and `τ = 1/(2d)` |
| `rh d lam h` | `r_h`, defined in [`HighDimSeeded/Model.lean`](HighDimSeeded/Model.lean) |
| `theta d lam r`, `rhoStar d lam` | `θ(r)` and `ρ_⋆`, defined in [arw-threshold](../arw-threshold/Threshold/Statements.lean) |
| `rhoC d lam` | `ρ_c`, from [arw-density](../arw-density): the supremum of the Poisson means at which the odometer at the origin of the boxes is tight |

## All numbered results

"Polynomial scales", "Every order" and "Two sandpiles" are the three texts in the order above. The Lean names from
`LocalizationStatement` to `GapStatement` are in the namespace `ArwHighDim.Seeded.Lower`, the others in
`ArwHighDim.Seeded`.

| Text | Lean |
| --- | --- |
| Polynomial scales, Theorem 1.1 (i) | `RhExpansionStatement`, `SurvivalStatement` |
| Polynomial scales, Theorem 1.1 (ii) | `TailStatement` |
| Every order, Theorem 1.1: distance to `r_h`, and the expansion | `LocalizationStatement`; `ExpansionStatement`, `SameExpansionStatement` |
| Every order, Theorem 1.1, expected range; Proposition 5.4 | `SusceptibilityStatement`; with `LowerBoundStatement` |
| Every order, Corollary 1.2: (i), (ii), last sentence | `NearSurvivalStatement`, `NearTailStatement`, `AtThresholdStatement` |
| Polynomial scales, Corollary 1.2 | `CorCriticalStatement` |
| Two sandpiles, Theorem 1.3 | `SeedSecondOrderStatement`, `GapStatement` |
| Definition of `r_h` in Section 3 | `rh`, `PerronGoal`, `RhRootGoal` |
| Lemma 3.1, rational form; one expansion for all depths | `ModelRationalStatement`; `CompatStmt`, whose conclusion concerns `r_h` only |
| Lemma 3.2 | `CoupleGoal` |
| Proposition 3.3 (i), survival of the model; (ii) | `BranchSurvivalGoal`; `TailJGoal`, `TailStatement` |
| Lemma 3.4 (i), (ii) | `StopExitGoal`, `StopFrontierGoal` |
| Proposition 3.5, and the limit theorem used in its proof | `SurvivalStatement`; `LemmaPGoal` |
| Lemma 3.6 | `D4ExpansionGoal` |

The statements of Section 3 are numbered alike in the first two texts. Names ending in `Goal`, and `CompatStmt`, are
intermediate statements, defined in [`TailPieces.lean`](HighDimSeeded/TailPieces.lean) and
[`UpperPieces.lean`](HighDimSeeded/UpperPieces.lean) and proved here.

## Corrections

The proof follows the sections of the texts, with these differences. The texts are not changed.

* **The central limit step in Proposition 3.5.** The text refers to a normal approximation of martingales in a short
  sketch. No central limit theorem is proved here. Lean proves directly the lower bound that is needed (`LemmaPGoal`),
  and it supplies some steps on losses and percolation that are not written out.
* **Densities below `s − 2/D`.** The bound on the expected range covers `|r − s| ≤ 2/D`. For smaller densities one needs
  that the mean range grows with the density of the sleepers. The text does not say this; Lean proves it in
  [`ThetaMono.lean`](HighDimSeeded/Lower/Proofs/ThetaMono.lean).
* **Small exponents.** Corollary 1.2 of the second text allows every `k > 0`, but the propositions that it uses ask for
  `k ≥ 3`. Lean takes the larger of `k` and 3.
* **The second-order expansion of `ρ_⋆`** comes from the expansion to every order. The separate second-order argument in
  Section 4 of the first text is not formalized.
* **The gap** uses the expansion of `ρ_c` proved in [critical-densities](../critical-densities).

## Scope

### Where Lean says more or less than the texts

* **Definition of `r_h`.** The text defines `r_h` as the root near `s` of an equation: the largest eigenvalue `γ_h` of a
  finite mean matrix equals 1. Lean defines it by the infinite mean. It proves, for `h ≥ 4` and large `d`, that near `s`
  there is exactly one eigenvalue whose eigenvector lies within fixed bounds, and that it equals 1 at `r_h`.
* **Expansion of `r_h`.** The text speaks of the Taylor expansion of `r_h`. Lean has one sequence of coefficients and an
  error `O(D^(−q−1))`, and no analyticity. It covers more depths: every `q ≥ 1` and `h ≥ max(4, 2q)`.
* **`LowerExpansionStatement`** is a one-sided bound to second order only: its coefficients from the third on are free.
  It is not an expansion to every order, and no theorem above needs it. The two-sided expansion is `ExpansionStatement`.
* **Coefficients.** `ExpansionStatement` alone does not say that its coefficients are those of `r_h`;
  `SameExpansionStatement` does.
* **Rational means.** `T_h` and the expected number of jumps are rational functions of `r`, `τ` and the probability `p`
  of keeping a jump, with one denominator, at `τ = 1/(2d)` and for `r` near `s`. Lean does not say that `1/T_h = 0`
  exactly when `γ_h = 1`.
* **Infinite values.** `X ≥ xn` is read in `[0, ∞]`, so an infinite `X` counts. Expected values are lower integrals in
  `[0, ∞]`; the bound on the expected range includes that the mean is finite, and that `R` is measurable is added to it.
  Its constants are uniform in `r` and in the added particles.
* **Sequences.** `ε → 0`, `n → ∞` and similar phrases are stated for sequences indexed by `d`, with the side conditions
  for all large `d`. `k` is a natural number; a real `k` is covered by the next integer.
* **Corollary 1.2 of the first text.** The `limsup` is written with `ε`, so that an unbounded sequence cannot satisfy
  it. "At most polynomially" is `n ≤ D^k`, `n = o(D^6)` is `n τ^6 → 0`, and `D^3 δ → ∞` is `δ/τ^3 → ∞`.

### What is not proved here

* That `r_h` is analytic in `1/D`, or that the series of `r_h` or of `ρ_⋆` converges.
* The equality, for all depths, of the Taylor coefficients of `1/T_h` and `J_h/T_h` in Lemma 3.1, where `J_h` is the
  expected number of jumps of the model.
* Values of the constants, or of the dimension from which the statements hold.
* Activated random walk in continuous time. In particular, it is not formalized that `rhoC` is the fixation threshold of
  that process.
* Anything on the stochastic sandpile, and the statements of the third text other than Theorem 1.3. Its expansion
  theorem is in [critical-densities](../critical-densities).
* Theorem 1.1 of [`seed.tex`](../../supplementary/seeded-arw/seed.tex), which claims more in one direction. At a fixed
  large `d` it states a tail of order `n^(−1/2)` at `ρ_⋆` for every `n`, and survival linear in `ρ − ρ_⋆` above it.

### Relation to the literature

For the critical density of the initially active system, M. Junge, H. Kaufman and J. Meisel prove
`ρ_c = s + su/(2d) + O(d^(−2))` ([arXiv:2509.10616](https://arxiv.org/abs/2509.10616), Theorem 1). The numbers `r_h` and
`ρ_⋆` belong to another initial condition, one active particle among sleepers, and statement 7 says how the two
thresholds differ. See also H. Kaufman and J. Meisel, [arXiv:2512.00720](https://arxiv.org/abs/2512.00720).

## Checking the proofs

* **No `sorry`.** The library has none. The file `ArwHighDimensionAudit/Challenge.lean` contains one intentional `sorry`
  for each of the four theorems that it restates.
* **Standard axioms only.** The theorems use only `propext`, `Classical.choice` and `Quot.sound`.
  [`scripts/check_axioms.py`](scripts/check_axioms.py) checks this.
* **Independent check of the statements.** [`ArwHighDimensionAudit/`](ArwHighDimensionAudit/README.md) restates
  `main_holds`, `upper_holds`, `tail_holds` and `modelRational_holds` with Mathlib only.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the library proves these restatements.
* **Continuous integration.** The **CI** workflow builds the library and checks the axioms. The **Comparator audit**
  workflow runs the comparator.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get                    # prebuilt Mathlib
lake build                            # the library
python3 -I scripts/check_axioms.py    # the axioms of every theorem
./scripts/run_comparators.sh          # the comparator; it needs bubblewrap
```

The folder uses [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit `22677ece398a` and
these folders of the repository: [arw-threshold](../arw-threshold), [arw-density](../arw-density),
[arw-point-source](../arw-point-source), [arw-stacks](../arw-stacks) and [critical-densities](../critical-densities).
These require [arw-monotonicity](../arw-monotonicity), [arw-thermodynamic](../arw-thermodynamic) and
[arw-paired-d1](../arw-paired-d1).

## Repository layout

```text
HighDimSeeded/
  Model.lean                    the branching model and r_h
  Statements.lean, Interface.lean
                                the statements on r_h and the upper bound
  UpperClosed.lean              the theorems on the upper side
  UpperRoot.lean, TailRoot.lean how they follow from the intermediate statements
  Proofs/                       the proofs of the intermediate statements
  Lower/Statements.lean         the statements on the lower bound, at ρ_⋆ and on the gap
  Lower/Main.lean               the main theorem
  Lower/Root.lean, Lower/Proofs/, Lower/Cuts/
                                the proofs of the lower side
ArwHighDimensionAudit/          four theorems restated with Mathlib only
scripts/                        the checks of axioms and statements
```

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. The Lean kernel checks every proof; it does not check that the statements say what the texts say. No person
has read the argument, and no person has compared the Lean statements with the texts.

## Authors and citation

The Lean development is by **Ahmed Bou-Rabee**. To cite it, use [`CITATION.cff`](CITATION.cff).

## License

Apache License 2.0; see [`LICENSE`](LICENSE). [`NOTICE`](NOTICE) lists the code taken from other folders of this
repository.
