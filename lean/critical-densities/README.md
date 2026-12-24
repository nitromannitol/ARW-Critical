# Critical densities in high dimension: activated random walk and the stochastic sandpile, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/critical-densities.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/critical-densities.yml)
[![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/critical-densities-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/critical-densities-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It formalizes, from this text, the expansion theorem for
activated random walk and for the stochastic sandpile, and the strict lower bound for the sandpile in every dimension:

> **AI-generated text, unverified.** *High-dimensional asymptotic expansions for critical densities of two stochastic
> sandpiles.* [PDF](../../results/09-critical-densities-in-high-dimensions/driven.pdf),
> [source](../../results/09-critical-densities-in-high-dimensions/driven.tex). Produced with AI agents run by A. Bou-Rabee.
> Version of 13 December 2026. Line numbers "l." below and in the Lean files are those of `driven.tex` at commit
> `1941b4ff79b2d27562b4b4481731da8a4eff1f56`.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

## The expansion for activated random walk

Activated random walk on `ℤ^d` with sleep rate `λ > 0`, started from independent Poisson numbers of active particles.
Write `ρ_c(d, λ)` for its critical density and `s = λ/(1+λ)`, `u = 1 − s`. As `d → ∞`,

* `ρ_c(d, λ)` has an expansion `a₀ + a₁/(2d) + a₂/(2d)² + …` to every finite order, with `a₀ = s`, `a₁ = su` and
  `a₂ = su(2+u²)` (`t:main`, l.64-71);
* the coefficient of order `(2d)^(-m)` is determined by the Taylor coefficients through degree `2m` of the particle
  count of the driven system on finite cubes (the last sentence of `t:main`).

The constants in the error terms may depend on the order and on `λ`. No values are given.

### The statements in Lean

From [`HighDim/Statements.lean`](HighDim/Statements.lean):

```lean
def HasExpansion (f : ℕ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ J : ℕ, ∃ C : ℝ, ∀ᶠ d : ℕ in atTop,
    |f d - ∑ k ∈ Finset.range (J + 1), a k / (2 * (d : ℝ)) ^ k| ≤ C / (2 * (d : ℝ)) ^ (J + 1)

def CoeffARW (lam : ℝ) (a : ℕ → ℝ) : Prop :=
  let s := lam / (1 + lam)
  a 0 = s ∧ a 1 = s * (1 - s) ∧ a 2 = s * (1 - s) * (2 + (1 - s) ^ 2)

def MainARWExpansion : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ a : ℕ → ℝ, CoeffARW lam a ∧ HasExpansion (fun d => (rhoC d lam : ℝ)) a
```

From [`HighDim/Defs.lean`](HighDim/Defs.lean), where `mcoef d lam V n` is a Taylor coefficient of the particle count on `V` and
`coeffOf P m` reads the coefficient of `(2d)^(-m)` off the polynomials `P n`:

```lean
def MainARWCoeffs : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ P : ℕ → Polynomial ℝ,
    (∀ n : ℕ, 2 * (P n).natDegree ≤ n ∧ ∀ d : ℕ, 1 ≤ d →
      Tendsto (fun w => mcoef d lam (cube d w) n / (w : ℝ) ^ d) atTop
        (𝓝 ((P n).eval (d : ℝ) / (2 * (d : ℝ)) ^ n))) ∧
    CoeffARW lam (coeffOf P) ∧ HasExpansion (fun d => (rhoC d lam : ℝ)) (coeffOf P)
```

The proof of both is `mainARW_holds` in [`HighDim/Theorem.lean`](HighDim/Theorem.lean).

`rhoC` is that of the library [`arw-density`](../arw-density): the supremum of the Poisson means at which the number of
instructions used at the origin of the boxes is tight. It is a supremum in the non-negative reals, so an unbounded set
would give `0`; the expansion bounds it below by a positive number for large `d`, so this cannot make the statement true
for a wrong reason.

## The expansion for the stochastic sandpile

Start the stochastic sandpile on `ℤ^d` from independent Poisson numbers of particles; a site with at least two
particles topples by sending two of them to independent uniform neighbours. Write `ρ_c(d)` for its fixation threshold.
As `d → ∞`, `ρ_c(d)` has an expansion `a₀ + a₁/(2d) + a₂/(2d)² + …` to every finite order, with `a₀ = a₁ = a₂ = 1/2`
(`t:main`, l.64-71). The constants in the error terms may depend on the order.

From [`HighDim/Statements.lean`](HighDim/Statements.lean):

```lean
def CoeffSSM (a : ℕ → ℝ) : Prop := a 0 = 1 / 2 ∧ a 1 = 1 / 2 ∧ a 2 = 1 / 2

def MainSSMExpansion : Prop :=
  ∃ a : ℕ → ℝ, CoeffSSM a ∧ HasExpansion (fun d => (rhoCS d : ℝ)) a
```

The threshold, from [`ArwPoint/PointStatements.lean`](../arw-point-source/ArwPoint/PointStatements.lean), where
`sOdometer d ω x` is the number of jumps made from `x` when the particles of `ω` are stabilized along its stacks of
directions:

```lean
def SFixates (r : ℝ≥0) : Prop :=
  ∀ᵐ ω ∂((Measure.infinitePi fun _ : Site d => poissonMeasure r).prod (arrowMeasure d)),
    sOdometer d ω 0 ≠ ⊤

noncomputable def rhoCS : ℝ≥0 := sSup {r | SFixates d r}
```

So `rhoCS d` is the supremum of the Poisson means at which the odometer at the origin is almost surely finite. It is
built from the stacks; continuous time is not formalized. It is a supremum in the non-negative reals, so an unbounded set
would give `0`; the expansion and the lower bound below bound it from below by a positive number, so this cannot make
them true for a wrong reason.

The proof is `mainSSMExpansion_holds` in [`HighDim/Ident/MainSSM.lean`](HighDim/Ident/MainSSM.lean). It has two parts:
the expansion for the density of the driven sandpile on large cubes, `drivenSSMExpansion_holds` in
[`HighDim/SSMTheorem.lean`](HighDim/SSMTheorem.lean), and the identification of that density with the threshold for
`d ≥ 2` (`sd:prop:ident`, l.201-221), `identSSM_holds` in [`HighDim/Ident/Theorem.lean`](HighDim/Ident/Theorem.lean):

```lean
def DrivenSSMExpansion : Prop :=
  ∃ a : ℕ → ℝ, CoeffSSM a ∧ ∃ ρ : ℕ → ℝ, HasExpansion ρ a ∧
    ∀ (d : ℕ) [NeZero d], 2 ≤ d →
      ρ d ∈ Set.Icc (0 : ℝ) 1 ∧ Concentrates d (fun _ => parityBits) (ρ d)

def IdentSSM : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
    Concentrates d (fun _ => parityBits) ρ → ρ = rhoCS d
```

## The lower bound for the stochastic sandpile

`t:strict` (l.75-80) says that in every dimension `ρ_c(d) ≥ 1/2 + (3/4 − log 2)/(36 d)`. It is proved here for every
`d ≥ 1`. In dimension one the identification of the density of the driven sandpile with the threshold (`IdentSSMOne`) and
fixation at every mean below that density come from the library [`arw-paired-d1`](../arw-paired-d1) (`PairedD1`); the
bound for the driven density is that of this folder.

From [`HighDim/Statements.lean`](HighDim/Statements.lean), where `lowerBound d` is the number on the right:

```lean
def StrictBound : Prop := ∀ d : ℕ, 1 ≤ d → lowerBound d ≤ (rhoCS d : ℝ)

def StrictFixation : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ r : ℝ≥0, (r : ℝ) < lowerBound d → SFixates d r
```

The proof of both is `strictAll_holds` in [`HighDim/One/Proof.lean`](HighDim/One/Proof.lean). For `d ≥ 2` the two
statements are also `StrictFixationTwo` and `StrictBoundTwo` of
[`HighDim/Ident/Statements.lean`](HighDim/Ident/Statements.lean):

```lean
def StrictFixationTwo : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ℝ≥0, (r : ℝ) < lowerBound d → SFixates d r

def StrictBoundTwo : Prop := ∀ d : ℕ, 2 ≤ d → lowerBound d ≤ (rhoCS d : ℝ)
```

The proof of these is `strictTwo_holds` in [`HighDim/Ident/Theorem.lean`](HighDim/Ident/Theorem.lean). It uses the
identification above and a bound on the driven system. For that system, on a finite set `V ⊆ ℤ^d`, with particles
leaving through the boundary and with the instructions of each site in the form of stacks with alternating bits, for
every `d ≥ 1` and every `V`, the mean number of particles of the stationary state is at least

`|V|/2 + (−e(V) log c_d − |V| log 2 / d) / 36`, where `c_d = 1 − (1 − e^(−4)) (1 − (1 − 1/(2d))²)²`

and `e(V)` is the number of nearest-neighbour edges inside `V`. For `d ≥ 1`, every `ρ ∈ [0,1]` around which the
density of large cubes concentrates satisfies `ρ ≥ lowerBound d` (`drivenBoundAll_holds` in
[`HighDim/One/Proof.lean`](HighDim/One/Proof.lean); `DrivenSSMStrict` below is the case `d ≥ 2`).

From [`HighDim/Strict/Pieces.lean`](HighDim/Strict/Pieces.lean) and
[`HighDim/Statements.lean`](HighDim/Statements.lean):

```lean
def FiniteBound : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)),
    lowV d V ≤ ∫ η, ∑ i, bitReal (η i) ∂(gridNet d V).stat parityBits

def DrivenSSMStrict : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
    Concentrates d (fun _ => parityBits) ρ → lowerBound d ≤ ρ
```

The proof of both is `drivenSSMStrict_holds` in [`HighDim/Strict/Theorem.lean`](HighDim/Strict/Theorem.lean).

## What of the text is formalized

| Text | Lean |
| --- | --- |
| `t:main` (l.64-71), activated random walk: the expansion and its coefficients of degrees 0, 1 and 2 | `MainARWExpansion` |
| `t:main`, activated random walk, its last sentence, on finite cubes | `MainARWCoeffs` |
| `t:main`, stochastic sandpile: the expansion and its coefficients of degrees 0, 1 and 2 | `MainSSMExpansion` |
| `sd:prop:ident` (l.201-221), `d ≥ 2` | `IdentSSM` |
| the inequality on a finite set from which `t:strict` is derived (l.223-251) | `FiniteBound` |
| `sd:prop:thermo` (l.178) and `sd:prop:ident`, stochastic sandpile, `d = 1` | `IdentSSMOne`, from `arw-paired-d1` |
| `t:strict` (l.75-80), `d ≥ 1` | `StrictFixation`, `StrictBound` |

The statements of the intermediate steps, with the lines of the text for each, are in
[`HighDim/Pieces.lean`](HighDim/Pieces.lean) (activated random walk), [`HighDim/SSMPieces.lean`](HighDim/SSMPieces.lean)
(the driven sandpile), [`HighDim/Ident/Pieces.lean`](HighDim/Ident/Pieces.lean) (the identification) and
[`HighDim/Strict/Pieces.lean`](HighDim/Strict/Pieces.lean) (the lower bound). The files `Root.lean` and `SSMRoot.lean`
show how they give the theorems.

## What is not proved here

* For the stochastic sandpile, the last sentence of `t:main`: that the coefficients are computed from Taylor
  coefficients on finite graphs is stated in Lean for activated random walk only.
* That the thresholds `rhoC` and `rhoCS` are the fixation thresholds in continuous time.
* Any value of the constants in the error terms or of the dimension from which the bounds hold.
* `t:gap`, on the seeded model (one active particle among sleepers), is not proved in this folder. It is proved in
  [arw-high-dimension](../arw-high-dimension): `eq:seedloc` is `SeedSecondOrderStatement` and `eq:gap` is
  `GapStatement`, both part of `seeded_holds`.
* The other results of the text.

## Literature

M. Junge, H. Kaufman and J. Meisel prove `ρ_c = s + su/(2d) + O(d^(−2))` for activated random walk
([arXiv:2509.10616](https://arxiv.org/abs/2509.10616), Theorem 1; *Electron. Commun. Probab.* **31** (2026), Paper
No. 40). So the coefficients `a₀` and `a₁` are known from their work. The text cites it for the leading limit only.

Related work:

* [arXiv:2512.00720](https://arxiv.org/abs/2512.00720): the critical density of activated random walk as the sleep rate
  tends to 0 and to infinity.
* [arXiv:2410.18905](https://arxiv.org/abs/2410.18905): the critical density of the stochastic sandpile is less than 1
  in every dimension and positive on transitive graphs.
* [arXiv:2210.04779](https://arxiv.org/abs/2210.04779), [arXiv:2203.02476](https://arxiv.org/abs/2203.02476): the
  critical density of activated random walk is less than 1.
* [arXiv:2406.01731](https://arxiv.org/abs/2406.01731), [arXiv:2605.00207](https://arxiv.org/abs/2605.00207): the
  density conjecture in one dimension.
* On another model, the abelian sandpile: P. Graham, hexagonmath.org 2612.06223, on the critical density of the
  Poisson abelian sandpile in high dimension.

The Lean proof takes nothing from the literature as a hypothesis; what it needs is proved in this folder or in the
libraries that it uses. The identification of the critical density of activated random walk with the density of the
driven system on large cubes is the density conjecture, as proved in [`arw-density`](../arw-density). The same
identification for the stochastic sandpile is proved in this folder for `d ≥ 2` and in
[`arw-paired-d1`](../arw-paired-d1) for `d = 1`.

## Where to read

* `HighDim/Statements.lean`, `HighDim/Defs.lean`: the definitions and the statements.
* `HighDim/Theorem.lean`: the expansion for activated random walk, `ArwHighDim.mainARW_holds`.
* `HighDim/Ident/MainSSM.lean`: the expansion for the stochastic sandpile, `ArwHighDim.mainSSMExpansion_holds`.
* `HighDim/SSMTheorem.lean`: the expansion for the driven sandpile, `ArwHighDim.drivenSSMExpansion_holds`.
* `HighDim/Ident/Theorem.lean`: the identification and the lower bound for the threshold,
  `ArwHighDim.identSSM_holds` and `ArwHighDim.strictTwo_holds`.
* `HighDim/Strict/Theorem.lean`: the bound for the driven system, `ArwHighDim.Strict.drivenSSMStrict_holds`.
* `HighDim/One/Proof.lean`: the lower bound for the threshold in every dimension, `ArwHighDim.One.strictAll_holds`.
* The `Pieces.lean` files: the statements of the intermediate steps; `HighDim/Root.lean`, `HighDim/SSMRoot.lean`,
  `HighDim/Ident/Root.lean`, `HighDim/Strict/Root.lean`: how they give the theorems.
* `HighDim/Shared.lean`: lemmas used by several of the other files.
* `HighDim/Axioms.lean`: prints the axioms of the theorems and of every step.
* [`CriticalDensitiesAudit/`](CriticalDensitiesAudit/README.md): `MainARWExpansion`, `MainSSMExpansion`,
  `StrictFixationTwo`, `StrictBoundTwo`, `StrictFixation`, `StrictBound` and `DrivenSSMStrict` restated using only Mathlib. `./scripts/run_comparators.sh`
  checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the library proves them.
  `MainARWCoeffs`, `IdentSSM` and `FiniteBound` are not restated there.

The theorems have no hypotheses beyond those written in the statements. They use only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Libraries used

[`arw-point-source`](../arw-point-source), the folder beside this one, and [`arw-paired-d1`](../arw-paired-d1), as path
requirements; `arw-point-source` requires [`arw-stacks`](../arw-stacks), [`arw-thermodynamic`](../arw-thermodynamic),
[`arw-density`](../arw-density) and [`arw-monotonicity`](../arw-monotonicity). Mathlib at `065356127b1d`, and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`, which those libraries require.

## How this was made

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
No person has read the argument, and no person has yet compared the Lean statements with the text or with the literature.

## Build

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`.

From this folder:

```bash
lake exe cache get
lake build HighDim
python3 -I scripts/check_axioms.py
python3 -I scripts/check_pair.py
lake build CriticalDensitiesAudit
```

## Licence

Apache 2.0, see `LICENSE`. See `NOTICE` for what is taken from other folders.
