# Critical densities of activated random walk and the stochastic sandpile in high dimension, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/critical-densities.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/critical-densities.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/critical-densities-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/critical-densities-comparator.yml)

A formalization in Lean 4 with Mathlib of two of the three theorems of this text:

> **AI-generated text, unverified.** *High-dimensional asymptotic expansions for critical densities of two stochastic
> sandpiles.* Produced with AI agents run by A. Bou-Rabee. Version of 13 December 2026.
> [PDF](../../results/09-critical-densities-in-high-dimensions/driven.pdf) ·
> [source](../../results/09-critical-densities-in-high-dimensions/driven.tex)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Two systems of random walkers on the lattice `ℤ^d` settle when there are few particles and stay active when there are
many. The critical density separates the two cases. For both systems this folder proves an expansion of the critical
density in powers of `1/(2d)` as the dimension `d` grows, to every finite order, with the first three coefficients. For
one of them it also proves an explicit lower bound above `1/2` in every dimension. No result from the literature is
assumed.

## The theorems

### The models

*Activated random walk* has a sleep rate `λ > 0`. An active particle jumps to a uniformly chosen nearest neighbour at
rate 1, and it falls asleep at rate `λ` when it is alone on its site. A sleeping particle wakes when another particle
arrives.

In the *stochastic sandpile* a site with at least two particles is unstable. It topples by sending two of its particles
to independent, uniformly chosen nearest neighbours.

Both systems start from independent Poisson numbers of particles with mean `r` at the sites of `ℤ^d`; for activated
random walk all of them are active at the start.

### The critical densities

The *odometer* counts how often a site is used while the system settles. The formalization works with lists of random
instructions at the sites and with finite sequences of topplings, not with the process in continuous time.

* For activated random walk, `ρ_c(d, λ)` is the supremum of the means `r` for which the number of instructions used at
  the origin, when the box `[-n, n]^d` settles, is tight in `n`.
* For the stochastic sandpile, `ρ_c(d)` is the supremum of the means `r` for which the odometer at the origin of `ℤ^d`
  is almost surely finite.

### The expansions

Put `s = λ/(1+λ)` and `u = 1 − s`. As `d → ∞`,

```text
activated random walk:   ρ_c(d, λ) = s + su/(2d) + su(2 + u²)/(2d)² + O((2d)^(-3)),
stochastic sandpile:     ρ_c(d)    = 1/2 + (1/2)/(2d) + (1/2)/(2d)² + O((2d)^(-3)).
```

Both expansions continue to every finite order: there are coefficients `a₀, a₁, a₂, …` such that, for every `J`,

```text
ρ_c = a₀ + a₁/(2d) + … + a_J/(2d)^J + O((2d)^(-J-1)).
```

The constants in the error terms may depend on `J` and, for activated random walk, on `λ`. The expansions are
asymptotic, and nothing is said on the convergence of the series.

For activated random walk the coefficient `a_m` is determined by the driven system on finite cubes, where particles are
lost at the boundary. Let each jump be kept with probability `p`, and expand the mean number of particles that stay in
powers of `p`. The Taylor coefficients of degree at most `2m`, divided by the volume, converge as the cubes grow, and
their limits determine `a_m`.

### The lower bound for the sandpile

In every dimension `d ≥ 1`,

```text
ρ_c(d) ≥ 1/2 + (3/4 − log 2)/(36 d),
```

and the stochastic sandpile settles at every Poisson mean below the number on the right.

## The main theorems in Lean

| Result | Lean statement | Proved by | File |
| --- | --- | --- | --- |
| Expansion for activated random walk | `MainARWExpansion` | `mainARW_holds` | [`HighDim/Theorem.lean`](HighDim/Theorem.lean) |
| Its coefficients from finite cubes | `MainARWCoeffs` | `mainARW_holds` | [`HighDim/Theorem.lean`](HighDim/Theorem.lean) |
| Expansion for the stochastic sandpile | `MainSSMExpansion` | `mainSSMExpansion_holds` | [`HighDim/Ident/MainSSM.lean`](HighDim/Ident/MainSSM.lean) |
| Lower bound for the sandpile, `d ≥ 1` | `StrictFixation`, `StrictBound` | `strictAll_holds` | [`HighDim/One/Proof.lean`](HighDim/One/Proof.lean) |

The statements are in [`HighDim/Statements.lean`](HighDim/Statements.lean), and `MainARWCoeffs` is in
[`HighDim/Defs.lean`](HighDim/Defs.lean):

```lean
def HasExpansion (f : ℕ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ J : ℕ, ∃ C : ℝ, ∀ᶠ d : ℕ in atTop,
    |f d - ∑ k ∈ Finset.range (J + 1), a k / (2 * (d : ℝ)) ^ k| ≤ C / (2 * (d : ℝ)) ^ (J + 1)

def CoeffARW (lam : ℝ) (a : ℕ → ℝ) : Prop :=
  let s := lam / (1 + lam)
  a 0 = s ∧ a 1 = s * (1 - s) ∧ a 2 = s * (1 - s) * (2 + (1 - s) ^ 2)

def MainARWExpansion : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ a : ℕ → ℝ, CoeffARW lam a ∧ HasExpansion (fun d => (rhoC d lam : ℝ)) a

def CoeffSSM (a : ℕ → ℝ) : Prop := a 0 = 1 / 2 ∧ a 1 = 1 / 2 ∧ a 2 = 1 / 2

def MainSSMExpansion : Prop :=
  ∃ a : ℕ → ℝ, CoeffSSM a ∧ HasExpansion (fun d => (rhoCS d : ℝ)) a

def StrictBound : Prop := ∀ d : ℕ, 1 ≤ d → lowerBound d ≤ (rhoCS d : ℝ)

def StrictFixation : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ r : ℝ≥0, (r : ℝ) < lowerBound d → SFixates d r
```

Here `lowerBound d` is the number on the right of the lower bound. The two critical densities are `rhoC`, from
[`arw-density`](../arw-density), and `rhoCS`, from
[`ArwPoint/PointStatements.lean`](../arw-point-source/ArwPoint/PointStatements.lean):

```lean
def SFixates (r : ℝ≥0) : Prop :=
  ∀ᵐ ω ∂((Measure.infinitePi fun _ : Site d => poissonMeasure r).prod (arrowMeasure d)),
    sOdometer d ω 0 ≠ ⊤

noncomputable def rhoCS : ℝ≥0 := sSup {r | SFixates d r}
```

In Lean both are suprema of sets of non-negative reals, and the supremum of an unbounded set is `0` by convention. The
theorems bound both from below by positive numbers, for the sandpile in every dimension `d ≥ 1` and for activated random
walk for all large `d`. So this convention cannot make a statement true for a wrong reason.

## All numbered results

| Text | In words | Lean |
| --- | --- | --- |
| Theorem 1.1, activated random walk | the expansion and the coefficients of degrees 0, 1, 2 | `MainARWExpansion` |
| Theorem 1.1, last sentence | the coefficients from the driven system, on finite cubes | `MainARWCoeffs`, activated random walk only |
| Theorem 1.1, stochastic sandpile | the expansion and the coefficients of degrees 0, 1, 2 | `MainSSMExpansion` |
| Theorem 1.2 | the lower bound in every dimension | `StrictFixation`, `StrictBound` |
| Theorem 1.3 | the gap to the threshold of the seeded walk | not in this folder; see [Scope](#scope) |
| Propositions 2.3 and 2.4, sandpile, `d = 1` | concentration of the density on intervals, and its value | `IdentSSMOne` |
| Proposition 2.4, sandpile, `d ≥ 2` | the driven density is the critical density | `IdentSSM` |
| Section 3, before the limit | a lower bound on every finite set | `FiniteBound` |

### The steps for the sandpile

The *driven* sandpile lives on a finite set `V`, and particles leave through its boundary. Its terminal law is defined
in Lean by two-sided stacks of instructions, with a fair random parity at each site. Three statements lead to the
theorems.

* **The expansion of the driven density** (`DrivenSSMExpansion`). For `d ≥ 2` the density on large cubes concentrates at
  a number `ρ(d)` in `[0,1]`, and `ρ(d)` has the expansion above. The proof is `drivenSSMExpansion_holds` in
  [`HighDim/SSMTheorem.lean`](HighDim/SSMTheorem.lean).
* **The identification** (`IdentSSM`). For `d ≥ 2` a number in `[0,1]` at which the density on large cubes concentrates
  equals `ρ_c(d)`. The proof is `identSSM_holds` in [`HighDim/Ident/Theorem.lean`](HighDim/Ident/Theorem.lean). For
  `d = 1` the identification and the fixation below the bound use the library [`arw-paired-d1`](../arw-paired-d1).
* **The bound on a finite set** (`FiniteBound`). For every `d ≥ 1` and every finite `V ⊂ ℤ^d`, the mean number of
  particles under the terminal law is at least

  ```text
  |V|/2 + (−e(V) log c_d − |V| (log 2)/d) / 36,    c_d = 1 − (1 − e^(−4)) (1 − (1 − 1/(2d))²)²,
  ```

  where `e(V)` is the number of nearest-neighbour edges inside `V`. The proof is `drivenSSMStrict_holds` in
  [`HighDim/Strict/Theorem.lean`](HighDim/Strict/Theorem.lean).

In every dimension the driven density is therefore at least the lower bound: this is `drivenBoundAll_holds` for `d ≥ 1`,
in [`HighDim/One/Proof.lean`](HighDim/One/Proof.lean), and `DrivenSSMStrict` for `d ≥ 2`. The lower bound for `ρ_c(d)`
with `d ≥ 2` is also a theorem of its own, `strictTwo_holds` in
[`HighDim/Ident/Theorem.lean`](HighDim/Ident/Theorem.lean).

## Scope

**What is proved.** The theorems have no hypotheses beyond those written in the statements. What the proofs need is
proved in this folder or in the libraries that it uses. For activated random walk, the critical density is identified
with the density of the driven system on large cubes by the density conjecture, as proved in
[`arw-density`](../arw-density).

**What is not proved here.**

* **The last sentence of Theorem 1.1 for the sandpile.** That the coefficients are computed from Taylor coefficients on
  finite graphs is stated in Lean for activated random walk only.
* **Continuous time.** It is not formalized that `rhoC` and `rhoCS` are the fixation thresholds of the processes in
  continuous time.
* **Constants.** No values are given for the constants in the error terms, or for the dimension from which the
  expansions hold.
* **Theorem 1.3**, on the walk started from one active particle among sleepers. It is proved in
  [`arw-high-dimension`](../arw-high-dimension), as `SeedSecondOrderStatement` and `GapStatement`; both are part of
  `seeded_holds`.
* The other results of the text.

### Relation to the literature

* M. Junge, H. Kaufman and J. Meisel prove `ρ_c = s + su/(2d) + O(d^(−2))` for activated random walk
  ([arXiv:2509.10616](https://arxiv.org/abs/2509.10616), Theorem 1; *Electron. Commun. Probab.* **31** (2026), Paper
  No. 40). So the coefficients `a₀` and `a₁` are known from their work. The text cites it for the leading limit only.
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

## Checking the proofs

* **No `sorry`.** The library has none. The file `CriticalDensitiesAudit/Challenge.lean` contains one intentional
  `sorry` for each theorem that it restates.
* **Standard axioms only.** The theorems use only `propext`, `Classical.choice` and `Quot.sound`.
  [`scripts/check_axioms.py`](scripts/check_axioms.py) checks this.
* **Independent check of the statements.** [`CriticalDensitiesAudit/`](CriticalDensitiesAudit/README.md) restates with
  Mathlib only the two expansions, the lower bound for the sandpile (for `d ≥ 1` and for `d ≥ 2`) and `DrivenSSMStrict`.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the library proves these restatements.
  `MainARWCoeffs`, `IdentSSM` and `FiniteBound` are not restated there.
* **Continuous integration.** The **CI** workflow builds the library and checks the axioms. The **Comparator audit**
  workflow runs the comparator.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get                    # prebuilt Mathlib
lake build HighDim                    # the library
python3 -I scripts/check_axioms.py    # the axioms of the theorems
python3 -I scripts/check_pair.py      # the audit files agree with each other
lake build CriticalDensitiesAudit     # the restated theorems
./scripts/run_comparators.sh          # the comparator; it needs bubblewrap
```

The folder requires [`arw-point-source`](../arw-point-source) and [`arw-paired-d1`](../arw-paired-d1) by their paths.
The first of them requires [`arw-stacks`](../arw-stacks), [`arw-thermodynamic`](../arw-thermodynamic),
[`arw-density`](../arw-density) and [`arw-monotonicity`](../arw-monotonicity). These libraries require
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## Repository layout

```text
HighDim/
  Statements.lean, Defs.lean    the definitions and the statements
  Theorem.lean                  the expansion for activated random walk
  SSMTheorem.lean               the expansion for the driven sandpile
  Pieces.lean, SSMPieces.lean   statements of the intermediate steps
  Root.lean, SSMRoot.lean       how the steps give the theorems
  Ident/                        the identification for d ≥ 2, and the expansion for the sandpile
  Strict/                       the lower bound for the driven sandpile
  One/                          the lower bound for the sandpile in every dimension
  Shared.lean                   lemmas used by several files
  Axioms.lean                   the axiom report of the theorems and of the steps
CriticalDensitiesAudit/         the theorems restated with Mathlib only
scripts/                        the checks of axioms and statements
```

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel. No person has read the argument, and no person has yet compared the
Lean statements with the text or with the literature.

## Authors and citation

The Lean development is by **Ahmed Bou-Rabee**. To cite it, use [`CITATION.cff`](CITATION.cff).

## License

Apache License 2.0; see [`LICENSE`](LICENSE). [`NOTICE`](NOTICE) lists the code taken from other folders of this
repository.
