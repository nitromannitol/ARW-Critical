# Lower bounds on number fluctuations for activated random walk, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity.yml)
[![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It formalizes Theorems 1.1 and 1.2 of this text:

> **AI-generated text, unverified.** *Lower bounds on number fluctuations for activated random walk.*
> [PDF](../../results/04-hyperuniformity-fails-in-high-dimensions/lower.pdf),
> [source](../../results/04-hyperuniformity-fails-in-high-dimensions/lower.tex). Line numbers in the Lean files are those of
> `lower.tex` at commit `0954248b36144414cd8054b5f0263930facc0d51`.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

## The theorems

The model is activated random walk on `ℤ^d` with simple symmetric nearest-neighbour jumps at rate 1 and a constant sleep
rate `λ ∈ (0, ∞)`. For a finite set `V`, particles that leave `V` are removed, and `π_V` is the law of the sleeping
configuration left after stabilizing one active particle at every site of `V` (defined through the jump chain).

1. For every `d ≥ 1` the laws `π_V` converge locally, as `V` grows along all finite sets, to a translation-invariant
   probability measure `π` (`LimitExists`).
2. For every `d ≥ 3` and every `λ` there is `c > 0`, depending only on `d` and `λ`, such that for all `L ≥ 2` the variance
   under `π` of the number of particles in `[1,L]^d` is at least `c L²` if `d = 3`, `c L⁴ / log(2L)` if `d = 4`, and
   `c L^d` if `d ≥ 5` (`VarianceLowerBound`).
3. Hence for every `d ≥ 4` and every `α < d` this variance is not `O(L^α)` (`NotHyperuniform`). So Conjecture 26 of
   L. Levine and V. Silvestri ([arXiv:2306.01698v2](https://arxiv.org/abs/2306.01698v2)) is false in every dimension
   `d ≥ 4`, for the simple symmetric walk and every sleep rate.
4. For `d ≥ 5` the variance divided by `L^d` does not tend to zero (`NotLittleO`).

These statements do not decide whether the variance divided by `L⁴` tends to zero when `d = 4`, and they give no upper
bound.

## The statements in Lean

[`Hyperuniformity/LowerStatements.lean`](Hyperuniformity/LowerStatements.lean):

```lean
def VarianceLowerBound : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ lam : ℝ, 0 < lam → ∃ c : ℝ, 0 < c ∧
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → ∀ L : ℕ, 2 ≤ L →
      c * (L : ℝ) ^ d / loss d L ≤ variance (count (cube d L)) μ
```

`loss d L` is `L` for `d = 3`, `log (2 L)` for `d = 4` and `1` for `d ≥ 5`. `IsWiredLimit` is the definition of
[`arw-density`](../arw-density). The theorem which gives all four statements is `ArwLower.lower_main` in
[`Hyperuniformity/Main.lean`](Hyperuniformity/Main.lean).

## What differs from the text

* The text takes the limit along every exhaustion by finite sets; Lean takes it along all finite sets ordered by
  inclusion, which covers every exhaustion.
* The text says that there is a single limit; `LimitExists` states that there is one, and uniqueness is not a separate
  statement.
* The statements on `π` are about every `μ` with `IsWiredLimit`; `LimitExists` shows that there is one.
* `π_V` is defined through the jump chain. The process in continuous time is not formalized.

## What is not proved here

* In dimension three the bound `c L²` is compatible with a power bound `O(L^α)`, `α < 3`.
* In dimension four, only the failure of the power bound: not that `Var_π(N_B) / L⁴` stays away from `0`.
* No variance statement in dimensions one and two.
* No upper bound, no exponent, no value of `c`.
* The wired boundary only: not the torus, not the free, wake or point-source dynamics, not long-range or biased walks,
  not sleep rates that depend on the site.
* The other statements of the text are not among the four. Domain monotonicity on finite transient networks is
  `domainMonotonicity` of [`arw-monotonicity`](../arw-monotonicity); that `π_V` is the only stationary law of the wired
  chain is `driven_stationary` of [`arw-density`](../arw-density).

## Literature

No statement from the literature is a hypothesis of the four theorems.

## Where to read

* `Hyperuniformity/LowerStatements.lean`: the four statements.
* `Hyperuniformity/Main.lean`: the theorem.
* [`ArwHyperuniformityAudit/`](ArwHyperuniformityAudit/README.md): the four theorems restated using only Mathlib.
  `./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
  library proves them.

The four theorems have no hypotheses beyond those written in the statements. They use only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Libraries used

[`arw-density`](../arw-density) and [`arw-stacks`](../arw-stacks), as path requirements, and through `arw-density` also
[`arw-monotonicity`](../arw-monotonicity). Mathlib at `065356127b1d` and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## How this was made

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude). No person has read
the argument, and no person has yet compared the Lean statements with the text or with the literature.

## Build

Lean `leanprover/lean4:v4.35.0-rc2`. From this folder:

```bash
lake exe cache get
lake build Hyperuniformity
python3 -I scripts/check_axioms.py
```

## Licence

Apache 2.0, see `LICENSE`. See also `NOTICE`.
