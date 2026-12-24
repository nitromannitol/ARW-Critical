# Lower bounds on number fluctuations for activated random walk, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity-comparator.yml)

A formalization in Lean 4 with Mathlib of Theorems 1.1 and 1.2 of this text:

> **AI-generated text, unverified.** *Lower bounds on number fluctuations for activated random walk.*
> [PDF](../../results/04-hyperuniformity-fails-in-high-dimensions/lower.pdf),
> [source](../../results/04-hyperuniformity-fails-in-high-dimensions/lower.tex).

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Activated random walk is a system of particles that jump at random and fall asleep when they are alone. Levine and
Silvestri conjectured that its stationary state on `ℤ^d` is *hyperuniform*: the variance of the number of particles in a
cube of side `L` grows at most like `L^α` for some `α < d`. For independent particles the variance is of order `L^d`.

This folder proves that the stationary state exists as a limit from finite sets, and it proves lower bounds on the variance
in dimensions `d ≥ 3`. The lower bounds show that the conjecture is false in every dimension `d ≥ 4`, for the simple
symmetric walk and every sleep rate. No theorem from the literature is assumed.

## The paper

**The model.** Particles live on the sites of `ℤ^d`. An active particle jumps to a uniformly chosen nearest neighbour at
rate 1. When it is alone on its site, it also falls asleep at a constant rate `λ ∈ (0, ∞)`. A sleeping particle does not
move, and it wakes when another particle arrives.

**The stationary state on a finite set.** Let `V ⊂ ℤ^d` be finite, and remove every particle that leaves `V`. Start with one
active particle at every site of `V` and run the system until every remaining particle is asleep. The law of the set of
occupied sites is called `π_V`. It is the stationary law of the chain that adds a particle at a random site of `V` and lets
the system settle.

**The infinite system.** The laws `π_V` *converge locally* to a law `π` if the probability of every pattern on a fixed
finite set of sites converges as `V` grows. A law on `ℤ^d` is translation invariant if shifting the lattice does not change
it.

**Theorem.** Let `0 < λ < ∞`.

1. For every `d ≥ 1` the laws `π_V` converge locally, as `V` grows along all finite sets, to a translation-invariant
   probability measure `π`.
2. For every `d ≥ 3` there is `c > 0`, depending only on `d` and `λ`, such that for all `L ≥ 2` the variance under `π` of
   the number of particles in `[1, L]^d` is at least

   | Dimension | Lower bound |
   | --- | --- |
   | `d = 3` | `c L²` |
   | `d = 4` | `c L⁴ / log(2L)` |
   | `d ≥ 5` | `c L^d` |

3. Hence for every `d ≥ 4` and every `α < d` this variance is not `O(L^α)`.
4. For `d ≥ 5` the variance divided by `L^d` does not tend to zero.

**The question that item 3 answers.** Hyperuniformity in the form of a power bound is part of Conjecture 26 of L. Levine
and V. Silvestri ([arXiv:2306.01698v2](https://arxiv.org/abs/2306.01698v2)). By item 3 it is false in every dimension
`d ≥ 4`, for the simple symmetric walk and every sleep rate.

These statements do not decide whether the variance divided by `L⁴` tends to zero when `d = 4`. They give no upper bound.

## The main theorems in Lean

One theorem, `ArwLower.lower_main` in [`Hyperuniformity/Main.lean`](Hyperuniformity/Main.lean), proves all four statements:

```lean
theorem lower_main :
    LimitExists ∧ VarianceLowerBound ∧ NotHyperuniform ∧ NotLittleO
```

The statements are defined in [`Hyperuniformity/LowerStatements.lean`](Hyperuniformity/LowerStatements.lean), in the
namespace `ArwLower`.

| Text | Statement in Lean | Content |
| --- | --- | --- |
| Theorem 1.1 | `LimitExists` | the limit `π` exists, for `d ≥ 1` |
| Theorem 1.2 | `VarianceLowerBound` | the three lower bounds on the variance, for `d ≥ 3` |
| after Theorem 1.2 | `NotHyperuniform` | no bound `C L^α` with `α < d`, for `d ≥ 4` |
| after Theorem 1.2 | `NotLittleO` | the variance divided by `L^d` does not tend to zero, for `d ≥ 5` |

The second statement reads:

```lean
def VarianceLowerBound : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ lam : ℝ, 0 < lam → ∃ c : ℝ, 0 < c ∧
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → ∀ L : ℕ, 2 ≤ L →
      c * (L : ℝ) ^ d / loss d L ≤ variance (count (cube d L)) μ
```

**How to read it.**

* `μ` is a law of the occupied sites of `ℤ^d`. `IsWiredLimit d lam μ` says that it is a translation-invariant probability
  measure and the local limit of the laws `π_V`. It is defined in [`arw-density`](../arw-density).
* `cube d L` is `[1, L]^d`, and `count` is the number of particles in it.
* `loss d L` is `L` for `d = 3`, `log(2L)` for `d = 4` and `1` for `d ≥ 5`. So the single inequality contains the three
  cases above.
* The constant `c` is chosen before `μ` and `L`. So it depends on `d` and `λ` only.

The negative answer to the conjecture reads:

```lean
def NotHyperuniform : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ lam : ℝ, 0 < lam →
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ →
      ∀ α : ℝ, α < d → ∀ C : ℝ, ∃ L : ℕ, 2 ≤ L ∧
        C * (L : ℝ) ^ α < variance (count (cube d L)) μ
```

## All numbered results

The table lists the numbered statements of the text that have a proof in Lean.

| Text | Lean | Content |
| --- | --- | --- |
| Theorem 1.1 | `LimitExists`, in `lower_main` | the limit from finite sets |
| Theorem 1.2 | `VarianceLowerBound`, in `lower_main` | the lower bounds on the variance |
| Theorem 2.1, first half | `inputMonotonicity`, in [`arw-monotonicity`](../arw-monotonicity) | more particles at the start give a larger final law |
| Theorem 2.1, second half | `domainMonotonicity`, in [`arw-monotonicity`](../arw-monotonicity) | a larger domain gives a larger final law |

The other numbered statements of the text are steps of its proof and are not listed as separate theorems here.

## Scope

**Differences from the text.**

* The text takes the limit along every exhaustion of `ℤ^d` by finite sets. Lean takes it along all finite sets ordered by
  inclusion, which covers every exhaustion.
* The text says that there is a single limit. `LimitExists` states that there is one, and uniqueness is not a separate
  statement.
* The statements on `π` are about every `μ` with `IsWiredLimit`. `LimitExists` shows that there is one.
* `π_V` is defined through the chain of jumps and sleep attempts. The process in continuous time is not formalized.

**What is not proved here.**

* In dimension three the bound `c L²` is compatible with a power bound `O(L^α)`, `α < 3`. So the conjecture is not decided
  there.
* In dimension four only the power bound fails. It is not proved that the variance divided by `L⁴` stays away from zero.
* There is no variance statement in dimensions one and two.
* There is no upper bound, no exponent and no value of `c`.
* Only the boundary at which particles are removed is treated. Nothing is said on the torus, on the free, wake or
  point-source dynamics, on long-range or biased walks, or on sleep rates that depend on the site.
* The other statements of the text are not among the four. Two of them are proved in other folders.
  * Monotonicity in the domain, on finite transient networks, is `domainMonotonicity` of
    [`arw-monotonicity`](../arw-monotonicity).
  * That `π_V` is the only stationary law of the chain is `driven_stationary` of [`arw-density`](../arw-density).

## Checking the proofs

* The four statements have no hypotheses beyond those written in them. No statement from the literature is a hypothesis.
* The library contains no `sorry`. Its theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
* [`ArwHyperuniformityAudit/`](ArwHyperuniformityAudit/README.md) restates the four statements using only Mathlib. Its file
  `Challenge.lean` has four intentional `sorry`s, one for each statement to be proved.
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
lake build Hyperuniformity
python3 -I scripts/check_axioms.py
```

Three folders of this repository are needed beside this one: [`arw-density`](../arw-density),
[`arw-stacks`](../arw-stacks) and, through them, [`arw-monotonicity`](../arw-monotonicity). The library also uses
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## Repository layout

| Path | Content |
| --- | --- |
| `Hyperuniformity/LowerStatements.lean` | the definitions and the four statements |
| `Hyperuniformity/Main.lean` | the theorem |
| `ArwHyperuniformityAudit/` | the four statements restated using only Mathlib |
| `scripts/` | the checks that CI runs |
| `formalization.yaml` | a description of the project in a standard format |
| `NOTICE` | the source and licence of the definitions that the audit copies from other folders |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel. [`formalization.yaml`](formalization.yaml) records the tooling. No
person has read the argument, and no person has yet compared the Lean statements with the text or with the literature.

## Authors and citation

The author of the formalization is Ahmed Bou-Rabee.

* L. Levine and V. Silvestri, *Universality conjectures for activated random walk*,
  [arXiv:2306.01698v2](https://arxiv.org/abs/2306.01698v2), Conjecture 26.

## License

Apache 2.0, see [`LICENSE`](LICENSE). See also [`NOTICE`](NOTICE).
