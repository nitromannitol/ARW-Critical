# Activated random walk on the line: number fluctuations below the square root

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity-d1.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity-d1.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity-d1-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity-d1-comparator.yml)

A Lean 4 formalization of Theorems 1.1 and 1.2 of this text:

> **AI-generated text, unverified.** *Sublinear number variance for stationary activated random walk on the line.*
> [PDF](../../results/03-hyperuniformity-in-one-dimension/hyperuniformity.pdf),
> [source](../../results/03-hyperuniformity-in-one-dimension/hyperuniformity.tex).

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

In activated random walk, moving particles fall asleep when alone, and a sleeping particle wakes when another arrives. Fill
an interval of the line with moving particles, remove those that leave, and wait until all are asleep. This folder proves
that the sleepers are spread very evenly. In an interval of length `n` their number varies by at most order `n^β`, for some
`β < 1/2`, while independent sites would give `n^(1/2)`. L. Levine and V. Silvestri conjectured a bound of this kind in
every dimension; this is the case of dimension one. Nothing is assumed from the literature.

## The theorems

### The model

Particles live on `ℤ^d`, and each is active or asleep. An active particle jumps to a uniformly chosen nearest neighbour at
rate 1. When it is alone at its site, it also falls asleep at a constant rate `λ ∈ (0, ∞)`. A sleeping particle does not
move, and it wakes when another particle arrives.

Let `V` be a finite set of sites. Put one active particle at every site of `V`, and remove every particle that leaves `V`.
Almost surely, after finitely many steps all remaining particles are asleep. The law of the set of sleepers is written `π_V`.

This law is also the only stationary law of the *driven chain* on a nonempty `V`. One step of that chain adds an active
particle at a random site of `V` and lets the system settle.

For an interval `I`, let `N_I` be the number of sleepers in `I`.

The *critical density* `ρ_c` belongs to the system on all of `ℤ^d`, started from independent Poisson numbers of active
particles of mean `r`. Let the box `[−n, n]^d` settle, and count the instructions (jumps and sleep attempts) used at the
origin. Then `ρ_c` is the supremum of the means `r` for which this number is tight in `n`. The definition is in
[`arw-density`](../arw-density), which proves `0 < ρ_c ≤ 1`.

### The limit in every dimension

**Theorem 1.2.** Let `d ≥ 1` and `λ > 0`. There is a translation-invariant probability law `π` on sets of sleepers in
`ℤ^d` such that, along every sequence of finite sets that exhausts `ℤ^d`, the laws `π_V` converge to `π`. No other
probability law is the limit along any such sequence.

Convergence means that the probability of every pattern on every fixed finite set converges.

### The fluctuations on the line

**Theorem 1.1.** Let `d = 1` and `λ > 0`. There are `β ∈ (0, 1/2)`, `c > 0` and `C < ∞`, which depend on `λ`, with the
following property. For every finite `V ⊂ ℤ`, every interval `I ⊂ V` of length `n ≥ 1` and every `t ≥ 1`,

```text
π_V( |N_I − ρ_c n| > t n^β ) ≤ C exp(−c t)   and   Var(N_I) ≤ C n^(2β).
```

Both bounds hold under the limit `π` too, for every interval of length `n` in `ℤ`.

### The question

Conjecture 26 of L. Levine and V. Silvestri ([arXiv:2306.01698v2](https://arxiv.org/abs/2306.01698v2)) is about the
stationary law on `ℤ^d`. It asks that the variance of the number of particles in `[1, L]^d` be `O(L^α)` for some `α < d`.
The bound above is for `d = 1`, with `α = 2β`.

## The main theorems in Lean

All of these are proved without hypotheses.

| Result | Lean declaration | File |
| --- | --- | --- |
| Theorem 1.1 | `ArwHyper.Wired.fluctuations_closed` | [`Wired/Main.lean`](HyperuniformD1/Wired/Main.lean) |
| Theorem 1.2, and the other results on `π_V` below | `ArwHyper.Wired.wired_closed` | [`Wired/Main.lean`](HyperuniformD1/Wired/Main.lean) |
| `Var(N_I)/n → 0` under `π`, for the sites `0, …, n − 1` | `ArwHyper.hyperuniform_closed` | [`Main.lean`](HyperuniformD1/Main.lean) |

Theorem 1.1, from [`HyperuniformD1/Statements.lean`](HyperuniformD1/Statements.lean):

```lean
def Fluctuations : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ β c C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
    TailAt lam β c C ∧
    (∀ (V : Finset (Site 1)) (x : ℤ) (n : ℕ), 1 ≤ n → seg x n ⊆ V →
      varV lam V (seg x n) ≤ C * (n : ℝ) ^ (2 * β)) ∧
    (∀ μ : Measure (Site 1 → Bool), IsWiredLimit 1 lam μ → ∀ (x : ℤ) (n : ℕ), 1 ≤ n →
      varZ μ (seg x n) ≤ C * (n : ℝ) ^ (2 * β))
```

Theorem 1.2, from [`HyperuniformD1/Wired/Statements.lean`](HyperuniformD1/Wired/Statements.lean):

```lean
def LimitTheorem : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam →
    ∃ μ : Measure (Site d → Bool), IsProbabilityMeasure μ ∧
      (∀ z : Site d, μ.map (fun ω y => ω (y + z)) = μ) ∧ IsWiredLimit d lam μ ∧
      (∀ V : ℕ → Finset (Site d), Exhausts V → LocalLimitAlong d lam V μ) ∧
      ∀ ν : Measure (Site d → Bool), IsProbabilityMeasure ν →
        ∀ V : ℕ → Finset (Site d), Exhausts V → LocalLimitAlong d lam V ν → ν = μ
```

**How to read them.**

* `seg x n` is the interval `{x, …, x + n − 1}`, and `varV`, `varZ` are the variances of the number of sleepers in it
  under `π_V` and under a law on all of `ℤ`.
* `TailAt lam β c C` is the exponential bound of Theorem 1.1, centred at `ρ_c n`, under every `π_V` and under the limit.
* `IsWiredLimit d lam μ` says that `μ` is the limit `π`. It takes the limit along all finite sets ordered by inclusion.
  There is exactly one such `μ`.
* `Exhausts V` says that every site is in all but finitely many of the sets. The sets need not increase.

## All numbered results

| Text | Lean statement | Content |
| --- | --- | --- |
| Theorem 1.1 | `Fluctuations` | the tails and the variance on every interval, centred at `ρ_c n` |
| Theorem 1.1 | `FluctTheorem` | the same, centred at the density of the limit |
| Theorem 1.2 | `LimitTheorem` | the limit in every dimension |
| Theorem 4.1 | `FirstBound` | the tails at every exponent above one half |
| Theorem 5.1, second part | `CritTwoAll` | a bound at one exponent below one half gives the tails at every larger exponent below one half |

`fluctuations_closed` proves the row `Fluctuations`, and `wired_closed` proves the other four together.

## Scope

* **Dimension one.** The fluctuation bounds are for the line only. Only Theorem 1.2 is for every dimension.
* **The model.** The fluctuation bounds are for this walk, for a sleep rate that does not depend on the site, and for
  finite sets from which particles are removed when they leave.
* **Continuous time.** `π_V` is defined through the chain of successive jumps and sleep attempts. The process in continuous
  time is not formalized. In particular, it is not formalized that `ρ_c` is the fixation threshold of that process.
* **The driven chain.** That `π_V` is its only stationary law is `ArwDensity.driven_stationary`, proved in
  [`arw-density`](../arw-density/ArwDensity/Driven.lean). The comparator of this folder does not check it.
* **Constants.** No values are given for `β`, `c` and `C`.

### What the comparator covers

The independent audit is smaller than the library. It covers three statements:

* the limit of the laws on the intervals `{−N, …, N}` exists;
* under that limit, `Var(N) ≤ C n^(2β)` with `β < 1/2`, for the number `N` of sleepers in `{1, …, n}`;
* under that limit, `Var(N)/n → 0`.

The following are proved in the library and are **not** part of the audit:

* the exponential tail bounds;
* the bounds in finite domains, and for intervals other than `{1, …, n}`;
* the convergence along every exhaustion;
* the dimensions two and more of Theorem 1.2.

## Checking the proofs

* **No `sorry`.** The library has none. The audit file `Challenge.lean` contains one intentional `sorry` for each
  statement that it restates.
* **Standard axioms only.** The theorems use only `propext`, `Classical.choice` and `Quot.sound`.
* **Independent check of the statements.** [`HyperuniformD1Audit/`](HyperuniformD1Audit/README.md) restates the three
  statements above using only Mathlib. [leanprover/comparator](https://github.com/leanprover/comparator) checks that the
  library proves them.
* **Continuous integration.** The **CI** workflow builds the library without warnings and checks the axioms. The
  **Comparator audit** workflow runs the comparator.
* No person has read the argument, and no person has yet compared the Lean statements with the text or with the
  literature.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get                      # prebuilt Mathlib
lake build HyperuniformD1 ArwStacks     # the library
python3 -I scripts/check_axioms.py      # the axioms of every theorem
./scripts/run_comparators.sh            # the comparator; it needs bubblewrap
```

The library requires [`arw-stacks`](../arw-stacks), the folder beside this one. Through it, it uses
[`arw-density`](../arw-density), [`arw-monotonicity`](../arw-monotonicity) and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## Repository layout

| Folder or file | Content | Section of the text |
| --- | --- | --- |
| `HyperuniformD1/Statements.lean` | the definitions and the statement of Theorem 1.1 | 1 |
| `HyperuniformD1/Wired` | the limit, and the bounds in every finite domain | 1 |
| `HyperuniformD1/Common` | facts used by several parts (the two-sided stacks are in [`arw-stacks`](../arw-stacks)) | 3 |
| `HyperuniformD1/FirstBound` | the tail bound for every exponent above one half, on intervals | 3, 4 |
| `HyperuniformD1/Balanced`, `LimitFamily`, `Maps` | balanced inputs and the limiting family of interval responses | 5 |
| `HyperuniformD1/Paths` | interpolating paths and the coupling for separated inputs | 6 |
| `HyperuniformD1/Lengths` | positive fluctuations across scales | 7 |
| `HyperuniformD1/RunningMaxima` | the bounds on running maxima | 8 |
| `HyperuniformD1/Variance` | the reduction of the variance and the end of the proof | 9 |
| `HyperuniformD1/Assembly.lean`, `Main.lean` | the parts put together | |
| [`HyperuniformD1Audit/`](HyperuniformD1Audit/README.md) | three statements restated using only Mathlib | |
| `scripts/` | the checks run by the workflows | |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed Bou-Rabee.
Every proof is checked by the Lean kernel. [`formalization.yaml`](formalization.yaml) describes the formalization in a
standard form.

## Authors and citation

The Lean development is by **Ahmed Bou-Rabee**. The text is AI-generated and is cited as at the top of this page.

## License

Apache License 2.0; see [`LICENSE`](LICENSE). See also [`NOTICE`](NOTICE).
