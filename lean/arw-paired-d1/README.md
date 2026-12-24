# Number fluctuations of the one-dimensional stochastic sandpile

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-paired-d1.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-paired-d1.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-paired-d1-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-paired-d1-comparator.yml)

A Lean 4 formalization of the main theorems of this text:

> **AI-generated text, unverified.** *Subdiffusive number fluctuations for the one-dimensional stochastic sandpile.*
> [PDF](../../results/03-hyperuniformity-in-one-dimension/paired.pdf),
> [source](../../results/03-hyperuniformity-in-one-dimension/paired.tex).

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

The stochastic sandpile adds particles at random to an interval, and crowded sites throw off particles at random until no
site is crowded. In the long run the number of particles in an interval of length `m` is close to a constant `ρ` times `m`.
For independent sites the error would be of order `m^(1/2)`. This folder proves that here it is of order at most `m^β` for
some `β < 1/2`, for every interval, wherever it lies. Nothing is assumed from the literature.

## The theorems

### The model

The sites are `{1, …, n}`, and each holds a number of particles. A site with at least two particles *topples*: two
particles leave it, and each jumps to the left or right neighbour with probability `1/2`, independently. A particle that
leaves the interval is removed. A configuration is *stable* if every site holds at most one particle. To *stabilize* a
configuration is to topple until it is stable.

The *driven chain* moves between stable configurations. One step adds a particle at a uniformly random site and
stabilizes. Its stationary law is written `π_n`. For an interval `I` of sites, `N_I` is the number of particles in `I`.

The *critical density* `ρ` belongs to the same system on all of `ℤ`. Start with independent Poisson numbers of particles of
mean `r` at the sites. Say that `r` *fixates* if almost surely the number of topplings of the origin is bounded, over all
finite sequences of allowed topplings. Then `ρ` is the supremum of the means `r` that fixate.

### The statements

All constants are positive. They do not depend on `n`, on the place of the interval or on `t`.

**1. The stationary law.** For every `n ≥ 1` the driven chain has exactly one stationary law.

**2. The whole interval.** There are `β ∈ (0, 1/2)`, `c` and `C` such that, for all `n ≥ 1` and `t ≥ 1`,

```text
π_n( |N_[1,n] − ρ n| > t n^β ) ≤ C exp(−c t).
```

**3. The density.** For every `δ > 0` there are `c` and `C`, which depend on `δ`, such that, for all `n ≥ 1`,

```text
π_n( |N_[1,n] / n − ρ| > δ ) ≤ C exp(−c n).
```

**4. Intervals near an endpoint.** For every `K` there are `β ∈ (0, 1/2)`, `c` and `C`, which depend on `K`, with the
following property. The bound of item 2 holds for every interval of length `m ≥ 1` whose distance to the nearer endpoint
is at most `m^K`, with `m` in place of `n`.

**5. Avalanches.** Add a particle at site `1` of a stationary configuration and stabilize. There are `γ` and `C` such that
a particle jumps to site `j + 1` with probability at most `C (j + 1)^(−γ)`, for all `1 ≤ j < n`.

**6. A window against an interval of its own.** There are `α` and `C` such that, for every window of `m ≥ 1` consecutive
sites in `{1, …, n}` and every set `E` of patterns on `m` sites,

```text
π_n( the pattern on the window is in E ) ≤ C m π_m(E)^α.
```

**7. Every interval.** There are `β ∈ (0, 1/2)`, `c` and `C` such that, for every interval `I ⊂ {1, …, n}` of length
`m ≥ 1` and every `t ≥ 1`,

```text
π_n( |N_I − ρ m| > t m^β ) ≤ C exp(−c t)   and   Var(N_I) ≤ C m^(2β).
```

### Why this model is different

[Activated random walk](../arw-hyperuniformity-d1) has bounds of the same kind on the line. That model preserves stochastic
order: with more particles at the start, or on a larger set of sites, the final configuration is larger in law. The text
points out that the stochastic sandpile does not have this property. Here the proof of items 6 and 7 rests on the bound
for avalanches in item 5.

## The main theorems in Lean

Each theorem is stated with Mathlib alone in [`PairedD1Audit/Challenge.lean`](PairedD1Audit/Challenge.lean), and proved
from the library in [`PairedD1Audit/Solution.lean`](PairedD1Audit/Solution.lean). They have no hypotheses.

| Item | Lean declaration | Text |
| --- | --- | --- |
| 1 | `exists_unique_stationary` | Section 1, before Theorem 1.1 |
| 2 | `full_interval` | Theorem 1.1 |
| 3 | `density` | Proposition 2.3 with Theorem 2.4 |
| 4 | `near_endpoint` | Corollary 8.5 |
| 5 | `avalanche_reach` | Theorem 10.1 |
| 6 | `window_le` | Theorem 11.2, the bound for every event |
| 7 | `every_interval` | Theorem 11.2, the bounds for every interval |

Item 7 reads:

```lean
theorem every_interval :
    ∃ β c C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
      ∀ n m a : ℕ, 1 ≤ m → a + m ≤ n → ∀ p : (Fin n → Bool) → ℝ, IsStationary p →
        (∀ t : ℝ, 1 ≤ t →
          prob p {y | t * (m : ℝ) ^ β < |count a m y - rho * m|} ≤ C * Real.exp (-(c * t))) ∧
        var p (count a m) ≤ C * (m : ℝ) ^ (2 * β)
```

**How to read it.**

* The definitions are in [`PairedD1Audit/Vocabulary.lean`](PairedD1Audit/Vocabulary.lean).
* `Fin n` numbers the sites from `0`, so the index `i` is the site `i + 1`. `count a m y` is the number of particles of
  the configuration `y` at the indices `a, …, a + m − 1`.
* `p` is any stationary law of the driven chain. By item 1 there is exactly one, so `p` is `π_n`.
* `prob p E` is the probability of `E` under `p`, `var` is the variance, and `rho` is `ρ`.
* The Lean chain topples the leftmost site that holds at least two particles.

The same statements in the terms of the library are in [`Headline.lean`](PairedD1/Headline.lean). Items 1 to 4 are proved
together as `ArwPaired.tails_closed`, and items 6 and 7 as `ArwPaired.unif_closed`, in
[`MainTheorems.lean`](PairedD1/MainTheorems.lean).

## Differences from the text

* **Full windows.** Section 10 of the text uses `ρ < 1`, from the literature, to show that a long window is rarely full.
  Here that bound is proved directly, in `PairedD1/FullWindows`, and `ρ < 1` is not used.
* **Exit displacement.** Section 10 of the text uses one martingale for all walks together. Here each walk is stopped at
  its own site. The statement is the same.

## Scope

* **The value of `ρ`.** It is not proved here that `ρ < 1` or that `ρ > 0`. If the fixating means were unbounded, `ρ` as
  defined in Lean would be `0`.
* **Continuous time.** `ρ` is defined with a sequence of random directions at every site and finite sequences of
  topplings. That this is fixation of the system in continuous time is not formalized.
* **Exact sampling.** The text recalls a way to sample `π_n` exactly, due to Campailla and Forien. It is not among the
  theorems stated here.
* **Dimension.** Nothing is proved in dimensions two and more.
* **Constants.** No values are given for the exponents or the constants.

## Checking the proofs

* **No `sorry`.** The library has none. The audit file `Challenge.lean` contains one intentional `sorry` for each
  statement.
* **Standard axioms only.** The theorems use only `propext`, `Classical.choice` and `Quot.sound`.
* **Independent check of the statements.** [`PairedD1Audit/`](PairedD1Audit/README.md) states all seven theorems using only
  Mathlib. [leanprover/comparator](https://github.com/leanprover/comparator) checks that the library proves them.
* **Continuous integration.** The **CI** workflow builds the library without warnings and checks the axioms. The
  **Comparator audit** workflow runs the comparator.
* No person has read the argument, and no person has yet compared the Lean statements with the text or with the
  literature.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get                    # prebuilt Mathlib
lake build                            # the library
python3 -I scripts/check_axioms.py    # the axioms of every theorem
./scripts/run_comparators.sh          # the comparator; it needs bubblewrap
```

The library requires three folders beside this one: [`arw-stacks`](../arw-stacks),
[`arw-point-source`](../arw-point-source) and [`arw-thermodynamic`](../arw-thermodynamic). Through them it uses
[`arw-density`](../arw-density), [`arw-monotonicity`](../arw-monotonicity) and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## Repository layout

| Folder or file | Content | Section of the text |
| --- | --- | --- |
| `PairedD1/Headline.lean` | the statements in the terms of the library | 1 |
| `PairedD1/Chain` | the driven chain, its stationary law, signed stacks | 2 |
| `PairedD1/Density`, `Identification` | concentration around a limiting density, and that density is `ρ` | 2 |
| `PairedD1/Common` | responses of intervals and the statements of the limiting family, for a general model of stacks | 3, 4 |
| `PairedD1/FirstBound` | signed sampling on intervals and the bound for exponents above one half | 3 |
| `PairedD1/Balanced`, `LimitFamily` | balanced inputs and the limiting family of responses | 4 |
| `PairedD1/Paths`, `Maps` | interpolating paths and separation of input ranges | 5 |
| `PairedD1/Lengths` | lengths with positive response fluctuations | 6 |
| `PairedD1/RunningMaxima` | conditional bounds for locations of running maxima | 7 |
| `PairedD1/Variance` | variance reduction | 8 |
| `PairedD1/Tails`, `Gaps` | centring at `ρ n`, the coupling across gaps, the end of Theorem 1.1 | 3, 8 |
| `PairedD1/Parity` | parities of excursions | 9 |
| `PairedD1/FullWindows` | long windows are rarely full | 10 |
| `PairedD1/Avalanche` | the avalanche from an endpoint | 10 |
| `PairedD1/Uniform` | every interval, wherever it lies | 11 |
| [`PairedD1Audit/`](PairedD1Audit/README.md) | the seven theorems stated using only Mathlib | |
| `scripts/` | the checks run by the workflows | |

The parts common with activated random walk are changed copies of files of
[`arw-hyperuniformity-d1`](../arw-hyperuniformity-d1), with the sleep rate replaced by a model of the stacks.
[`NOTICE`](NOTICE) lists them. Comments in those files keep the numbering of the text of that folder.

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed Bou-Rabee.
Every proof is checked by the Lean kernel. [`formalization.yaml`](formalization.yaml) describes the formalization in a
standard form.

## Authors and citation

The Lean development is by **Ahmed Bou-Rabee**. The text is AI-generated and is cited as at the top of this page.

## License

Apache License 2.0; see [`LICENSE`](LICENSE). See also [`NOTICE`](NOTICE).
