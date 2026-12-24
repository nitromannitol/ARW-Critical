# Number fluctuations of the one-dimensional stochastic sandpile, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-paired-d1.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-paired-d1.yml)
[![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-paired-d1-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-paired-d1-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It formalizes the main theorems of this text:

> **AI-generated text, unverified.** *Subdiffusive number fluctuations for the one-dimensional stochastic sandpile.*
> [PDF](../../results/03-hyperuniformity-in-one-dimension/paired.pdf),
> [source](../../results/03-hyperuniformity-in-one-dimension/paired.tex), at commit
> `e294144055a882bf11858ae791358c2bd2fd735d`.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

## The model

The sites are `{1, ..., n}`. A site with at least two particles topples: two particles leave it, each to a uniformly
random nearest neighbour, independently; a particle which leaves the interval is removed. The driven chain adds one
particle at a uniformly random site and stabilizes. `π_n` is its stationary law and `N_I` is the number of particles
of a stable configuration in the interval `I`. `ρ` is the critical density on `ℤ`: the supremum of the Poisson means
of the initial particle numbers at which the origin topples finitely often.

## The theorems

The statements, over Mathlib alone, are in [`PairedD1Audit/Challenge.lean`](PairedD1Audit/Challenge.lean), with the
definitions in [`PairedD1Audit/Vocabulary.lean`](PairedD1Audit/Vocabulary.lean). Constants are positive and do not
depend on `n`, on the interval or on `t`.

| Theorem | Statement | Text |
| --- | --- | --- |
| `exists_unique_stationary` | for `n ≥ 1` the driven chain has exactly one stationary law | l.73 |
| `full_interval` | `π_n(abs(N - ρn) > t n^β) ≤ C exp(-ct)` for `t ≥ 1`, with `N` the number on the whole interval and some `β < 1/2` | Theorem 1.1 |
| `density` | for every `δ > 0`, `π_n(abs(N/n - ρ) > δ) ≤ C exp(-cn)` | section 2 |
| `near_endpoint` | the bound of `full_interval` for an interval of length `m` within distance `m^K` of an endpoint | section 8 |
| `avalanche_reach` | a particle added at site `1` reaches site `j + 1` with probability at most `C (j + 1)^(-γ)` | section 10 |
| `window_le` | `π_n(pattern on a window of length m lies in E) ≤ C m π_m(E)^α` | section 11 |
| `every_interval` | every interval of length `m`, wherever it lies: `π_n(abs(N_I - ρm) > t m^β) ≤ C exp(-ct)` and `Var(N_I) ≤ C m^(2β)`, with `β < 1/2` | section 11 |

The theorems have no hypotheses.

## Where the proofs differ from the text

* Full windows. At l.1945 the text uses `ρ < 1`, from the literature, to show that a long window is rarely full. Here
  that bound is proved directly, in `PairedD1/FullWindows`, and `ρ < 1` is not used.
* Exit displacement, l.1982-1987. The text uses one joint martingale. Here each walk is stopped at its own site. The
  statement is the same.

## What is not proved here

* That `ρ < 1` or that `ρ > 0`. If there were fixation at arbitrarily large means, `ρ` as defined in Lean would be `0`.
* Fixation in continuous time. `ρ` is defined with stacks of directions.
* The exact sampling of `π_n` of l.73 is not among the stated theorems.
* Dimensions two and more.

## Where to read

| Folder or file | Content | Section of the text |
| --- | --- | --- |
| `PairedD1/Headline.lean` | the statements in the form of the library | 1 |
| `PairedD1/Chain` | the driven chain, its stationary law, signed stacks | 2 |
| `PairedD1/Density`, `Identification` | concentration around a limiting density, and that density is `ρ` | 2 |
| `PairedD1/Common` | responses of intervals and the statements of the limiting family, for a general model of stacks | 3, 4 |
| `PairedD1/FirstBound` | signed sampling on intervals and the first bound | 3 |
| `PairedD1/Balanced`, `LimitFamily` | balanced inputs and the limiting family of responses | 4 |
| `PairedD1/Paths`, `Maps` | interpolating paths and separation of input ranges | 5 |
| `PairedD1/Lengths` | lengths with positive response fluctuations | 6 |
| `PairedD1/RunningMaxima` | conditional bounds for locations of running maxima | 7 |
| `PairedD1/Variance` | variance reduction | 8 |
| `PairedD1/Tails`, `Gaps` | centring at `ρn`, the coupling across gaps when the bits are dependent, the end of Theorem 1.1 | 3, 8 |
| `PairedD1/FullWindows` | long windows are rarely full | 10 |
| `PairedD1/Parity` | parities of excursions | 9 |
| `PairedD1/Avalanche` | the avalanche from an endpoint | 10 |
| `PairedD1/Uniform` | every interval, wherever it lies | 11 |
| [`PairedD1Audit/`](PairedD1Audit/README.md) | the theorems restated using only Mathlib | |

`./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
library proves the statements of the audit. The theorems use only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

The parts common with activated random walk are those of
[`arw-hyperuniformity-d1`](../arw-hyperuniformity-d1) with the sleep rate replaced by a model of the stacks; `NOTICE`
lists them. Comments in those files keep the line and section numbers of the text of that folder. Elsewhere "l." refers
to `paired.tex`.

## Libraries used

[`arw-stacks`](../arw-stacks), [`arw-point-source`](../arw-point-source) and
[`arw-thermodynamic`](../arw-thermodynamic) as path requirements, and through them [`arw-density`](../arw-density),
[`arw-monotonicity`](../arw-monotonicity) and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`. Mathlib at `065356127b1d`.

## How this was made

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude). No person
has read the argument, and no person has yet compared the Lean statements with the text or with the literature.

## Build

Lean `leanprover/lean4:v4.35.0-rc2`. From this folder:

```bash
lake exe cache get
lake build
python3 -I scripts/check_axioms.py
```

## Licence

Apache 2.0, see `LICENSE`. See also `NOTICE`.
