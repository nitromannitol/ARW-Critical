# Sublinear number variance on the line, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity-d1.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity-d1.yml)
[![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity-d1-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-hyperuniformity-d1-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It formalizes Theorems 1.1 and 1.2 of this text, the
fluctuations of the number of particles in dimension one and the limit in every dimension:

> **AI-generated text, unverified.** *Sublinear number variance for stationary activated random walk on the line.*
> [PDF](../../results/03-hyperuniformity-in-one-dimension/hyperuniformity.pdf),
> [source](../../results/03-hyperuniformity-in-one-dimension/hyperuniformity.tex), at commit
> `e294144055a882bf11858ae791358c2bd2fd735d`.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

## What is proved

The model is activated random walk on `ℤ` with simple symmetric nearest-neighbour jumps at rate 1 and a constant sleep
rate `λ ∈ (0, ∞)`. For a finite set `V`, particles that leave `V` are removed, and `π_V` is the law of the sleeping
configuration left after stabilizing one active particle at every site of `V` (defined through the jump chain). Let `π`
be the limit of the laws `π_V` as `V` grows, and `N_n` the number of particles in `{1, ..., n}`. That `π_V` is the only
stationary law of the driven chain on a nonempty finite `V` is
[`ArwDensity.driven_stationary`](../arw-density/ArwDensity/Driven.lean); it is proved there and is not checked by the
comparator of this folder.

For every sleep rate `λ > 0` there are `β ∈ (0, 1/2)` and `C < ∞` such that for every `n ≥ 1`

```
Var_π(N_n) ≤ C n^{2β}.
```

Conjecture 26 of L. Levine and V. Silvestri ([arXiv:2306.01698v2](https://arxiv.org/abs/2306.01698v2)) asks that, under
the stationary law on `ℤ^d`, the variance of the number of particles in `[1, L]^d` be `O(L^α)` for some `α < d`. The
bound above is for `d = 1`, with `α = 2β`.

The weaker statement `Var_π(N_n) / n → 0` as `n → ∞`, that the variance grows slower than the length, is stated too.

## The statements in Lean

All of these are proved without hypotheses.

| Declaration | What it says |
| --- | --- |
| `ArwHyper.Wired.fluctuations_closed : Fluctuations` | On `ℤ`: the number of particles in an interval of length `n` differs from `ρ_c n` by more than `t n^β` with probability at most `C exp(-c t)`, with `β < 1/2`, under `π_V` in every finite `V` that contains the interval and under `π`; its variance is at most `C n^{2β}` under both (Theorem 1.1) |
| `ArwHyper.Wired.wired_closed : LimitTheorem ∧ FirstBound ∧ CritTwoAll ∧ FluctTheorem` | `LimitTheorem`: in every dimension, the laws `π_V` converge along every exhaustion to one translation-invariant probability measure (Theorem 1.2). `FluctTheorem`: Theorem 1.1, centred at the density of the limit. `FirstBound`: the tail bounds at every exponent above one half. `CritTwoAll`: a bound at one exponent below one half gives the tail bounds at every larger exponent below one half |
| `ArwHyper.hyperuniform_closed : Hyperuniform` | `Var_π(N) / n → 0` for the sites `{0, ..., n - 1}` |

The first two are in [`HyperuniformD1/Wired/Main.lean`](HyperuniformD1/Wired/Main.lean), the third in
[`HyperuniformD1/Main.lean`](HyperuniformD1/Main.lean). The statements are in
[`HyperuniformD1/Statements.lean`](HyperuniformD1/Statements.lean) and
[`HyperuniformD1/Wired/Statements.lean`](HyperuniformD1/Wired/Statements.lean); `IsWiredLimit` is the definition of
[`arw-density`](../arw-density).

## What the audit covers

The audit in [`HyperuniformD1Audit/`](HyperuniformD1Audit/README.md) is smaller than the library. It states with Mathlib
only, and [leanprover/comparator](https://github.com/leanprover/comparator) checks:

* the limit of the laws on the intervals `{-N, ..., N}` exists;
* under that limit, `Var(N_n) ≤ C n^{2β}` with `β < 1/2`;
* under that limit, `Var(N_n) / n → 0`.

The exponential tail bounds, the bounds in finite domains, intervals other than `{1, ..., n}`, the convergence along
every exhaustion and the dimensions two and more of Theorem 1.2 are in the library and are not part of the audit.

## What differs from the text

* `π_V` is defined through the jump chain. The process in continuous time is not formalized.
* The statements are about every `μ` with `IsWiredLimit`; there is one. That definition takes the limit along all finite
  sets ordered by inclusion.
* An exhaustion (`Exhausts`) is a sequence of finite sets in which every site is eventually; it need not increase.

The fluctuation bounds are for dimension one, for this walk, for a sleep rate that does not depend on the site and for
wired ends.

## Literature

No statement from the literature is a hypothesis of any theorem named above.

## Where to read

| Folder or file | Content | Section of the text |
| --- | --- | --- |
| `HyperuniformD1/Statements.lean` | the definitions and the statement | 1 |
| `HyperuniformD1/Common` | facts used by several parts (the two-sided stacks are in [`arw-stacks`](../arw-stacks)) | 3 |
| `HyperuniformD1/FirstBound` | the tail bound for every exponent above one half, on intervals | 3, 4 |
| `HyperuniformD1/Balanced`, `LimitFamily`, `Maps` | balanced inputs and the limiting family of interval responses | 5 |
| `HyperuniformD1/Paths` | interpolating paths and the coupling for separated inputs | 6 |
| `HyperuniformD1/Lengths` | positive fluctuations across scales | 7 |
| `HyperuniformD1/RunningMaxima` | the bounds on running maxima | 8 |
| `HyperuniformD1/Variance` | the reduction of the variance and the end of the proof | 9 |
| `HyperuniformD1/Assembly.lean`, `Main.lean` | the parts put together | |
| `HyperuniformD1/Wired` | the limit, and the bounds in every finite domain | 1 |
| [`HyperuniformD1Audit/`](HyperuniformD1Audit/README.md) | three statements restated using only Mathlib | |

`./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
library proves the statements of the audit. These theorems use only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Libraries used

[`arw-stacks`](../arw-stacks) as a path requirement, and through it [`arw-density`](../arw-density),
[`arw-monotonicity`](../arw-monotonicity) and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`. Mathlib at `065356127b1d`.

## How this was made

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude). No person has read the
argument, and no person has yet compared the Lean statements with the text or with the literature.

## Build

Lean `leanprover/lean4:v4.35.0-rc2`. From this folder:

```bash
lake exe cache get
lake build HyperuniformD1 ArwStacks
python3 -I scripts/check_axioms.py
```

## Licence

Apache 2.0, see `LICENSE`. See also `NOTICE`.
