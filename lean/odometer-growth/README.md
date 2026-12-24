# Growth of the odometer of the abelian sandpile, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/odometer-growth-ci.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/odometer-growth-ci.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/odometer-growth-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/odometer-growth-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. The statements follow this text:

> **AI-generated text, unverified.** *Subquadratic odometers and recurrence in random Abelian sandpiles.*
> [PDF](../../supplementary/abelian-sandpile/subquadratic.pdf). Produced with AI agents run by A. Bou-Rabee.
> Version of 20 December 2026.

**The model.** Put `η(x)` grains at each site `x` of `ℤ^d`, `d ≥ 2`; negative heights are allowed. A site with at least
`2d` grains may topple: it gives one grain to each neighbour. The *odometer* counts how often each site topples until
every site is stable.

**The question.** How fast does the odometer grow with the size of the box? Section 9.3 of the paper *Convergence of the
random Abelian sandpile* (Bou-Rabee, [2021](#references)) states a belief about random piles that are not stabilizable and
not close to a recurrent configuration: their odometers grow more slowly than the square of the side.

**What is proved.** Take a stationary ergodic random field of bounded integer heights. Exactly one of two things happens.
Either, almost surely, the odometer of the box of side `n` is `o(n²)`. Or, almost surely, inside every set of side of
order `n` the odometer is at least a constant times `n²` at all sites at distance of order `n` from the complement of the
set. In the second case the stabilized pile is recurrent except in a layer of thickness `o(n)` at the boundary. So if the
stabilized boxes are not almost surely close to recurrent in this sense, the growth is subquadratic, in every dimension `d ≥ 2`.
Nothing is assumed from the literature.

## The theorem

### Definitions

For a bounded set `W ⊂ ℝ^d` write `W_n = nW ∩ ℤ^d`, and let `Q_r = {x ∈ ℤ^d : |x|_∞ ≤ r}`. The Laplacian is
`Δf(x) = Σ_{y∼x} (f(y) − f(x))`, the sum over the `2d` neighbours of `x`.

**Two odometers.** For a finite set `A ⊂ ℤ^d`:

- `w_A` is the odometer when only the sites of `A` topple and grains that leave `A` are lost. The 2021 paper calls this
  the open boundary; the Lean files call it the sink.
- `v_A` is the odometer when only the grains in `A` are kept and the topplings take place in all of `ℤ^d`. The 2021 paper
  calls this the free boundary; the Lean files call it open. Write `v_n` for `v_{W_n}`.

The stabilized piles are `s_A = η + Δw_A` and `s'_A = 1_A η + Δv_A`.

**Burning test.** A pile `s` passes the test on a set `B` if every nonempty finite `D ⊂ B` has a site `x` with at least
as many grains `s(x)` as it has neighbours in `D`. On a finite set this is recurrence (result 8).

**Stabilizable.** `η` is stabilizable if, at every site, `w_{Q_n}` is eventually constant in `n`.

**Random field.** A stationary ergodic field with heights bounded by `M` is a probability law on configurations
`η : ℤ^d → ℤ` with three properties. At every `x`, `|η(x)| ≤ M` almost surely. The law is invariant under all
translations. Every translation invariant event has probability 0 or 1.

**The two alternatives.**

- `Subq(η)`: for every bounded `W` whose boundary has volume zero and every `ε > 0`, for all large `n`, `v_n(x) ≤ ε n²`
  at every `x`.
- `Quad_c(η)`: for all `L > 0` and `ε > 0`, for all large `n`, every set `A ⊂ Q_{Ln}` has `w_A(z) ≥ c ε² n²` at every
  `z ∈ A` at distance at least `εn`, in the maximum norm, from the complement of `A`.

**Close to recurrent.**

- `Rec(η)`: for every `ε` in `(0, 1)` and all large `n`, `s_{Q_n}` passes the burning test on the box of radius
  `(1 − ε)n`.
- `RecOpen(η)`: the same for `s'_{Q_n}`.
- `CloseCount_W(η)` counts sites instead. For every `κ > 0` and all large `n`, there is a set `R` of at most `κn^d` sites,
  all within distance `κn` of the boundary of `nW`, such that `s_{W_n}` passes the burning test on `W_n ∖ R`.
- `CloseCountOpen_W(η)`: the same for `s'_{W_n}`.

### The dichotomy and the question of the 2021 paper

**Theorem.** Let `d ≥ 2` and take a stationary ergodic field with bounded heights.

1. Exactly one of the following holds: `Subq(η)` almost surely; or there is a constant `c > 0` such that `Quad_c(η)`
   almost surely.
2. If it is not almost sure that `Rec(η)` holds, or not almost sure that `RecOpen(η)` holds, then `Subq(η)` almost surely.

The belief in Section 9.3 of the 2021 paper is about a sandpile with mean height between `d` and `2d − 1` which is not
stabilizable and not close to a recurrent configuration. Part 2 proves it, for either boundary condition, for stationary
ergodic fields of bounded integer heights. "Close to a recurrent configuration" is read here as `Rec`, or `RecOpen`: the
stabilized boxes are recurrent after a boundary layer of thickness `o(n)` is removed. Neither the mean height nor the
failure of stabilizability is needed.

### How the proof goes

The dichotomy is read off from one number. The library
[Random-Abelian-Sandpile](https://github.com/nitromannitol/Random-Abelian-Sandpile), a formalization of the 2021 paper,
contains two densities of recurrent functions and proves that they have a common zero `l` at the matrix `0`. If `l ≥ 0`,
the growth is subquadratic; if `l < 0`, it is at least quadratic. The rest of the proof of result 1 is deterministic.

1. *The case `l ≥ 0`.* For every ball, the slopes from above of all recurrent functions fill only a volume `o(n^d)`.
   Suppose `v_n` were at least a constant times `n²` at some site. Then it would have slopes of volume of order `n^d`,
   all touching at sites where `v_n` is at least half as high. Some of these sites lie in finitely many small balls inside `nW`, where
   `v_n` is a recurrent function and the volume is `o(n^d)`. The others lie near the boundary of `nW`, where there are
   few sites and each has slopes of bounded volume.
2. *The case `l < 0`.* For every ball, take all nonnegative stabilizing functions minus a paraboloid with Laplacian `l`.
   Their slopes from below fill only a volume `o(n^d)`. Suppose `w_A` were too small at depth `εn`. On a ball of radius
   `εn/2`, the paraboloid minus `w_A` would then exceed its boundary values in the middle by a multiple of `ε²n²`. This
   gives slopes of volume of order `n^d`.
3. *Recurrence.* A set of sites which have all toppled passes the burning test. Under `Quad_c` every site at depth `εn`
   topples, once `n` is large. The sites of `nW` which are not that deep lie near its boundary, and there are few of them.

## The main theorems in Lean

The statements are in [`OdometerGrowth/Statements.lean`](OdometerGrowth/Statements.lean); those on `CloseCount` are in
[`OdometerGrowth/CloseCount.lean`](OdometerGrowth/CloseCount.lean). All names are in the namespace `OdometerGrowth`.

| Result | Lean statement | Lean theorem |
|---|---|---|
| 1. Exactly one of the two | `TheoremTwo` | `theoremTwo` |
| 2. They exclude each other | `Exclusive` | `exclusive` |
| 3. The interior is recurrent | `InteriorRecurrent` | `interiorRecurrent` |
| 4. A layer of thickness `o(n)` | `Trimming` | `trimming` |
| 5. Not close to recurrent | `SubqOfNotRec` | `subqOfNotRec` |
| 6. Closeness counted in sites | `CloseCountOfQuad` | `closeCount_of_quad` |
| 7. Its consequence | `SubqOfNotCloseCount` | `subq_of_not_closeCount` |
| 8. The burning test is recurrence | (stated with the theorem) | `burnTest_iff_recurrent` |
| 9. Independent heights in the plane | `TheoremOne` | `theoremOne` |
| 10. Uniform limit | `RoundedLimit` | `roundedLimit` |
| 11. Counts of topplings | `SinkIsCount`, `OpenIsCount` | `sinkIsCount`, `openIsCount` |
| 12. Constant examples | `ConstantHeight`, `ConstantFull` | `constantHeight`, `constantFull` |

The dichotomy reads as follows in Lean:

```lean
def TheoremTwo : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (P : Measure (Config d)) (M : ℤ), IsErgodicField P M →
    Xor (∀ᵐ η ∂P, Subq η) (∃ c : ℝ, 0 < c ∧ ∀ᵐ η ∂P, Quad c η)
```

## All numbered results

**1. Exactly one of the two.** For every `d ≥ 2` and every stationary ergodic field with bounded heights, exactly one of
the following holds: (i) `Subq(η)` almost surely; (ii) there is a constant `c > 0` such that `Quad_c(η)` almost surely.

**2. They exclude each other.** For every `d ≥ 2`, every configuration `η` and every `c > 0`: if `Quad_c(η)` then
`Subq(η)` does not hold.

**3. The interior is recurrent.** Let `d ≥ 2`, let `η` be any configuration and let `c > 0` with `Quad_c(η)`. Then
`Rec(η)` and `RecOpen(η)` hold. Moreover, for all `L > 0`, `ε > 0` and all large `n`, for every `A ⊂ Q_{Ln}`, both `s_A`
and `s'_A` pass the burning test on the set of sites of `A` at distance at least `εn` from the complement of `A`.

**4. A layer of thickness `o(n)` is enough.** Let `d ≥ 2`, let `P` be any probability law on configurations and let
`c > 0` with `Quad_c(η)` almost surely. Then there is a deterministic sequence `k_n = o(n)` such that almost surely, for
every `L > 0` and all large `n`, the following holds for every `A ⊂ Q_{Ln}`. Both `s_A` and `s'_A` pass the burning test
on the set of sites of `A` at distance more than `k_n` from the complement of `A`.

**5. Not close to recurrent.** For every `d ≥ 2` and every stationary ergodic field with bounded heights: if it is not
almost sure that `Rec(η)` holds, or not almost sure that `RecOpen(η)` holds, then `Subq(η)` almost surely.

**6. Closeness counted in sites, from quadratic growth.** For every `d ≥ 2`, every `η` and `c > 0` with `Quad_c(η)`, and
every bounded `W` whose boundary has volume zero: `CloseCount_W(η)` and `CloseCountOpen_W(η)` hold.

**7. Its consequence.** Let `d ≥ 2` and take a stationary ergodic field with bounded heights. If it is not almost sure
that `CloseCount_W(η)` and `CloseCountOpen_W(η)` hold for every bounded `W` whose boundary has volume zero, then
`Subq(η)` almost surely.

**8. The burning test is recurrence.** For every `d ≥ 1`, every finite `A ⊂ ℤ^d` and every pile `s`: `s` passes the
burning test on `A` if and only if it is recurrent on `A` in the sense of the 2021 paper, as the library
[Random-Abelian-Sandpile](https://github.com/nitromannitol/Random-Abelian-Sandpile) reads that definition.

**9. Independent heights in the plane.** Let `d = 2` and let the heights be independent, identically distributed and
bounded, with mean in `[2, 3]`. If almost surely `η` is not stabilizable and `Rec(η)` does not hold, then `Subq(η)` almost
surely.

**10. Uniform limit.** For every `d ≥ 2`, every `η` with `Subq(η)`, every bounded `W` whose boundary has volume zero, and
every choice of lattice points `ρ_n(y)`, `y ∈ ℝ^d`: `v_n(ρ_n(y)) / n²` tends to 0 uniformly in `y`.

**11. The odometers are counts of topplings.** For every configuration and every finite `A`, `w_A` (for `d ≥ 1`) and `v_A`
(for `d ≥ 2`) are the counts of a finite legal sequence of topplings with a stable result. They are also the least
stabilizing functions of their kind.

**12. Two constant examples.** For every `d ≥ 2`: the constant height `d` is stable, passes the burning test on every set,
satisfies `Rec` and satisfies `Subq`; the constant height `2d` satisfies `Quad_c` for some `c > 0`.

## Corrections

- The 2021 paper asks for recurrence after removing "an o(n^2) portion of the boundary". A layer of thickness `o(n)` is
  meant, and `Rec` and `RecOpen` say this.
- Recurrent functions enter through the corrected form of Theorem 9.2 of the 2021 paper that Random-Abelian-Sandpile
  proves (correction C13 there). They are used here and are not a result of this folder.

## Scope

- Result 9 does not say that a field with its hypotheses exists. Its hypotheses on the mean and on stabilizability are not
  used in the proof.
- The constant `c` is not explicit, and there is no rate in the subquadratic case.
- The dichotomy (results 1, 5, 7 and 9) is proved for bounded heights only.
- Lean proves some statements that the text does not have: results 6 and 7, and the constant height `2d` in result 12. In
  results 3 and 4 the text has the burning test for the piles `s'_A` for cut-off boxes, balls and dilates of bounded sets;
  Lean has it for arbitrary sets `A`.
- The proof in Lean is not that of the text. It rests on the two densities of recurrent functions from
  Random-Abelian-Sandpile. The text works with a single limiting volume of slopes.

## Checking the proofs

- The library has no `sorry`, and every theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
- [`OdometerGrowthAudit/`](OdometerGrowthAudit/README.md) restates the theorems using only Mathlib, for
  [leanprover/comparator](https://github.com/leanprover/comparator). To check what the results say, it is enough to read
  the definitions and `Challenge.lean` there.
- Result 8 speaks of a definition of another library, so the comparator does not cover it.
- No person has yet checked the proof or compared the Lean statements with the 2021 paper.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get
lake build
python3 -I scripts/forbidden.py OdometerGrowth   # no sorry, axiom, native_decide or unsafe
python3 -I scripts/check_axioms.py               # the axioms of every theorem
python3 -I scripts/check_pair.py                 # challenge and solution state the same theorems
```

The comparator run is described in [`OdometerGrowthAudit/README.md`](OdometerGrowthAudit/README.md).

The library is built on [Mathlib](https://github.com/leanprover-community/mathlib4) and on three more libraries:

| Library | Commit | Modules used |
|---|---|---|
| [Random-Abelian-Sandpile](https://github.com/nitromannitol/Random-Abelian-Sandpile) | `2b5dd9ac523d` | 308 |
| [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) | `0b1a0e62b55d` | 117 |
| [FPP-Geodesics](https://github.com/nitromannitol/FPP-Geodesics) | `9e730be7ed4d` | 1 |

Lake also fetches FPP-variance and EllipticRegularityLean, on which these libraries depend; no module of theirs is
imported here.

## Repository layout

```text
OdometerGrowth.lean      the root module
OdometerGrowth/
  Statements.lean        the definitions and the statements
  CloseCount.lean        results 6, 7 and 8: definitions, statements and proofs
  MainTheorems.lean      results 1, 5 and 9
  ...                    the other results and the steps of the proof
OdometerGrowthAudit/     the statements with Mathlib only, for the comparator
scripts/                 the checks named above and the comparator run
```

## How this was built

The proof and the Lean code of this library were written with AI assistance, using models from Anthropic (Claude), under
the direction of Ahmed Bou-Rabee. Every proof is checked by the Lean kernel.

## Authors and citation

The Lean library is by **Ahmed Bou-Rabee**. The text named at the top was written by AI models and has no author; cite it
as shown there.

### References

- A. Bou-Rabee, *Convergence of the random Abelian sandpile*, Ann. Probab. 49 (2021), 3168–3196,
  [arXiv:1909.07849v2](https://arxiv.org/abs/1909.07849v2).

## License

Apache 2.0, see [`LICENSE`](LICENSE).
