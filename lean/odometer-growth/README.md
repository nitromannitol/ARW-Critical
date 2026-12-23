# Growth of the odometer of the abelian sandpile, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/odometer-growth-ci.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/odometer-growth-ci.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/odometer-growth-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/odometer-growth-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee.

**The model.** Put `η(x)` grains at each site `x` of `ℤ^d`, `d ≥ 2`; negative heights are allowed. A site with at least `2d`
grains may topple: it gives one grain to each neighbour. The *odometer* counts how often each site topples until every site is
stable.

**The question.** How fast does the odometer grow with the size of the box? The 2021 paper *Convergence of the random Abelian
sandpile* states a belief about piles which are not stabilizable and not close to a recurrent configuration: their odometers
grow slower than the square of the side.

**What is proved.** For a stationary ergodic field of bounded integer heights exactly one of two things happens: almost surely
the odometer of the box of side `n` is `o(n²)`, or every site at distance of order `n` inside a set of side of order `n` has an
odometer of order `n²`. In the second case the stabilized pile is recurrent except in a layer of thickness `o(n)` at the
boundary. So if the stabilized boxes are not almost surely close to recurrent in this sense, the growth is subquadratic, in every
dimension `d ≥ 2`. Lean checks every proof, and nothing is assumed from the literature.

## The results

### Definitions

For a bounded set `W ⊂ ℝ^d` write `W_n = nW ∩ ℤ^d`, and let `Q_r = {x ∈ ℤ^d : |x|_∞ ≤ r}`.

**Two odometers.** For a finite set `A ⊂ ℤ^d`:

- `w_A` is the odometer when only the sites of `A` topple and grains that leave `A` are lost. The 2021 paper calls this the open
  boundary; the Lean files call it the sink.
- `v_A` is the odometer when only the grains in `A` are kept and the topplings take place in all of `ℤ^d`. The 2021 paper calls
  this the free boundary; the Lean files call it open. Write `v_n` for `v_{W_n}`.

Both are counts of a finite legal sequence of topplings with a stable result, and both are the least stabilizing functions of
their kind (result 11). The stabilized piles are `s_A = η + Δw_A` and `s'_A = 1_A η + Δv_A`.

**Burning test.** A pile `s` passes the test on a set `B` if every nonempty finite `D ⊂ B` has a site `x` with at least as many
grains `s(x)` as it has neighbours in `D`.

**Stabilizable.** `η` is stabilizable if, at every site, `w_{Q_n}` is eventually constant in `n`.

**Random field.** A stationary ergodic field with heights bounded by `M` is a probability law `P` on configurations
`η : ℤ^d → ℤ` with `|η(x)| ≤ M` almost surely at every `x`, invariant under all translations, and such that every translation
invariant event has probability 0 or 1.

**The two alternatives.**

- `Subq(η)`: for every bounded `W` whose boundary has volume zero and every `ε > 0`, for all large `n`, `v_n(x) ≤ ε n²` at
  every `x`.
- `Quad_c(η)`: for all `L > 0` and `ε > 0`, for all large `n`, every set `A ⊂ Q_{Ln}` has `w_A(z) ≥ c ε² n²` at every `z ∈ A`
  at distance at least `εn`, in the maximum norm, from the complement of `A`.

**Close to recurrent.**

- `Rec(η)`: for every `ε` in `(0, 1)` and all large `n`, `s_{Q_n}` passes the burning test on the box of radius `(1 − ε)n`.
- `RecOpen(η)`: the same for `s'_{Q_n}`.
- `CloseCount_W(η)` counts sites instead: for every `κ > 0` and all large `n`, there is a set `R` of at most `κn^d` sites, all
  within distance `κn` of the boundary of `nW`, such that `s_{W_n}` passes the burning test on `W_n ∖ R`. `CloseCountOpen_W(η)`
  is the same for `s'_{W_n}`.

### The dichotomy

**1. Exactly one of the two.** For every `d ≥ 2` and every stationary ergodic field with bounded heights, exactly one of the
following holds: (i) `Subq(η)` almost surely; (ii) there is a constant `c > 0` such that `Quad_c(η)` almost surely.

**2. They exclude each other.** For every `d ≥ 2`, every configuration `η` and every `c > 0`: if `Quad_c(η)` then `Subq(η)` does
not hold.

### The quadratic case

**3. The interior is recurrent.** For every `d ≥ 2`, every configuration `η` and every `c > 0` with `Quad_c(η)`: `Rec(η)` and
`RecOpen(η)` hold, and for all `L > 0`, `ε > 0` and all large `n`, for every `A ⊂ Q_{Ln}`, both `s_A` and `s'_A` pass the burning
test on the set of sites of `A` at distance at least `εn` from the complement of `A`.

**4. A layer of thickness `o(n)` is enough.** For every `d ≥ 2`, every probability law `P` on configurations and every `c > 0`
with `Quad_c(η)` almost surely, there is a deterministic sequence `k_n = o(n)` such that almost surely, for every `L > 0` and all
large `n`, for every `A ⊂ Q_{Ln}`, both `s_A` and `s'_A` pass the burning test on the set of sites of `A` at distance more than
`k_n` from the complement of `A`.

### The subquadratic case

**5. Not close to recurrent.** For every `d ≥ 2` and every stationary ergodic field with bounded heights: if it is not almost
sure that `Rec(η)` holds, or not almost sure that `RecOpen(η)` holds, then `Subq(η)` almost surely.

**6. Closeness counted in sites, from quadratic growth.** For every `d ≥ 2`, every `η` and `c > 0` with `Quad_c(η)`, and every
bounded `W` whose boundary has volume zero: `CloseCount_W(η)` and `CloseCountOpen_W(η)` hold.

**7. Its consequence.** For every `d ≥ 2` and every stationary ergodic field with bounded heights: if it is not almost sure that
`CloseCount_W(η)` and `CloseCountOpen_W(η)` hold for every bounded `W` whose boundary has volume zero, then `Subq(η)` almost
surely.

**8. The burning test is recurrence.** For every `d ≥ 1`, every finite `A ⊂ ℤ^d` and every pile `s`: `s` passes the burning test
on `A` if and only if it is recurrent on `A` in the sense of the 2021 paper, as the library
[Random-Abelian-Sandpile](https://github.com/nitromannitol/Random-Abelian-Sandpile) reads that definition.

**9. Independent heights in the plane.** Let `d = 2` and let the heights be independent, identically distributed and bounded,
with mean in `[2, 3]`. If almost surely `η` is not stabilizable and `Rec(η)` does not hold, then `Subq(η)` almost surely.

### Further statements

**10. Uniform limit.** For every `d ≥ 2`, every `η` with `Subq(η)`, every bounded `W` whose boundary has volume zero, and every
choice of lattice points `ρ_n(y)`, `y ∈ ℝ^d`: `v_n(ρ_n(y)) / n²` tends to 0 uniformly in `y`.

**11. The odometers are counts of topplings.** For every configuration and every finite `A`, `w_A` (for `d ≥ 1`) and `v_A` (for
`d ≥ 2`) are the counts of a finite legal sequence of topplings with a stable result, and the least stabilizing functions.

**12. Two constant examples.** For every `d ≥ 2`: the constant height `d` is stable, passes the burning test on every set,
satisfies `Rec` and satisfies `Subq`; the constant height `2d` satisfies `Quad_c` for some `c > 0`.

## The question of the 2021 paper

Section 9.3 of the 2021 paper (arXiv v2) states the belief that a sandpile with mean height between d and 2d − 1 which is not
stabilizable and not close to a recurrent configuration has an odometer of subquadratic growth. Close to recurrent means that the stabilized boxes are recurrent after a
boundary layer of thickness o(n) is removed. The theorem proves this in every dimension d >= 2, for stationary ergodic fields of
bounded integer heights: if it is not almost sure that for every ε in (0, 1) and all large n the stabilized box of radius n passes the
burning test on the box of radius (1 − ε)n, then almost surely max v_n = o(n²) for every bounded W whose boundary has volume zero.
This holds for both boundary conditions. That the sandpile is not stabilizable is not needed. No condition on the mean height is
needed.

In Lean this is `SubqOfNotRec` (with `Rec`, `RecOpen`), theorem `subqOfNotRec`; `burnTest_iff_recurrent` links the burning test
with recurrence. The words of that version are "an o(n^2) portion of the boundary"; a layer of thickness o(n) is meant.

## The theorems in Lean

The statements are in [`OdometerGrowth/Statements.lean`](OdometerGrowth/Statements.lean); those on `CloseCount` are in
[`OdometerGrowth/CloseCount.lean`](OdometerGrowth/CloseCount.lean).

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

## Not covered

- Result 9 does not say that a field with its hypotheses exists. Its hypotheses on the mean and on stabilizability are not used
  in the proof.
- The constant `c` is not explicit, and there is no rate in the subquadratic case.
- The dichotomy (results 1, 5, 7 and 9) is proved for bounded heights only.

## What it rests on

The dichotomy is read off from one number. The library
[Random-Abelian-Sandpile](https://github.com/nitromannitol/Random-Abelian-Sandpile), a formalization of the 2021 paper, contains
two densities of recurrent functions and proves that they have a common zero `l` at the matrix `0`. Recurrent functions enter that
library with its corrected form of Theorem 9.2 of the paper (correction C13 there); they are used here and are not new here. If
`l ≥ 0`, the growth is subquadratic; if `l < 0`, it is quadratic. The rest of the proof of result 1 is deterministic.

| Library | Commit | Modules used |
|---|---|---|
| [Random-Abelian-Sandpile](https://github.com/nitromannitol/Random-Abelian-Sandpile) | `2b5dd9ac523d` | 308 |
| [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) | `0b1a0e62b55d` | 117 |
| [FPP-Geodesics](https://github.com/nitromannitol/FPP-Geodesics) | `9e730be7ed4d` | 1 |

Lake also fetches FPP-variance and EllipticRegularityLean, on which these libraries depend; no module of theirs is imported here.

## About the proof

1. *The case `l ≥ 0`.* For every ball, the slopes from above of all recurrent functions fill only a volume `o(n^d)`. If `v_n` were
   of the order `n²` at some site, it would have slopes of volume of the order `n^d`, all of them touching at sites where `v_n` is
   at least half as high. Such sites lie in one of finitely many small balls inside `nW`, where `v_n` is a recurrent function and
   the volume is `o(n^d)`, or near the boundary of `nW`, where there are few sites and each has slopes of bounded volume.
2. *The case `l < 0`.* For every ball, the slopes from below of all nonnegative stabilizing functions, minus a paraboloid with
   Laplacian `l`, fill only a volume `o(n^d)`. If `w_A` were too small at depth `εn`, the paraboloid minus `w_A` would have, on a
   ball of radius `εn/2`, a value in the middle that exceeds its boundary values by a multiple of `ε²n²`, and so slopes of volume
   of the order `n^d`.
3. *Recurrence.* A set of sites which have all toppled passes the burning test. Under `Quad_c` every site at depth `εn` topples,
   once `n` is large. The sites of `nW` which are not that deep lie near the boundary of `nW`, and there are few of them.

## Checking the proofs

- The library has no `sorry`, and every theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
- [`OdometerGrowthAudit/`](OdometerGrowthAudit/README.md) restates the theorems using only Mathlib, for
  [leanprover/comparator](https://github.com/leanprover/comparator). Result 8, which speaks of a definition of the library, is not
  repeated there. To check what the other results say, it is enough to read the definitions and `Challenge.lean` there.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get
lake build
python3 -I scripts/forbidden.py OdometerGrowth   # no sorry, axiom, native_decide or unsafe
python3 -I scripts/check_axioms.py               # the axioms of every theorem
python3 -I scripts/check_pair.py                 # challenge and solution state the same theorems
```

## How this was made

The statements follow a manuscript that was generated by AI models; a version of it with the same statements is [in this repository](../../supplementary/abelian-sandpile/subquadratic.pdf). The proof here takes another route than the latest version of that manuscript, which is not posted.
Proved in Lean, but not in the posted text: results 6 and 7 (closeness counted in sites), the constant height `2d` in result 12, and, in results 3 and 4, the burning test for the open cut-off piles `s'_A` on arbitrary sets `A` (the text has it for cut-off boxes and for balls and dilates of bounded sets).
The proof and the Lean code of this library were written with AI assistance, using models from Anthropic (Claude).
No person has yet checked the proof or compared the Lean statements with the 2021 paper.

## References

- A. Bou-Rabee, *Convergence of the random Abelian sandpile*, Ann. Probab. 49 (2021), 3168–3196,
  [arXiv:1909.07849v2](https://arxiv.org/abs/1909.07849v2).

## Licence

Apache 2.0, see `LICENSE`.
