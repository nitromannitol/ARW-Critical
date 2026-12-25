# Particles with bounded storage: the shape of the pile from one site, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips-shape.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips-shape.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips-shape-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips-shape-comparator.yml)

A Lean 4 formalization, with Mathlib, of **Theorem 1.1** of this text, the main theorem, in every dimension `d ≥ 1`:

> **AI-generated text, unverified.** *Point-source balls for stochastic topplings with bounded storage.* Produced with
> AI agents run by A. Bou-Rabee. Version of 15 December 2026.
> [PDF](../../supplementary/stochastic-sandpile/stored-chips.pdf) ·
> [source](../../supplementary/stochastic-sandpile/stored-chips.tex)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Put `n` particles on one site of `ℤ^d`. A site keeps some of the particles that arrive and sends the others to random
neighbours, until every particle is kept somewhere. The theorem says that for large `n` the visited sites fill a
Euclidean ball, that the number of jumps from each site has an explicit limit after scaling, and that the ball is filled
with one density. This density is the critical density `ρ_c` of the same rule for Poisson input on the whole lattice,
and it is also the stationary density of the driven chain on large cubes. Nothing is assumed.

## The model

**The rule.** A site holds a *height* in `{0, ..., B}`, where `B ≥ 1`. The rule is a stochastic matrix `K` on these
heights with two properties. It is irreducible, and `K(h,k) = 0` when `k > h + 1`. When a particle arrives at a site of
height `h`, the new height `k` is drawn from the row `K(h, ·)`. The other `h + 1 − k` particles jump. Each goes to a
nearest neighbour chosen uniformly, independently of everything else. The matrix may be periodic.

**The critical density.** Put independent Poisson numbers of particles of mean `p` on all sites of `ℤ^d` and stabilize
on larger and larger cubes around the origin. The rule *fixates* at `p` if almost surely the number of jumps from the
origin stays bounded. The number `ρ_c` is the supremum of the `p` at which the rule fixates.

**The pile.** Put `n` particles at the origin and nothing elsewhere. `U_n(x)` is the number of jumps from `x`. A site is
*emitting* if at least one particle jumps from it, and *visited* if at least one particle comes to it, the initial ones
included. `η_n(x)` is the height at the end. The piles of all `n` use the same randomness at the sites.

## The theorem

For every rule and every `d ≥ 1`:

* **One density.** On every nonempty finite set the driven chain has exactly one stationary law. The critical density
  satisfies `0 < ρ_c ≤ B`. For every `δ > 0` there are `C > 0` and `c > 0` such that on every cube of side `m ≥ 1`,
  under the stationary law, the average height differs from `ρ_c` by more than `δ` with probability at most
  `C exp(−c m^d)`.
* **Finite range.** Almost surely, for every `n`, finitely many sites are visited and every site has finitely many
  jumps.

Write `R = n^(1/d)`, and let `r` be the radius for which the ball of radius `r` has volume `1/ρ_c`. Almost surely:

* **The ball.** For every `0 < ε < r` and all large `n`, every site at distance less than `(r − ε) R` from the origin is
  emitting, and every visited site is at distance less than `(r + ε) R`.
* **The jumps.** `U_n(⌊R x⌋) / R²` converges to the profile `F(x)` in `L¹(ℝ^d)`, and uniformly on every compact set
  without the origin. For `d = 1` it converges uniformly on the whole line. With `ω_d` the volume of the unit ball,

  `F(x) = (2/ω_d) ∫_{|x|}^r (t^(1−d) − t r^(−d)) dt` for `|x| < r`, and `F(x) = 0` for `|x| ≥ r`.
* **The heights.** For every bounded continuous `f`, the sum of `η_n(x) f(x/R)` over all sites, divided by `n`, converges
  to `ρ_c` times the integral of `f` over the open ball of radius `r`.

The part on one density is the theorem of [`stored-chips-threshold`](../stored-chips-threshold), which this folder uses.

## Two examples

**Thresholds.** Fix `a ≥ 2`. A site waits until it has `a` particles and then sends all `a` of them away. Here
`B = a − 1`, and the heights cycle through `0, ..., a − 1`. With `a = 2` this is the two-particle stochastic sandpile.

**Sleepy walkers.** Take `B = 1`, and let both rows of `K` be `(1 − q, q)`, with `q = λ/(1+λ)` for some `λ > 0`. This
is a discrete form of activated random walk with sleep rate `λ`.

Both rules satisfy the assumptions of the theorem. They are explanations here: no theorem about them is stated in Lean.

## The idea of the proof

**A large box.** Particles that leave a box much larger than the ball are lost at first. The number of jumps in the
box is then a Green function, minus the potential of the final heights, plus a small error, because the numbers of
visits of many independent walks concentrate.

**Limits along subsequences.** The heights have weak limits and the scaled jumps converge along subsequences. Where the
limit of the jumps is positive, the theorem on the density shows that the heights have density `ρ_c`. Where it is zero,
the heights have density zero.

**An obstacle problem.** The limit of the jumps therefore solves an equation with a free boundary. The equation has only
one solution, the profile `F`. So the whole sequence converges, in the box.

**No thin tentacles.** Outside the ball the numbers of jumps are small compared with `R²`. A growth estimate first
makes them smaller than a small power of `R` in an annulus. Then every site is frozen after that many jumps, and a
visited pair of neighbouring sites keeps a particle with positive probability. This makes the expected number of jumps
decay exponentially, so an annulus without any jump appears. No particle crosses it, and the box plays no role.

## The main theorem in Lean

The statement is `StoredChips.Shape.ShapeTheorem` in
[`StoredChipsShape/Statements.lean`](StoredChipsShape/Statements.lean). The proof is `StoredChips.shape_theorem` in
[`StoredChipsShape/Main.lean`](StoredChipsShape/Main.lean). It has no hypotheses.

```lean
def ShapeTheorem : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d], ExistsUniqueStationary R d ∧
    0 < rhoc R d ∧ rhoc R d ≤ R.B ∧ Concentration R d (rhoc R d) ∧ FiniteRange R d ∧
    Inclusions R d (rhoc R d) ∧ L1Limit R d (rhoc R d) ∧ LocUnifLimit R d (rhoc R d) ∧
    UniformOne R d (rhoc R d) ∧ WeakHeights R d (rhoc R d)
```

| Part of the theorem | Lean |
| --- | --- |
| the rule, the stationary laws and their density | `Rule`, `ExistsUniqueStationary`, `Concentration`, in [`stored-chips`](../stored-chips) |
| the critical density | `rhoc`, in [`stored-chips-threshold`](../stored-chips-threshold) |
| the pile: jumps, visited sites, final heights | `pileJumps`, `pileVisited`, `pileHeights` |
| `R`, `r` and `F` | `scale`, `radius`, `profile` |
| finite range | `FiniteRange` |
| the ball | `Inclusions` |
| the limits of the jumps | `L1Limit`, `LocUnifLimit`, `UniformOne` |
| the limit of the heights | `WeakHeights` |

In the comments, `S l.N` is line `N` of
[`stored-chips.tex`](../../supplementary/stochastic-sandpile/stored-chips.tex) at commit `a3d1dc3693f2`.

How to read the statement:

* On a finite set of sites, `jumps` is the largest number of jumps from a site over all legal orders in which waiting
  particles can be taken in, when particles that leave the set are lost. `pileJumps n σ x` is the supremum of these
  numbers over all finite sets. It can be infinite; `FiniteRange` says that almost surely it is not.
* `stacksLaw R d` is the law of the randomness at the sites. The words "almost surely" stand before the words "for every
  `n`", so one event of probability one serves for all piles.
* `scaledPile` and `heights` read an infinite number as `0`. By `FiniteRange` this has probability zero for the piles.
* For `d ≥ 2` the integral in `F` diverges at the origin. The value that Lean gives there is not used.

## Scope

What the theorem does not cover:

* **Above the critical density.** That fixation fails almost surely for Poisson input of mean `p > ρ_c` is proved in
  [`stored-chips-threshold`](../stored-chips-threshold) and is not restated here.
* **The obstacle problem.** The text remarks that `F` is the least nonnegative supersolution of an equation. The proof
  uses a uniqueness statement for the limit, and the theorem states only the formula for `F`.
* **Correlated jumps.** Section 7 of the text (Theorem 7.1), on particles that travel in groups, on the variance of
  their number and on rules with three distinct densities, is not in this folder. The part on stationary laws is in
  [`stored-chips-groups`](../stored-chips-groups), which lists what is missing.
* **Rates.** There is no estimate of the distance between the visited sites and the ball beyond `ε R`.
* **Counts of topplings.** For a threshold `a` the text divides the number of jumps by `a`. This is not stated.
* **A process in time.** The numbers of jumps are the largest numbers over all legal orders in which arrivals can be
  taken in. No process in time is constructed, and none in continuous time.
* **Numbers.** `ρ_c`, `C` and `c` are not computed.

No person has compared the Lean statements with the text or with the literature.

## Earlier and related work

What was known before, for single rules of this class:

* **On the line, activated random walk.** C. Hoffman, T. Johnson and M. Junge, *The density conjecture for activated
  random walk*, [arXiv:2406.01731](https://arxiv.org/abs/2406.01731), prove the density identity and the interval shape.
  [arXiv:2502.02579](https://arxiv.org/abs/2502.02579) gives a second proof of the density limit.
* **In dimension two or more, activated random walk and the two-particle stochastic sandpile.** The ball and the
  odometer away from the origin are `mainARW_holds` in [`arw-point-source`](../arw-point-source) and
  `mainSandpile_holds` in [`sandpile-point-source`](../sandpile-point-source). The density identity is `densityTheorem`
  in [`arw-thermodynamic`](../arw-thermodynamic) for activated random walk; for the sandpile it is
  `sandpileDensityTheorem` in the same folder together with `identSSM_holds` in
  [`critical-densities`](../critical-densities).
* **The stationary density for the whole class.** Its existence is `densityTheorem` in
  [`stored-chips`](../stored-chips). The folder [`stored-chips-threshold`](../stored-chips-threshold) identifies it with
  the critical density for Poisson input.

This folder treats the whole class of rules and every `d ≥ 1`. A search of titles and abstracts on arXiv and
hexagonmath.org on 25 December 2026 found no proof or formalization for the whole class of rules; this does not show
that there is none.

Concurrent work:

* Y. Shmalo, *The density and hockey-stick limits for activated random walk on lattice cubes*,
  [10.5281/zenodo.25144440](https://doi.org/10.5281/zenodo.25144440), and *Density, aggregate shape and relaxation for
  activated random walk*, [10.5281/zenodo.25151397](https://doi.org/10.5281/zenodo.25151397), December 2026. Concurrent
  work on the density limit and on the shape from a point source in `d ≥ 2`. We have not checked those papers.

## Checking the proofs

* The library has no `sorry`. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
  `scripts/check_axioms.py` checks the axioms of the declarations.
* [`StoredChipsShapeAudit`](StoredChipsShapeAudit) restates the theorem over Mathlib only. Its `Challenge.lean` contains
  the one intentional `sorry`. `./scripts/run_comparators.sh` compares the restatement with what is proved.
* Two GitHub workflows run these checks: one builds the folder, one runs the comparator.

## Building

```
cd lean/stored-chips-shape
lake exe cache get
lake build
```

The toolchain is in [`lean-toolchain`](lean-toolchain) and Mathlib is pinned in [`lakefile.toml`](lakefile.toml). The
folder requires [`stored-chips-threshold`](../stored-chips-threshold), [`stored-chips`](../stored-chips),
[`arw-point-source`](../arw-point-source) and [`arw-stacks`](../arw-stacks), and through them other folders of this
repository and a pinned library of lattice probability.

## Repository layout

| Path | Contents |
| --- | --- |
| [`StoredChipsShape/Statements.lean`](StoredChipsShape/Statements.lean) | the pile, the profile and the statement |
| [`StoredChipsShape/Main.lean`](StoredChipsShape/Main.lean) | the theorem |
| [`StoredChipsShape/Claims.lean`](StoredChipsShape/Claims.lean) | the statements of the main steps |
| [`StoredChipsShape/ShapeFromClaims.lean`](StoredChipsShape/ShapeFromClaims.lean) | the theorem from these statements |
| [`StoredChipsShape`](StoredChipsShape) | the proofs; a step `PairTrap` of `Claims.lean` is proved in `PairTrap.lean` |
| [`StoredChipsShapeAudit`](StoredChipsShapeAudit) | the comparator audit |
| [`NOTICE`](NOTICE) | the code taken from other folders |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel.

## Authors and citation

The Lean code is by Ahmed Bou-Rabee. To cite it, use [`CITATION.cff`](CITATION.cff).

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
