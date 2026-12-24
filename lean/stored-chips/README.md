# Particles with bounded storage: the density theorem, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips-comparator.yml)

A Lean 4 formalization, with Mathlib, of **Proposition 3.1** of this text, the density theorem, together with the
uniqueness of the stationary law:

> **AI-generated text, unverified.** *Point-source balls for stochastic topplings with bounded storage.* Produced with
> AI agents run by A. Bou-Rabee. Version of 15 December 2026.
> [PDF](../../supplementary/stochastic-sandpile/stored-chips.pdf) ·
> [source](../../supplementary/stochastic-sandpile/stored-chips.tex)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Put particles on a finite set of sites of `ℤ^d`. A site keeps some of the particles that arrive and sends the others to
random neighbours, and a particle that leaves the set is lost. Add particles one at a time at random sites. The theorem
says that the number of particles kept per site settles at one value `ρ`. On a cube, a density far from `ρ` has
probability exponentially small in the volume. It holds for every such rule and every dimension `d ≥ 1`. Nothing is
assumed.

## The model

**The rule.** A site holds a *height* in `{0, ..., B}`, where `B ≥ 1`. The rule is a stochastic matrix `K` on these
heights with two properties. It is irreducible, and `K(h,k) = 0` when `k > h + 1`. When a particle arrives at a site of
height `h`, the new height `k` is drawn from the row `K(h, ·)`. The other `h + 1 − k` particles jump. Each goes to a
nearest neighbour chosen uniformly, independently of everything else. The matrix may be periodic.

**Stabilization.** Fix a finite set `V`. A particle that waits at a site is taken in by the rule, which may make more
particles wait at other sites. A particle that jumps out of `V` is lost. This goes on until no particle waits.

**The driven chain.** Add one particle at a uniformly chosen site of `V` and stabilize. Repeating this gives a Markov
chain on the heights on `V`.

**The density.** For a cube of side `m`, the *average height* is the sum of the heights divided by `m^d`.

## The theorem

For every rule and every `d ≥ 1`:

* **One stationary law.** On every nonempty finite set `V`, the driven chain has exactly one stationary law.
* **Concentration.** There is a number `ρ` such that for every `δ > 0` there are `C > 0` and `c > 0` with the following
  property. On every cube of side `m ≥ 1`, under the stationary law, the average height differs from `ρ` by more than
  `δ` with probability at most `C exp(−c m^d)`.
* **Bounds.** `K(0,1) / (1 + K(0,1)) ≤ ρ ≤ B`.

The constants `C` and `c` depend on the rule, on `d` and on `δ`, and not on the cube.

## Two examples

**Thresholds.** Fix `a ≥ 2`. A site waits until it has `a` particles and then sends all `a` of them away. Here
`B = a − 1`, `K(h, h+1) = 1` for `h < a − 1`, and `K(a−1, 0) = 1`. The heights cycle through `0, ..., a−1`, so the
matrix is periodic. With `a = 2` this is the two-particle stochastic sandpile.

**Sleepy walkers.** Take `B = 1`, and let both rows of `K` be `(1 − q, q)`, with `q = λ/(1+λ)` for some `λ > 0`. After
each arrival the site keeps one particle with probability `q` and none otherwise. This is a discrete form of activated
random walk with sleep rate `λ`. The identification with the process in continuous time is not part of the Lean
statements.

Both rules satisfy the assumptions of the theorem. They are explanations here: no theorem about them is stated in Lean.

## The idea of the proof

**Lists.** Each site gets its own list of jump directions and its own sequence of heights, and reads them one at a
time. Both are extended to all integer indices. The number of jumps from each site then solves an equation, which has a
least solution.

**The stationary law.** Shifting the lists by this solution carries one conditioned law of the lists to another. This
gives a way to sample a stationary law and a formula for the mean number of jumps. The height `B` everywhere can be
reached from every stable state, so there is only one stationary law.

**A density along some cubes.** The potential of the heights has a good quadratic approximation at one of boundedly many
scales. Tests on disjoint smaller cubes use disjoint lists, so their probabilities multiply. Counting the possible
approximations then gives a sequence of cubes along which the density concentrates.

**All large cubes.** An excess of density on a large cube forces an excess on many smaller cubes. Separating them by
layers of sites and comparing determinants turns this into the exponential bound.

## The main theorems in Lean

The statement is `DensityTheorem` in [`StoredChips/Statements.lean`](StoredChips/Statements.lean), in the namespace
`StoredChips`. That file imports Mathlib only. The proof is `HeightStacks.densityTheorem` in
[`StoredChips/Main.lean`](StoredChips/Main.lean). It has no hypotheses.

```lean
def DensityTheorem : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d], ExistsUniqueStationary R d ∧
    ∃ ρ : ℝ, (R.K 0 1).toReal / (1 + (R.K 0 1).toReal) ≤ ρ ∧ ρ ≤ R.B ∧ Concentration R d ρ
```

| Part of the theorem | Lean |
| --- | --- |
| the rule | `Rule`, with the fields `B`, `K`, `jump` and `irreducible` |
| one particle taken in | `receive`, `step` |
| the outcome of stabilization | `run`, `ends` |
| the driven chain and its stationary laws | `driven`, `IsStationary` |
| one stationary law | `ExistsUniqueStationary` |
| concentration | `Concentration`, with `cube`, `average` and `prob` |

In the comments of `Statements.lean`, `S l.N` is line `N` of
[`stored-chips.tex`](../../supplementary/stochastic-sandpile/stored-chips.tex) at commit `a3d1dc3693f2`, and
Proposition `rho` is Proposition 3.1.

How to read the statement:

* `step` takes the site with a waiting particle by a fixed function of the state.
* `ends s y` is the supremum over `t` of the probability that after `t` steps the heights are `y` and no particle waits.
* A law on the heights of `V` is a function to `ℝ` with nonnegative values that sum to one.
* `cube z m` is the cube of side `m` with smallest corner `z`.
* `R.K 0 1` is `K(0,1)`.

## Scope

What the theorem does not cover:

* **The critical threshold.** The number `ρ` is the density of the stationary laws. Nothing says that it is the fixation
  threshold for Poisson input on all of `ℤ^d`, or that this threshold lies in `(0, B]`. Theorem 1.1 of the text, on the
  critical density and the ball of a point source, is not formalized.
* **The point source.** There is no ball theorem, no limit of the jump counts and no limit of the final heights.
* **The order of stabilization.** Lean takes one fixed choice of the next site. That every legal order gives the same
  result, and that the mean number of jumps is finite, are not stated.
* **Finite windows.** There is no estimate for the number of particles in a window of a fixed size inside a cube.
* **Steps of the proof.** The exact sampler, the mean identity and the decoupling lemma are used in the proof and are
  not part of the theorem.
* **Continuous time.** The process in continuous time is not constructed.
* **Other sets than cubes.** Uniqueness holds on every finite set; concentration is stated on cubes.
* **Numbers.** `C` and `c` exist for every `δ`, with no value and no rate. `ρ` is not computed.

No person has compared the Lean statements with the text or with the literature.

## Related work

* C. Hoffman, T. Johnson and M. Junge, *The density conjecture for activated random walk*,
  [arXiv:2406.01731](https://arxiv.org/abs/2406.01731). For activated random walk in one dimension, the particle density
  in a finite box under driven-dissipative dynamics converges to the critical density of an infinite-volume version of
  the model, and two other versions of the model have the same critical value.
* C. Hoffman, T. Johnson, M. Junge and J. Meisel, *Activated random walk exhibits self-organized criticality*,
  [arXiv:2605.00207](https://arxiv.org/abs/2605.00207). The one-dimensional model mixes quickly into a stationary state
  with power-law avalanches and a limiting critical density equal to the critical value of the fixed-energy version.
* C. Campailla and N. Forien, *Stochastic Sandpile Model: exact sampling and complete graph*,
  [arXiv:2507.01572](https://arxiv.org/abs/2507.01572). A procedure to sample exactly from the stationary distribution
  of the stochastic sandpile on every connected finite graph; on the complete graph the stationary density tends to
  `1/2`.
* C. Campailla, R. Kaiser, E. Sava-Huss and J. Überbacher, *Stochastic sandpile on ℤ mixes in linear time*,
  [arXiv:2612.07571](https://arxiv.org/abs/2612.07571). For the driven-dissipative stochastic sandpile on a finite
  interval with sinks at both ends, the mixing time is linear in the length of the interval.

## Checking the proofs

* The library has no `sorry`. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
  `scripts/check_axioms.py` checks the axioms of the declarations.
* [`StoredChipsAudit`](StoredChipsAudit) restates the theorem over Mathlib only. `./scripts/run_comparators.sh` compares
  the restatement with what is proved.
* Two GitHub workflows run these checks: one builds the folder, one runs the comparator.

## Building

```
cd lean/stored-chips
lake exe cache get
lake build
```

The toolchain is in [`lean-toolchain`](lean-toolchain) and Mathlib is pinned in [`lakefile.toml`](lakefile.toml). The
folder requires [`arw-stacks`](../arw-stacks), which in turn requires [`arw-density`](../arw-density),
[`arw-monotonicity`](../arw-monotonicity) and a pinned library of lattice probability.

## Repository layout

| Path | Contents |
| --- | --- |
| [`StoredChips/Statements.lean`](StoredChips/Statements.lean) | the model and the statement |
| [`StoredChips/Main.lean`](StoredChips/Main.lean) | the theorem |
| [`StoredChips/Claims.lean`](StoredChips/Claims.lean), [`StoredChips/Claims`](StoredChips/Claims) | the statements of the main steps |
| [`StoredChips/DensityFromClaims.lean`](StoredChips/DensityFromClaims.lean) | the theorem from these statements |
| [`StoredChips`](StoredChips) | the proofs |
| [`StoredChipsAudit`](StoredChipsAudit) | the comparator audit |
| [`NOTICE`](NOTICE) | the code taken from other folders |

Some files of `StoredChips` are files of [`arw-stacks`](../arw-stacks) changed from occupied and empty sites to heights.
[`NOTICE`](NOTICE) lists them, with the source and the licence of each.

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel.

## Authors and citation

The Lean code is by Ahmed Bou-Rabee. To cite it, use [`CITATION.cff`](CITATION.cff).

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
