# Particles with bounded storage: the threshold is the density, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips-threshold.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips-threshold.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips-threshold-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips-threshold-comparator.yml)

A Lean 4 formalization, with Mathlib, of the part of **Theorem 1.1** of this text on the critical density
(`ρ_c ∈ (0, B]` and concentration at `ρ_c`), and of its **Propositions 5.1 and 5.2** on fixation:

> **AI-generated text, unverified.** *Point-source balls for stochastic topplings with bounded storage.* Produced with
> AI agents run by A. Bou-Rabee. Version of 15 December 2026.
> [PDF](../../supplementary/stochastic-sandpile/stored-chips.pdf) ·
> [source](../../supplementary/stochastic-sandpile/stored-chips.tex)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

The folder [`stored-chips`](../stored-chips) shows that the driven chain of such a system has one density `ρ` in large
cubes. This folder shows that `ρ` is also the critical value for independent Poisson numbers of
particles on all of `ℤ^d`: there is almost sure fixation below it, and fixation fails almost surely above it. For other
independent inputs see [The theorem](#the-theorem), with its conditions.

## The model

**The rule.** A site holds a *height* in `{0, ..., B}`, where `B ≥ 1`. The rule is a stochastic matrix `K` on these
heights with two properties. It is irreducible, and `K(h,k) = 0` when `k > h + 1`. When a particle arrives at a site of
height `h`, the new height `k` is drawn from the row `K(h, ·)`. The other `h + 1 − k` particles jump. Each goes to a
nearest neighbour chosen uniformly, independently of everything else. The matrix may be periodic.

**The driven chain.** Fix a finite set of sites. A particle that jumps out of it is lost. Add one particle at a uniformly
chosen site of the set and stabilize. Repeating this gives a Markov chain on the heights.

**Fixation.** Put independent Poisson numbers of particles of mean `p` at the sites of `ℤ^d`, and give every site its
own randomness. Stabilize in the centred cubes, all with the same particles and the same randomness. There is *fixation*
at `p` if almost surely the numbers of jumps from the origin stay bounded. The *threshold* `ρ_c` is the supremum of the
`p` at which there is fixation.

## The theorem

For every rule and every `d ≥ 1`:

* **One stationary law.** On every nonempty finite set, the driven chain has exactly one stationary law.
* **The threshold.** `0 < ρ_c ≤ B`.
* **The threshold is the density.** For every `δ > 0` there are `C > 0` and `c > 0` such that on every cube of side
  `m ≥ 1`, under the stationary law, the average height differs from `ρ_c` by more than `δ` with probability at most
  `C exp(−c m^d)`.
* **Fixation for other inputs.** Let the numbers of particles at the sites be independent with a common law of mean `p`
  that has a finite exponential moment. There is almost sure fixation for `p < ρ_c`; for `p > ρ_c`, if every value has
  positive probability, fixation fails almost surely.

The Poisson law is one of these laws.

## The theorem in Lean

The statements are in [`StoredChipsThreshold/Statements.lean`](StoredChipsThreshold/Statements.lean),
[`StoredChipsThreshold/InputLaw.lean`](StoredChipsThreshold/InputLaw.lean) and
[`StoredChipsThreshold/AlmostSure.lean`](StoredChipsThreshold/AlmostSure.lean). The proofs are
`StoredChips.threshold_and_fixation` and `StoredChips.fixation_threshold_full` in
[`StoredChipsThreshold/Main.lean`](StoredChipsThreshold/Main.lean). The second one says that fixation fails almost
surely above the threshold. Neither has hypotheses.

```lean
theorem threshold_and_fixation : ThresholdIsDensity ∧ FixationThreshold

def ThresholdIsDensity : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d], ExistsUniqueStationary R d ∧
    0 < rhoc R d ∧ rhoc R d ≤ R.B ∧ Concentration R d (rhoc R d)

def FixationThreshold : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ν : Measure ℕ) (p : ℝ≥0), InputLaw ν p →
    ((p : ℝ) < StoredChips.rhoc R d → FixatesFor R d ν) ∧
    ((∀ n, ν {n} ≠ 0) → StoredChips.rhoc R d < p → ¬ FixatesFor R d ν)

theorem fixation_threshold_full : FixationThresholdFull

def FixationThresholdFull : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ν : Measure ℕ) (p : ℝ≥0), InputLaw ν p →
    ((p : ℝ) < StoredChips.rhoc R d → FixatesFor R d ν) ∧
    ((∀ n, ν {n} ≠ 0) → StoredChips.rhoc R d < p →
      ∀ᵐ ω ∂(iidInput d ν).prod (StoredChips.stacksLaw R d),
        ¬ ∃ M : ℕ, ∀ n : ℕ, StoredChips.jumps (centred 0 n) ω.1 ω.2 0 ≤ M)
```

| Part of the theorem | Lean |
| --- | --- |
| the rule, the driven chain, one stationary law, concentration | `Rule`, `driven`, `ExistsUniqueStationary`, `Concentration` of [`stored-chips`](../stored-chips/StoredChips/Statements.lean) |
| the randomness at the sites | `Stacks`, `stacksLaw` |
| the number of jumps in a finite set | `jumps` |
| fixation and the threshold | `Fixates`, `rhoc` |
| the law of one input | `InputLaw`, `FixatesFor` |

`jumps V t σ x` is the largest number of jumps from `x` over all orders in which the particles can be taken in. `rhoc`
is a supremum of real numbers, which Lean would set to `0` for an unbounded set; the theorem says that `rhoc` is
positive, so it is the least upper bound.

## Scope

What the theorem does not cover:

* **The point source.** The ball, the limit of the jump counts and the limit of the final heights of Theorem 1.1 are not
  in this folder; see [`stored-chips-shape`](../stored-chips-shape).
* **Theorem 7.1**, on groups of particles that jump together. The part on stationary laws is in
  [`stored-chips-groups`](../stored-chips-groups), which lists what is missing.
* **Continuous time.** The process in continuous time is not constructed.
* **Numbers.** `C` and `c` exist for every `δ`, with no value and no rate. `ρ_c` is not computed.

No person has compared the Lean statements with the text or with the literature.

## Related work

On the line, for activated random walk, the density identity and the interval shape were known
([arXiv:2406.01731](https://arxiv.org/abs/2406.01731); a second proof of the density limit is in
[arXiv:2502.02579](https://arxiv.org/abs/2502.02579)). In `d ≥ 2`, for activated random walk and the two-particle
stochastic sandpile, the following is in this repository. The ball and the odometer away from the origin are
`mainARW_holds` in [`arw-point-source`](../arw-point-source) and `mainSandpile_holds` in
[`sandpile-point-source`](../sandpile-point-source). The density identity is `densityTheorem` in
[`arw-thermodynamic`](../arw-thermodynamic) for activated random walk; for the sandpile it is `sandpileDensityTheorem`
in the same folder together with `identSSM_holds` in [`critical-densities`](../critical-densities).

The existence of the stationary density for the whole class of rules is `densityTheorem` in
[`stored-chips`](../stored-chips); this folder identifies it with the Poisson threshold. What this folder and [`stored-chips-shape`](../stored-chips-shape) add is the whole class of rules and every `d ≥ 1`.

Y. Shmalo, *The density and hockey-stick limits for activated random walk on lattice cubes*,
[10.5281/zenodo.25144440](https://doi.org/10.5281/zenodo.25144440), and *Density, aggregate shape and relaxation for
activated random walk*, [10.5281/zenodo.25151397](https://doi.org/10.5281/zenodo.25151397), December 2026. Concurrent
work on the density limit and on the shape from a point source in `d ≥ 2`. We have not checked those papers.

A search of titles and abstracts on arXiv and hexagonmath.org on 25 December 2026 found no proof or formalization for
the whole class of rules; this does not show that there is none.

## Checking the proofs

* The library has no `sorry`. The theorems use only `propext`, `Classical.choice` and `Quot.sound`.
  `scripts/check_axioms.py` checks the axioms of the declarations.
* [`StoredChipsThresholdAudit`](StoredChipsThresholdAudit) restates the theorems over Mathlib only. Its `Challenge.lean`
  contains the two intentional `sorry`s. `./scripts/run_comparators.sh` compares the restatement with what is proved.
* Two GitHub workflows run these checks: one builds the folder, one runs the comparator.

## Building

```
cd lean/stored-chips-threshold
lake exe cache get
lake build
```

The toolchain is in [`lean-toolchain`](lean-toolchain) and Mathlib is pinned in [`lakefile.toml`](lakefile.toml). The
folder requires [`stored-chips`](../stored-chips), [`arw-stacks`](../arw-stacks),
[`arw-point-source`](../arw-point-source) and [`arw-paired-d1`](../arw-paired-d1), and through them
[`arw-thermodynamic`](../arw-thermodynamic), [`arw-density`](../arw-density),
[`arw-monotonicity`](../arw-monotonicity) and a pinned library of lattice probability.

## Repository layout

| Path | Contents |
| --- | --- |
| [`StoredChipsThreshold/Statements.lean`](StoredChipsThreshold/Statements.lean) | fixation, the threshold and the statement |
| [`StoredChipsThreshold/InputLaw.lean`](StoredChipsThreshold/InputLaw.lean) | the statement for a general law of the input |
| [`StoredChipsThreshold/Main.lean`](StoredChipsThreshold/Main.lean) | the theorem |
| [`StoredChipsThreshold/Claims.lean`](StoredChipsThreshold/Claims.lean) | the statements of the main steps |
| [`StoredChipsThreshold/ThresholdFromClaims.lean`](StoredChipsThreshold/ThresholdFromClaims.lean) | the theorem from these statements |
| [`StoredChipsThreshold`](StoredChipsThreshold) | the proofs |
| [`StoredChipsThresholdAudit`](StoredChipsThresholdAudit) | the comparator audit |
| [`NOTICE`](NOTICE) | the code taken from other folders |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel.

## Authors and citation

The Lean code is by Ahmed Bou-Rabee. To cite it, use [`CITATION.cff`](CITATION.cff).

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
