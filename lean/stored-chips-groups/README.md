# Groups of chips that jump together: the stationary law, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips-groups.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips-groups.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips-groups-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/stored-chips-groups-comparator.yml)

A Lean 4 formalization, with Mathlib, of a part of **Theorem 7.1** of this text, in every dimension `d ≥ 1`.

This is a part of the theorem and of the text after it, not all of Theorem 7.1. The part, called package A here, is on
stationary laws: uniqueness, the law, the variance and the mean, and the variance on the line. Three claims are missing:
the pile from one site (C1), the Poisson threshold (C4) and the three densities for `q = 2` (C6). All claims, C1 to C7,
are listed under [Scope](#scope).

> **AI-generated text, unverified.** *Point-source balls for stochastic topplings with bounded storage.* Produced with
> AI agents run by A. Bou-Rabee. Version of 15 December 2026.
> [PDF](../../supplementary/stochastic-sandpile/stored-chips.pdf) ·
> [source](../../supplementary/stochastic-sandpile/stored-chips.tex)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

In the usual stochastic sandpile the chips that leave a site jump independently. Here they leave in groups of `q`, and
all chips of a group jump to the same neighbour. The theorem describes the stationary law exactly: it is `q` times the
stationary law of independent chips, plus independent uniform remainders. For `q ≥ 2` the remainders alone give the
number of chips in a set a variance proportional to the number of sites. On the line, for two independent chips the
variance is of smaller order, so for groups this is the leading term.

## The model

**Groups.** Fix `q ≥ 1` and `a ≥ 2`. A site of `ℤ^d` that holds at least `q a` chips *topples*: it sends away `a` groups
of `q` chips. Each group goes to a nearest neighbour chosen uniformly, independently of the other groups. On a finite
set `V` of sites, a group that leaves `V` is lost. A configuration is *stable* if every site holds fewer than `q a`
chips. To *stabilize* is to topple until the configuration is stable.

**The driven chain.** One step adds one chip at a uniform site of `V` and stabilizes. A law on stable configurations is
*stationary* if one step does not change it.

**Independent chips.** With `q = 1` a site with `a` chips sends them away independently of each other. This is the
*cyclic rule* of `a`: a chip that arrives raises the height by one, and from `a − 1` the height goes back to `0` and `a`
chips jump. It is one of the rules of [`stored-chips`](../stored-chips), and that folder gives its stationary density
`ρ`.

## The theorems

**Every dimension.** For every `a ≥ 2` and `d ≥ 1` there is a number `ρ` with `1/2 ≤ ρ ≤ a − 1`, the stationary density
of the cyclic rule on large cubes, such that for every `q ≥ 1`:

* **One law.** On every nonempty finite `V` the driven chain of the groups has exactly one stationary law.
* **The law.** It is the law of `q η + ξ`, where `η` has the stationary law of the cyclic rule on `V`, the `ξ_i` are
  uniform on `{0, ..., q − 1}`, and all of them are independent.
* **The variance.** For every set `I` of sites of `V`,

  `Var(Σ_{i ∈ I} (q η_i + ξ_i)) = q² Var(Σ_{i ∈ I} η_i) + (q² − 1)/12 · |I|`.
* **The mean.** On large cubes the mean number of chips per site is close to `q ρ + (q − 1)/2`.

**The line.** Take intervals of `m ≥ 1` sites inside `{1, ..., n}`, with constants that depend on neither the interval
nor `n`.

* **Every `a ≥ 2`, a transfer.** If the variance of the number of chips in every such interval is at most `C m^(2β)` for
  the cyclic rule, then for the groups it lies between `(q² − 1) m/12` and `(q² − 1) m/12 + q² C m^(2β)`. The bound for
  the cyclic rule is a hypothesis here.
* **`a = 2`.** For the cyclic rule of `2` such a bound with some `β < 1/2` is proved in
  [`arw-paired-d1`](../arw-paired-d1). So for every `q ≥ 1` the variance for the groups is `(q² − 1) m/12` plus an error
  between `0` and `q² C m^(2β)`, with no hypothesis. For `q = 2` the main term is `m/4`.

## The idea of the proof

**Quotients and remainders.** Divide the number of chips at each site by `q`. A toppling takes `q a` chips from a site
and gives multiples of `q` to its neighbours, so it never changes a remainder. The quotients topple like independent
chips with threshold `a`.

**One chip added.** A new chip raises the remainder by one. Only when the remainder goes from `q − 1` back to `0` does
the quotient get a new chip. Uniform remainders stay uniform, and given the remainders the quotients keep their
stationary law. So the law of `q η + ξ` is stationary.

**One stationary law.** From every stable configuration the chain can fill all sites up to `q a − 1`. So two stationary
laws cannot differ.

**Lists of directions.** To compare the two processes, each site gets its own list of jump directions. The final
configuration then does not depend on the order of the topplings.

## The main theorems in Lean

The statements are `StoredChips.Groups.Theorem1` and `StoredChips.Groups.Theorem2` in
[`StoredChipsGroups/Statements.lean`](StoredChipsGroups/Statements.lean). The proofs are `StoredChips.groups_density`
and `StoredChips.groups_line` in [`StoredChipsGroups/Main.lean`](StoredChipsGroups/Main.lean). They have no hypotheses
beyond those written in the statements.

```lean
def Theorem1 : Prop :=
  ∀ (a : ℕ) (ha : 2 ≤ a) (d : ℕ) [NeZero d], ∃ ρ : ℝ,
    1 / 2 ≤ ρ ∧ ρ ≤ (a : ℝ) - 1 ∧ Concentration (cyc a ha) d ρ ∧
      StoredChips.ExistsUniqueStationary (cyc a ha) d ∧
      ∀ q : ℕ, 1 ≤ q → Uniqueness q a d ∧ Law q a ha d ∧ Variance q a ha d ∧ Mean q a d ρ

def Theorem2 : Prop := Transfer ∧ PairLine
```

| Part of the theorem | Lean |
| --- | --- |
| a toppling and stabilization | `topple`, `step`, `run`, `ends` |
| the driven chain and its stationary laws | `driven`, `IsStationary` |
| the cyclic rule | `cyc` |
| its one stationary law, and its density | `ExistsUniqueStationary` and `Concentration`, in [`stored-chips`](../stored-chips) |
| one law | `Uniqueness` |
| the law of `q η + ξ` | `Law`, with `join` and `IsProduct` |
| the variance and the mean | `Variance`, `Mean` |
| the line, every `a` | `Transfer`, with the hypothesis `CyclicLineBound` |
| the line, `a = 2` | `PairLine` |

In the comments, `S l.N` is line `N` of
[`stored-chips.tex`](../../supplementary/stochastic-sandpile/stored-chips.tex) at commit `a3d1dc3693f2`, and `M l.N` is
line `N` of [`markov-windows.tex`](../../supplementary/stationary-state/markov-windows.tex), an AI-generated and
unverified text on the line, which states the variance for groups in its introduction.

How to read the statements:

* `step` topples one site, which is a fixed function of the configuration. `ends m y` is the supremum over `t` of the
  probability to be at the stable configuration `y` after `t` steps.
* A law is a function to `ℝ` with nonnegative values that sum to one. `mean` and `var` are finite sums.
* `Law` is written out as `p (q η + ξ) = p₀ η / q^|V|`. This one formula contains the uniform remainders and the
  independence.
* The number `ρ` comes before `q` in `Theorem1`: one `ρ` serves for all `q`.

## Scope

We number the claims of Theorem 7.1 and of the text after it from C1 to C7. This folder proves the stationary law (C2),
its mean on large cubes (C3), its variance (C5) and the variance on the line (C7). It does not prove these three:

* **The pile from one site (C1).** The text says that `n` chips at one site fill a ball, as in Theorem 1.1, with
  density `q ρ_a`, where `ρ_a` is the Poisson threshold of the cyclic rule. It also gives the limits of the jump counts
  and of the heights, and concludes that the stationary density exceeds the density of the ball by `(q − 1)/2`.
* **The Poisson threshold (C4).** The text says that for Poisson input the threshold for fixation of the groups is the
  unique `p > 0` for which the mean of `⌊X/q⌋` is `ρ_a`, where `X` is Poisson of mean `p`.
* **Three densities (C6).** The text concludes, for `q = 2`, that the density of the ball, the Poisson threshold and
  the stationary density are three different numbers. Only the last one is treated here.

What else is not covered or is different:

* **The values of `q` and `a`.** The text has `q ≥ 2`. Here `q = 1`, the model of independent chips, is included. The
  remark of the text on `a = 1`, where one group can walk for ever, is not formalized.
* **The line for `a ≥ 3`.** Only the transfer is proved. `markov-windows.tex` states a bound with `β < 1/2` for every
  rule with bounded storage, but this is not formalized.
* **The number `ρ`.** It is the stationary density of the cyclic rule. The folder
  [`stored-chips-threshold`](../stored-chips-threshold) proves for every rule with bounded storage that this density is
  the Poisson threshold; this folder does not use or restate it. `ρ` is not computed.
* **The order of the topplings.** Lean takes one fixed choice of the next site. That every order gives the same result
  is used in the proof and is not part of the theorem.
* **The mean.** There is no rate, and the statement is for cubes.

No person has compared the Lean statements with the text or with the literature.

## Related work

The bound on the line for `a = 2` is a theorem of [`arw-paired-d1`](../arw-paired-d1) in this repository. The density
for the cyclic rule is `densityTheorem` in [`stored-chips`](../stored-chips).

A search of titles and abstracts on arXiv and hexagonmath.org on 24 December 2026 found no statement of the two
theorems; this does not show that there is none.

## Checking the proofs

* The library has no `sorry`. The theorems use only `propext`, `Classical.choice` and `Quot.sound`.
  `scripts/check_axioms.py` checks the axioms of the declarations.
* [`StoredChipsGroupsAudit`](StoredChipsGroupsAudit) restates the theorems over Mathlib only. Its `Challenge.lean`
  contains the two intentional `sorry`s. `./scripts/run_comparators.sh` compares the restatement with what is proved.
* Two GitHub workflows run these checks: one builds the folder, one runs the comparator.

## Building

```
cd lean/stored-chips-groups
lake exe cache get
lake build
```

The toolchain is in [`lean-toolchain`](lean-toolchain) and Mathlib is pinned in [`lakefile.toml`](lakefile.toml). The
folder requires [`stored-chips`](../stored-chips), [`arw-paired-d1`](../arw-paired-d1) and
[`arw-thermodynamic`](../arw-thermodynamic), and through them other folders of this repository and a pinned library of
lattice probability.

## Repository layout

| Path | Contents |
| --- | --- |
| [`StoredChipsGroups/Statements.lean`](StoredChipsGroups/Statements.lean) | the groups, the driven chain and the statements |
| [`StoredChipsGroups/Main.lean`](StoredChipsGroups/Main.lean) | the theorems |
| [`StoredChipsGroups/Claims.lean`](StoredChipsGroups/Claims.lean) | the statements of the main steps |
| [`StoredChipsGroups/TheoremsFromClaims.lean`](StoredChipsGroups/TheoremsFromClaims.lean) | the theorems from these statements |
| [`StoredChipsGroups`](StoredChipsGroups) | the proofs; a step `MeanOfProduct` of `Claims.lean` is proved in `MeanOfProduct.lean` |
| [`StoredChipsGroupsAudit`](StoredChipsGroupsAudit) | the comparator audit |
| [`NOTICE`](NOTICE) | the code taken from other folders |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel.

## Authors and citation

The Lean code is by Ahmed Bou-Rabee. To cite it, use [`CITATION.cff`](CITATION.cff).

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
