# Activated random walk with two-sided stacks, in Lean 4

[![CI of arw-incompressibility](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility.yml)
[![Comparator audit of arw-incompressibility](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility-comparator.yml)

This folder is a library of lemmas and has no workflow of its own. The badges are those of
[`arw-incompressibility`](../arw-incompressibility), whose CI also builds this library and checks the axioms of each of
its theorems.

The lemmas come from two texts:

> **AI-generated text, unverified.** *Incompressibility of stationary activated random walk.*
> [PDF](../../results/05-incompressibility/incompressibility.pdf),
> [source](../../results/05-incompressibility/incompressibility.tex). Produced with AI agents run by A. Bou-Rabee.
>
> **AI-generated text, unverified.** *The point-source ball and odometer for activated random walk and the stochastic
> sandpile.* [PDF](../../results/06-point-source-shape/source.pdf),
> [source](../../results/06-point-source-shape/source.tex). Produced with AI agents run by A. Bou-Rabee. Version of
> 23 December 2026.

AI models wrote the texts, and no person has verified their proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Activated random walk on a finite set, with particles removed when they leave it, has a stationary law. This library
represents that law by sequences of instructions indexed by all integers, positive and negative. The representation
allows negative numbers of particles to be added, and the numbers of jumps can be recovered from the final state and the
shifted sequences. From it the library proves a concentration bound: once the density concentrates in a weak sense along
one sequence of cubes, it concentrates on all large cubes, with an error exponentially small in the volume.

The folder states no main theorem of its own. Its lemmas are used by the folders listed under [Scope](#scope).

## The theorem

**The models.** In activated random walk every particle is active or asleep. An active particle jumps at rate 1 to a
random neighbour. When it is alone on its site, it also falls asleep at rate `λ > 0`. A sleeping particle wakes when
another particle arrives. In the stochastic sandpile, a site with at least two particles sends two of them to
independent random neighbours. Here both live on a finite set `V`, and a particle that leaves `V` is removed.

**The network.** A *network* on `V` gives every site a finite alphabet of letters and a law on it. Each letter leads to
a site of `V` or to the sink. `P` is the transition matrix of the walk on `V` which follows random letters, and
`G = (1 − P)^(−1)` is its Green function. The network is *transient* if the powers of `P` tend to `0`.

**The stacks.** Every site carries two sequences indexed by all integers: independent random letters, the *directions*,
and a sequence of *bits*, each 0 or 1. The law of the bits must be invariant under shifts. Two laws matter:

* for activated random walk, the bits are independent and equal to 1 with probability `λ/(1+λ)`;
* for the stochastic sandpile, the bits at each site alternate, and a fair coin decides which comes first.

**The equation.** Put `t_i` particles on site `i`; `t_i` is any integer, also a negative one. Let `z_i` be the number of
particles that ever reach `i`, those put there included, and let `y_i` be the number that jump from `i`. They solve

```
z_j = t_j + (number of the first y_i letters at the sites i that lead to j, summed over i),
y_i = z_i − (bit number z_i at the site i).
```

If `y_i` is negative, letters with index at most `0` are counted with a minus sign. The least solution is used. Its bit
number `z_i` is the final state of the site: 1 if a particle stays there, and 0 if not.

**The conditioning.** The event `F` says that the letters at index zero contain no directed cycle. The event `G₀` says
that no nonempty collection of earlier arrivals can be taken back. The *terminal law* is the law of the final state when
one particle starts at every site, conditioned on `F`.

**The main facts.** Let the network be transient and the law of the bits invariant under shifts.

* `F` and `G₀` have the same probability, `det(1 − P)`, and it is positive.
* For every `t`, shifting the stacks by the least solution carries the law conditioned on `F` to the law conditioned on
  `G₀`.
* The final state has the same law for every `t`. For activated random walk it is the law of the final state of the
  finite system started from one active particle at every site. That this is the stationary law is proved in
  [`arw-density`](../arw-density).
* The mean number of jumps from `i` is `Σ_j G_ji (t_j − p_j)`, where `p_j` is the probability that `j` is occupied.

**From one sequence of cubes to all.** For a state `η` on a cube of side `r`, let `D_r(η)` be the average over the cube
of `|G(η − ρ)|`, divided by `r²`. Suppose that `ρ` is in `[0, 1]` and that `D_r → 0` in probability along some sequence
of sides `r → ∞`. Then for every `δ > 0` there is `c > 0` such that for all large `n`, under the terminal law,

```
P( | (number of particles in the cube of side n) / n^d − ρ | > δ ) ≤ exp(−c n^d).
```

This holds for activated random walk at every `λ > 0` and for the stochastic sandpile, in every dimension `d ≥ 1`. The
library also proves that such a `ρ` and such a sequence exist.

## The main theorems in Lean

| Content | Lean declaration | File |
| --- | --- | --- |
| the representation on one network | `NetPart_holds` | [`ArwStacks/SharedAll.lean`](ArwStacks/SharedAll.lean) |
| from one sequence of cubes to all, activated random walk | `ThermoARWAll_holds : ThermoARWAll` | [`ArwStacks/ThermoARWProof.lean`](ArwStacks/ThermoARWProof.lean) |
| the same for the stochastic sandpile | `ThermoSSM_holds : ThermoSSM` | [`ArwStacks/ThermoARWProof.lean`](ArwStacks/ThermoARWProof.lean) |
| a density and a sequence exist, activated random walk | `FirstARWAll_proved : FirstARWAll` | [`ArwStacks/SharedAll.lean`](ArwStacks/SharedAll.lean) |
| the same for the stochastic sandpile | `FirstSSM_proved : FirstSSM` | [`ArwStacks/SharedAll.lean`](ArwStacks/SharedAll.lean) |

The representation is set up in [`ArwStacks/Sampler.lean`](ArwStacks/Sampler.lean). The network, the event `F`, the two
conditioned laws and the terminal law are:

```lean
structure Net (V : Type u) (A : V → Type v) where
  p : ∀ i, PMF (A i)
  head : ∀ i, A i → Option V

def Fev : Set (Env A) := {ω | net.Acyclic fun i => ω.1 i 0}

noncomputable def lawF (ν : Measure (Bits V)) : Measure (Env A) := (net.law ν)[|net.Fev]

noncomputable def lawG (ν : Measure (Bits V)) : Measure (Env A) := (net.law ν)[|net.Gev]

noncomputable def stat (ν : Measure (Bits V)) : Measure (V → Bool) :=
  Measure.map (fun ω => net.eta ω 1) (net.lawF ν)
```

Here `net.law ν` is the law of the directions and the bits, `ν` is the law of the bits, and `net.eta ω t` is the final
state for the source `t`. The bit laws of the two models are `iidBits` and `parityBits`.

The step from one sequence of cubes to all is in [`ArwStacks/Thermo.lean`](ArwStacks/Thermo.lean):

```lean
noncomputable def meanPot (d r : ℕ) (ρ : ℝ) (η : cube d r → Bool) : ℝ :=
  (∑ x, |pot d (cube d r) (fun y => bitReal (η y) - ρ) x|) / (r : ℝ) ^ (d + 2)

def ThermoFrom (d : ℕ) [NeZero d] (ν : ∀ V : Finset (Site d), Measure (Bits V)) : Prop :=
  ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
        (gridNet d (cube d (r j))).stat (ν (cube d (r j))) {η | ε < meanPot d (r j) ρ η})
      atTop (𝓝 0)) →
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      (gridNet d (cube d n)).stat (ν (cube d n))
          {η | δ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ|}
        ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ d))

def ThermoARWAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam →
    ThermoFrom d fun _ => iidBits fun _ => lam / (1 + lam)

def ThermoSSM : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ThermoFrom d fun _ => parityBits
```

Here `cube d r` is `{0, …, r−1}^d`, `gridNet d V` is the network of simple random walk on `V`, and `pot` applies its
Green function.

## All numbered results

"05" is the text on incompressibility and "06" the text on the point source. The Lean statements are not those of the
texts word for word. A dash means that the text has no number for the fact. Except where the table names it, the file
has the name of the theorem without `_holds`. The other numbered results of the texts belong to
[`arw-incompressibility`](../arw-incompressibility) and [`arw-point-source`](../arw-point-source).

**One network.**

| 05 | 06 | Lean declaration | Content |
| --- | --- | --- | --- |
| Lemma 3.1 | Lemma 3.1 | `LeastExists_holds`, `LeastMonotone_holds`, `LeastRestrict_holds` | the least solutions exist, are monotone in the source, and restrict to subsets |
| Lemma 3.1 | Lemma 3.1 | `SelectionProb_holds`, `Heredity_holds` | the probability `det(1 − P)` of both events, and the second event on subsets |
| Lemma 3.1 | Lemma 3.1 | `ShiftBijection_holds`, `InverseEquation_holds` | the shift between the two conditioned laws, and its inverse |
| Lemma 3.1 | Lemma 3.1 | `TerminalLawSourceFree_holds`, `TerminalLawARW_holds` | the final state has the same law for every source; for activated random walk it is the law of the finite system |
| Lemma 3.1 | — | `ZeroBitTest_holds` | without bits, a solution is least exactly when its last letters have no cycle |
| — | Lemma 3.1 | `FreshDirections_holds` | under either conditioning the letters with positive index stay fresh |
| — | Lemma 3.2 | `MeanJumps_holds` | the mean number of jumps |
| Lemma 3.2 | Lemma 3.3 | `PopStops_holds`, `PopUnique_holds`, `PopLaw_holds` | removing cycles step by step ends, and gives the conditioned law, independent of the numbers of removed letters |
| Lemma 3.2 | Lemma 3.3 | `PopTail_holds`, `PopCompare_holds` | the number of letters removed at `i` is geometric, `P(≥ m) = (1 − 1/G_ii)^m`; comparison of the jumps before and after |
| Lemma 5.1 | Lemma 3.4 | `InverseEstimate_holds`, in `TestProof.lean` | given the final state, the numbers of jumps are close to a potential, for symmetric `P` |
| — | — | `DeleteSites_holds`, `Cofactor_holds` | the cost of deleting sites, as a ratio of determinants |

**Green functions and potentials on `ℤ^d`.** These are facts about simple random walk, with no particle model.

| 05 | 06 | Lean declaration | Content |
| --- | --- | --- | --- |
| Section 4 | Lemma 2.1 | `GreenBasic_holds` | in a cube of side `m`, `d ≥ 2`: the potential of `1` is at most `C m²`, and the Green function at most `C log(2m)` |
| — | Lemma 2.2 | `GreenPointwise_holds`, in `GreenPointwiseAll.lean` | bounds for the Green function of a box from its centre, `d ≥ 2` |
| Section 4 | Lemma 2.3 | `HarmDiff_holds` | differences of order `j` of a harmonic function on a cube of side `s` are of order `s^(−j)` |
| Section 4 | — | `Restriction_holds` | the potential on a subset is the potential minus a harmonic function |
| Lemma 6.2 | Lemma 4.2 | `PotentialNet_holds`, in `PotentialNetAll.lean` | a list of `exp(C (R/r)^d)` states approximates every potential on a cube of side `R` up to `ε r²` |
| Lemma 6.3 | — | `Detect_holds` | a positive average on a cube of side `r` forces a potential of order `r²` |
| — | Lemma 4.3 | `GoodScale_holds`, in `GoodScaleAll.lean` | at one of boundedly many scales a potential is nearly quadratic on the middle half of each of at least half of the subcubes |
| — | — | `DiagDist_holds` | `G(x, x)` is at most `2d` times the `ℓ¹` distance to the complement |
| — | — | `GreenFree_holds`, in `GreenFreeAll.lean` | the Green function of `ℤ^d`, `d ≥ 3`, and a lower bound in large sets |

**Cubes.**

| 05 | 06 | Lean declaration | Content |
| --- | --- | --- | --- |
| — | Proposition 4.1 | `TestARW_holds`, `TestSSM_holds`, in `TestProof.lean` | if an event fixes the potential up to a small error, its probability is at most twice a product over disjoint cubes |
| — | Proposition 4.4 | `FirstARW_proved`, `FirstSSM_proved`, in `SharedAll.lean` | a density and a sequence of cubes along which the potential is small |
| — | Theorem 4.5 | `ThermoARW_holds`, `ThermoSSM_holds`, in `ThermoARWProof.lean` | from this sequence to all large cubes |
| — | — | `StatProduct_holds`, `StatRelabel_holds`, `GridRestrict_holds`, `GridTranslate_holds` | the terminal law on separated sets, and on subsets and translates |

**Facts that the texts do not number.** `PartBRest_holds`, in [`ArwStacks/RestAll.lean`](ArwStacks/RestAll.lean),
collects further facts on one network. One example is an interval of `n` sites with fair steps. There the event `F` has
probability `(n+1)/2^n`. Under `F` the letters at index zero point left up to some place and right after it, and this
place is uniform among the `n+1` possible ones.

**Hypotheses in the tables.** Some theorems of the tables take other statements of the library as hypotheses, for example
`ShiftBijection_holds` and `FreshDirections_holds`. The theorems `NetPart_holds`, `PartB_holds`, `PartBTwo_holds`,
`PartC_holds`, `PartT_holds` and `PartFirst_holds` of [`ArwStacks/SharedAll.lean`](ArwStacks/SharedAll.lean) collect the
statements with these hypotheses proved.

## Scope

* **The density is not identified here.** The library proves concentration at some `ρ` in `[0, 1]`. That `ρ` is the
  critical density is proved in [`arw-thermodynamic`](../arw-thermodynamic) for activated random walk, and in
  [`critical-densities`](../critical-densities) for the stochastic sandpile.
* **The stochastic sandpile.** The theorems for the sandpile concern the terminal law of the stacks with alternating bits.
  `TerminalLawARW`, which identifies the terminal law with that of a finite particle system, is for activated random walk
  only. That the terminal law is stationary for the driven sandpile is proved in
  [`arw-thermodynamic`](../arw-thermodynamic).
* **General bits.** Independence of the stacks on disjoint sets is proved for the two bit laws above only. It is false for
  a general law that is invariant under shifts.
* **No constants.** The statements say that constants exist and give no values.
* **No comparison with the literature.** No person has read the argument, and no person has compared the statements with
  the texts or with the literature.

What is proved for which theorem is said in the folders that use the library. Those that require it directly are
[`arw-incompressibility`](../arw-incompressibility), [`arw-thermodynamic`](../arw-thermodynamic),
[`arw-point-source`](../arw-point-source), [`arw-localization`](../arw-localization), [`arw-spread`](../arw-spread),
[`arw-high-dimension`](../arw-high-dimension), [`arw-hyperuniformity`](../arw-hyperuniformity),
[`arw-hyperuniformity-d1`](../arw-hyperuniformity-d1) and [`arw-paired-d1`](../arw-paired-d1).

## Checking the proofs

* The library has no `sorry`, and its theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
* The CI workflow of [`arw-incompressibility`](../arw-incompressibility) scans the sources of this library for forbidden
  tokens, builds it without warnings, and checks the axioms of every theorem.
* This folder has no comparator audit. The comparator checks main theorems of the folders which use it, and those
  folders say which statements have been restated using only Mathlib.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get
lake build ArwStacks
```

The folder requires [`arw-density`](../arw-density) by path and, through it, [`arw-monotonicity`](../arw-monotonicity).
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) is pinned at commit
`22677ece398a7f064de9d76424a64e118ff97f79`. The lake file switches off the linter for unused section variables.

To check the axioms, run `python3 -I scripts/check_axioms.py` in the folder
[`arw-incompressibility`](../arw-incompressibility) after building it.

## Repository layout

| Path | Contents |
| --- | --- |
| `ArwStacks/Sampler.lean`, `ArwStacks/B5.lean` | the stacks, the conditioned laws, and the statements on one network |
| `ArwStacks/Green.lean` | the Green function on `ℤ^d`, and the statements on it |
| `ArwStacks/Thermo.lean` | the step from one sequence of cubes to all |
| `ArwStacks/Statements.lean` | the other statements, and the collections of statements |
| `ArwStacks/SharedAll.lean`, `ArwStacks/RestAll.lean` | the collections, proved |
| `ArwStacks/` | the proofs |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel.

## Authors and citation

The author of the Lean formalization is Ahmed Bou-Rabee. The texts it follows are AI-generated and are cited as in the
notice at the top.

## License

Apache 2.0, see [`LICENSE`](LICENSE).
