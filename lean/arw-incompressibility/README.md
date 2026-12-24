# Incompressibility of activated random walk, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-incompressibility-comparator.yml)

A Lean 4 formalization, with Mathlib, of the main theorem of this text:

> **AI-generated text, unverified.** *Incompressibility of stationary activated random walk.*
> Produced with AI agents run by A. Bou-Rabee. Version of 13 December 2026.
> [PDF](../../results/05-incompressibility/incompressibility.pdf) ·
> [source](../../results/05-incompressibility/incompressibility.tex)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Activated random walk is a system of particles on `ℤ^d` that jump at random, fall asleep when alone, and wake each
other. Its stationary state is a random set of sleeping particles with a density `ρ`. The theorem says that this set can
hardly be compressed or thinned out: in a large cube of volume `V`, the probability that the density differs from `ρ`
by at least `δ` is at most `exp(−cV)`, where `c > 0` depends on `δ`. Nothing is assumed beyond dimension `d ≥ 2` and a
positive sleep rate. The question is the incompressibility conjecture of Levine and Silvestri; [Scope](#scope) says how
the two are related.

## The theorem

**The model.** An active particle on `ℤ^d` jumps to a uniformly chosen nearest neighbor at rate 1. When it is alone on
its site, it also falls asleep at rate `λ > 0`. A sleeping particle does not move, and it wakes when another particle
arrives. On a finite set `U`, a particle that leaves `U` is removed.

**The law on a finite set.** Start one active particle at every site of a finite set `U` and wait until every particle
left in `U` sleeps. The random set of occupied sites is an element of `{0,1}^U`, and `π_U` is its law.

**The law on the lattice.** As `U` increases to `ℤ^d`, the laws `π_U` have a limit `π`. It is a translation invariant
probability law on `{0,1}^(ℤ^d)`. The probability under `π` of an event on finitely many sites is the limit of its
probabilities under `π_U`.

Let `d ≥ 2` and `λ > 0`. Let `ρ` be the probability under `π` that the origin is occupied, let `B_L = {1, …, L}^d`, and
let `N_L` be the number of particles in `B_L`. For every `δ > 0` there are `c > 0` and `L_0 ≥ 1` such that:

1. **Upper tail.** For every `L ≥ 1`, `π(N_L ≥ (ρ + δ) L^d) ≤ exp(−c L^d)`. The same bound holds under `π_U` for every
   finite `U ⊇ B_L`.
2. **Lower tail.** For every `L ≥ L_0`, `π(N_L ≤ (ρ − δ) L^d) ≤ exp(−c L^d)`. The same bound holds under `π_U` for every
   finite `U ⊇ B_L`.

The constants depend on `d`, `λ` and `δ`, and not on `L` or `U`.

## The main theorems in Lean

The statement is `Incompressibility` in [`Incompressibility/Statements.lean`](Incompressibility/Statements.lean), in the
namespace `ArwIncompressibility`. The theorem `incompressibility_holds` in
[`Incompressibility/Main.lean`](Incompressibility/Main.lean) proves it, together with four statements that its proof
passes through.

| Theorem 1.1 of the text | Part of `Incompressibility` |
| --- | --- |
| the limit `π` exists | the first conjunct, `∃ μ, IsWiredLimit d lam μ` |
| upper tail for `π` and for `π_U` | the bounds on `upperEv`, for `1 ≤ L` |
| lower tail for `π` and for `π_U` | the bounds on `lowerEv`, for `L0 ≤ L` |

```lean
def Incompressibility : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    (∃ μ : Measure (Site d → Bool), IsWiredLimit d lam μ) ∧
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → ∀ δ : ℝ, 0 < δ →
      ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℕ, 1 ≤ L0 ∧
        (∀ L : ℕ, 1 ≤ L →
          μ.real (upperEv d L (dens d μ + δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d)) ∧
          ∀ U : Finset (Site d), pcube d L ⊆ U →
            wiredPr lam U (upperEv d L (dens d μ + δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d))) ∧
        (∀ L : ℕ, L0 ≤ L →
          μ.real (lowerEv d L (dens d μ - δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d)) ∧
          ∀ U : Finset (Site d), pcube d L ⊆ U →
            wiredPr lam U (lowerEv d L (dens d μ - δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d)))
```

How to read the statement:

* `IsWiredLimit d lam μ` says that `μ` is the limit law `π` described above, and `dens d μ` is `ρ`.
* `pcube d L` is the cube `B_L`.
* `upperEv d L a` is the event that `B_L` contains at least `a L^d` particles. `lowerEv d L a` is the event that it
  contains at most `a L^d`.
* `wiredPr lam U` is the probability under `π_U`, with every site outside `U` read as vacant.

The law `π_U` is `wired d lam U` in [`arw-monotonicity`](../arw-monotonicity). The definitions `IsWiredLimit` and `dens`
are in [`arw-density`](../arw-density).

## All numbered results

The numbers are those of the PDF. Names beginning with `ArwIncompressibility` are in this folder. The others are in
[`arw-stacks`](../arw-stacks) and `arw-monotonicity`.

The Lean statements are not word for word those of the text, and no person has compared them. The column "Content" says
where they are known to differ. An asterisk marks a theorem that takes other statements as hypotheses. All of these are
proved, and the files `Main.lean` supply them.

| Text | Lean declaration | Content |
| --- | --- | --- |
| Theorem 1.1 | `ArwIncompressibility.incompressibility_holds` | the main theorem and four statements of its proof |
| Theorem 2.1, starting particles | `ArwMonotonicity.inputMonotonicity` | more starting particles give a stochastically larger final configuration |
| Theorem 2.1, domain | `ArwMonotonicity.domainMonotonicity` | a larger domain gives a stochastically larger final configuration |
| Corollary 2.2, limit | `ArwMonotonicity.wiredLimit` | the limit `π` exists and is translation invariant |
| Corollary 2.2, blocks | `ArwIncompressibility.BlockProduct_holds` | independent copies of `π_A` on separated blocks `A` lie below `π_U` |
| Corollary 2.2, comparison | `ArwIncompressibility.LimitFacts_holds` | translates, limits and domination, for events on finitely many sites |
| Lemma 3.1, existence | `ArwStacks.LeastExists_holds` | the equation for the jump counts has a least solution |
| Lemma 3.1, terminal law | `ArwStacks.TerminalLawARW_holds` | the final configuration has the law `π_U` |
| Lemma 3.1, inverse | `ArwStacks.InverseEquation_holds` | the negative of the jump counts solves the equation for the shifted stacks |
| Lemma 3.1, normalization | `ArwStacks.SelectionProb_holds` | the conditioning event has probability `det(I − P)`, which is positive |
| Lemma 3.1, subsets | `ArwStacks.Heredity_holds` | the second conditioning event passes to subsets |
| Lemma 3.1, bijection | `ArwStacks.ShiftBijection_holds`* | shifting the stacks by the solution carries one conditioned law to the other |
| Lemma 3.1, freshness | `ArwStacks.FreshDirections_holds`* | the unused instructions stay independent and fresh |
| Lemma 3.2, termination | `ArwStacks.PopStops_holds` | removal of cycles stops almost surely |
| Lemma 3.2, uniqueness | `ArwStacks.PopUnique_holds` | its result does not depend on the order |
| Lemma 3.2, law | `ArwStacks.PopLaw_holds` | the remaining stacks have the conditioned law and are independent of the numbers removed |
| Lemma 3.2, tail | `ArwStacks.PopTail_holds` | the law of the number removed at one site |
| Lemma 3.2, comparison | `ArwStacks.PopCompare_holds` | the solutions before and after the removal |
| Lemma 5.1 | `ArwStacks.InverseEstimate_holds` | the solution is close to its mean given the final configuration, for any symmetric walk on a finite network |
| Lemma 6.1 | `ArwIncompressibility.WeakLimit_holds`* | the potential of `η − ρ` is small. **Weaker than the text**, see [Scope](#scope) |
| Lemma 6.2 | `ArwStacks.PotentialNet_holds` | a finite net of configurations in the norm of potentials, `d ≥ 1` |
| Lemma 6.3 | `ArwStacks.Detect_holds` | an excess of particles in a large cube of side `r` makes the positive part of the potential at least of order `r²` on average, `d ≥ 1` |
| Proposition 7.1 | `ArwStacks.ThermoARW_holds` | not stated as in the text; this more general theorem replaces it, see [Scope](#scope) |
| Lemma 8.1 | `ArwIncompressibility.BoxTail_holds`* | the upper tail on large cubes, for the law of the cube itself |
| Section 8, deletion | `ArwIncompressibility.WiredStack_holds`* | the cost of deleting the particles outside a smaller cube |
| Section 8, Green function | `ArwStacks.DiagDist_holds` | the Green function at a site is at most `2d` times its distance to the boundary |

## Scope

What the theorem does not cover:

* `π_U` is here the law from one active particle at every site. The text describes it as the stationary law of the
  driven chain, and this is not part of the statement. The theorem `driven_stationary` in `arw-density` proves that it
  is the only stationary law of the chain that adds particles at uniformly random sites.
* Nothing is said about the process in continuous time.
* No values are given for `c` and `L_0`, and nothing is said about the variance of the number of particles.
* The lower bounds are stated for `L ≥ L_0` only.
* Nothing is said in dimension one or for `λ = ∞`.
* The theorem checked is the one stated above, and not every remark of the text.
* No person has checked the text, and it has had no separate referee report. No claim of novelty is made.

Where the proof differs from the text:

* **Lemma 6.1.** Let `G` be the Green function of a cube of side `r`. The text proves that `r^(−2) max |G(η − ρ)|` tends
  to `0` in probability, by reflection, compactness and a harmonic limit. The Lean proof shows that `r^(−2)` times the
  *average* of `|G(η − ρ)|` tends to `0` in mean, by expanding in the product sines of the cube. The next step here uses
  only the average.
* **Proposition 7.1.** The text bounds the upper tail on cubes of polynomial size. Lean uses a more general theorem of
  `arw-stacks` in its place. Suppose that the average above tends to `0` in probability along one sequence of cubes
  whose sides tend to infinity. Then on every large cube of side `n` the density is within `δ` of `ρ`, outside
  probability `exp(−c n^d)`.
* **Translates.** Where the text uses convergence that is uniform over translates, the Lean proof uses one inequality.
  Every copy in the concentric half contains a fixed box around its corner. For an increasing event the law `π_U` there
  is smaller.

Relation to the literature:

* L. Levine and V. Silvestri, *Universality conjectures for activated random walk*, Probab. Surv. 21 (2024), 1-27,
  [arXiv:2306.01698](https://arxiv.org/abs/2306.01698): the question. The incompressibility conjecture is in their
  Section 4. The text says which part of it the upper bounds give. No person has compared the Lean statement with the
  conjecture.
* N. Forien, *A new proof of superadditivity and of the density conjecture for Activated Random Walks on the line*,
  [arXiv:2502.02579](https://arxiv.org/abs/2502.02579): the method of the monotonicity in the domain.
* L. Levine and F. Liang, *Exact sampling and fast mixing of activated random walk*, Electron. J. Probab. 29 (2024),
  [arXiv:2110.14008](https://arxiv.org/abs/2110.14008): the stationary law from one particle per site.
* The credit for the facts used from the libraries is in the READMEs of [`arw-density`](../arw-density/README.md) and
  [`arw-monotonicity`](../arw-monotonicity/README.md).

## Checking the proofs

* The library contains no `sorry`. The theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`;
  `scripts/check_axioms.py` checks this.
* [`ArwIncompressibilityAudit/`](ArwIncompressibilityAudit/README.md) restates the theorem using only Mathlib, together
  with the fact that `π_U` is a probability law. Its file `Challenge.lean` contains two intentional `sorry`s, in place
  of the two proofs.
* `./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
  library proves these restated theorems. The workflow behind the second badge runs it.
* The workflow behind the first badge builds the library, scans it for forbidden tokens and checks the axioms.
* No person has read the argument, and no person has yet compared the Lean statements with the literature.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get
lake build Incompressibility ArwStacks
python3 -I scripts/check_axioms.py
```

The folder `arw-stacks` is a path requirement. It requires `arw-density`, which requires `arw-monotonicity`, in the same
way. The other dependency is [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

Apart from the intentional `sorry`s, the files of this folder and of `arw-stacks` build without warnings. The lake file
of `arw-stacks` switches off the linter for unused section variables. The library `arw-monotonicity` gives three
warnings: an unreferenced variable name in `ArwMonotonicity/Sampling.lean`, a deprecated lemma name in
`ArwMonotonicity/Root.lean`, and an unused simp argument in `ArwMonotonicity/BeforeCone.lean`.

## Repository layout

* `Incompressibility/Statements.lean`: the definitions and the theorem.
* `Incompressibility/Pieces.lean`: the statements of the steps.
* `Incompressibility/Root.lean`: the steps give the theorem.
* `Incompressibility/Main.lean`: the theorem without hypotheses.
* `ArwIncompressibilityAudit/`: the theorem restated over Mathlib, for the comparator.
* `scripts/`: the checks named above.

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel.

## Authors and citation

The Lean code is by Ahmed Bou-Rabee. The text is AI-generated and unverified, as said at the top. To cite the
formalization, give this folder of the repository [ARW-Critical](https://github.com/nitromannitol/ARW-Critical) and the
commit.

## License

Apache 2.0, see [`LICENSE`](LICENSE).
