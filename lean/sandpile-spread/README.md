# The stochastic sandpile below its critical density, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/sandpile-spread.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/sandpile-spread.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/sandpile-spread-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/sandpile-spread-comparator.yml)

A Lean 4 formalization, with Mathlib, of the main theorem of this text **for the stochastic sandpile, in dimension
`d ≥ 2`**:

> **AI-generated text, unverified.** *The Poisson fixation threshold, local odometers, and exponential confinement in two
> stochastic sandpiles.* Produced with AI agents run by A. Bou-Rabee. Version of 13 December 2026.
> [PDF](../../results/07-subcritical-behavior/spread.pdf) ·
> [source](../../results/07-subcritical-behavior/spread.tex)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Put particles at random on `ℤ^d`. As long as some site holds at least two particles, let such a site send two of them to
random neighbours. Below a critical density `ρ_c` only finitely many jumps are made from every site. The theorem says how
strongly: the number of jumps from a site has a stretched exponential tail, and particles started in a box rarely get
far out of it. It also says that a box driven by added particles settles at the same density `ρ_c`. Nothing is assumed
beyond `d ≥ 2`.

The text states its theorem for two models, activated random walk and the stochastic sandpile, in every dimension
`d ≥ 1`. **This folder treats the stochastic sandpile for `d ≥ 2`.** Activated random walk for `d ≥ 2` is in
[`arw-spread`](../arw-spread). The theorem for both models and every `d ≥ 1`, dimension one included, is proved in
[`arw-localization`](../arw-localization).

## The theorem

**The model.** In the stochastic sandpile on `ℤ^d`, a site with at least two particles topples. Two of its particles then
jump, each independently, to a uniformly chosen nearest neighbour. A site with at most one particle is stable.

**Directions.** The Lean statement has no clock. Every site has its own independent sequence of uniform directions, and
each jump from the site uses the next one. The *odometer* `u(x)` is the number of jumps made from `x` when all of `ℤ^d`
is stabilized, two for each toppling.

**The critical density.** Start with independent Poisson numbers of particles, of mean `p`, at all sites of `ℤ^d`. The
critical density `ρ_c` is the supremum of the means `p` for which `u(0)` is finite almost surely.

**The driven chain.** Fix a finite set of sites. Add a particle at a uniformly chosen site, stabilize the set, with
particles removed when they leave it, and repeat. This is a Markov chain on configurations with at most one particle at
each site.

Let `d ≥ 2` and `B_R = {-R, ..., R}^d`. Then `0 < ρ_c ≤ 1`, and:

* **(i) Concentration of the stationary density.** On every box `B_R` the driven chain has exactly one stationary law. For
  every `δ > 0` there are `c > 0` and `C` such that the following holds for every `R ≥ 1`. Under the stationary law on
  `B_R`, the density of particles differs from `ρ_c` by more than `δ` with probability at most `C exp(−c |B_R|)`.
* **(ii) Tail of the odometer.** Let the Poisson numbers have mean `p < ρ_c`. There are `c > 0` and `C` with
  `P(u(0) ≥ k) ≤ C exp(−c √k)` for every `k ≥ 1`. In particular `u(0)` has finite moments of every order.
* **(iii) Confinement.** Let `p < ρ_c`, and put the Poisson particles of mean `p` on `B_R` only. There are `c > 0` and `C`
  such that for every `R ≥ 1` some particle leaves `B_{2R}` with probability at most `C exp(−cR)`.

## The main theorems in Lean

The statement is `SpreadSandpile` in [`SandpileSpread/Statements.lean`](SandpileSpread/Statements.lean), in the namespace
`SandpileSpread`. The proof is `spreadSandpile_holds` in [`SandpileSpread/Main.lean`](SandpileSpread/Main.lean).

| Theorem 1.1 of the text | Part of `SpreadSandpile` | How Lean says it |
| --- | --- | --- |
| (i) concentration of the stationary density | `ConcentrationAt` | there is exactly one stationary law on each box, and the bound holds for every stationary law |
| (ii) tail of the odometer | `OdometerTailS` | the odometer of `ℤ^d` is a supremum over finite sets of sites, and `⊤` where it is infinite |
| (ii) moments of the odometer | `OdometerMomentsS` | every natural power has a finite integral |
| (iii) confinement | `ConfinementS` | "some particle leaves `B_{2R}`" is read as: one of the jumps from a site of `B_{2R}` ends outside `B_{2R}` |

```lean
def SpreadSandpile : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d →
    0 < rhoCS d ∧ rhoCS d ≤ 1 ∧
      ConcentrationAt d (rhoCS d) ∧ OdometerTailS d ∧ OdometerMomentsS d ∧ ConfinementS d
```

with, in the same file,

```lean
def ConcentrationAt (d : ℕ) [NeZero d] (ρ : ℝ) : Prop :=
  (∀ R : ℕ, ∃! p : (box d R → Bool) → ℝ, ArwThermodynamic.Sandpile.IsStationary p) ∧
  ∀ δ : ℝ, 0 < δ → ∃ C c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
    ∀ p : (box d R → Bool) → ℝ, ArwThermodynamic.Sandpile.IsStationary p →
      ∑ x ∈ Finset.univ.filter
          (fun x : box d R → Bool => δ < |(occ x : ℝ) / ((box d R).card : ℝ) - ρ|), p x
        ≤ C * Real.exp (-c * ((box d R).card : ℝ))
```

```lean
def OdometerTailS (d : ℕ) [NeZero d] : Prop :=
  ∀ p : ℝ≥0, p < rhoCS d → ∃ C c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
    sLaw d p {ω | (k : ℕ∞) ≤ sOdometer d ω 0} ≤ ENNReal.ofReal (C * Real.exp (-c * Real.sqrt k))
```

```lean
def OdometerMomentsS (d : ℕ) [NeZero d] : Prop :=
  ∀ p : ℝ≥0, p < rhoCS d → ∀ n : ℕ,
    ∫⁻ ω, (ENat.toENNReal (sOdometer d ω 0)) ^ n ∂sLaw d p < ⊤
```

```lean
def sCut (d R : ℕ) (ω : SStacks d) : SStacks d :=
  (fun x => if x ∈ box d R then ω.1 x else 0, ω.2)

def SLeaves (d n : ℕ) (ω : SStacks d) : Prop :=
  ∃ y ∈ box d n, ∃ k : ℕ, (k : ℕ∞) < sOdometer d ω y ∧ nbr y (ω.2 y k) ∉ box d n

def ConfinementS (d : ℕ) [NeZero d] : Prop :=
  ∀ p : ℝ≥0, p < rhoCS d → ∃ C c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
    sLaw d p {ω | SLeaves d (2 * R) (sCut d R ω)} ≤ ENNReal.ofReal (C * Real.exp (-c * R))
```

How to read the statement:

* `rhoCS` is `ρ_c`, and `box d R` is `B_R`.
* `SStacks d` consists of a number of particles and a sequence of directions at every site. `sLaw d p` is the law in which
  the numbers are Poisson of mean `p`, the directions are uniform, and all of them are independent.
* `sOdometer` is `u`. It is defined in
  [`ArwPoint/PointStatements.lean`](../arw-point-source/ArwPoint/PointStatements.lean), as is `rhoCS`.
* `IsStationary p` says that `p` is a stationary law of the driven chain. It is defined in
  [`Thermodynamic/Sandpile/Statements.lean`](../arw-thermodynamic/Thermodynamic/Sandpile/Statements.lean).
* `occ x` is the number of occupied sites of `x`.
* `nbr y (ω.2 y k)` is the site to which the jump number `k` from `y` goes, where the jumps are numbered from 0.
* `sCut d R` removes the particles outside `B_R` and keeps the directions.
* The constants `c` and `C` may depend on everything chosen before them.

## All numbered results

The numbers are those of the PDF. `SandpileSpread` is this folder. The other names begin with the namespace of the folder
that has the proof: `SandpilePoint` is [`sandpile-point-source`](../sandpile-point-source), `ArwHighDim` is
[`critical-densities`](../critical-densities), `ArwPoint` is [`arw-point-source`](../arw-point-source), `ArwStacks` is
[`arw-stacks`](../arw-stacks), and `ArwThermodynamic` is [`arw-thermodynamic`](../arw-thermodynamic).

The Lean statements are not word for word those of the text, and no person has compared them. The column "Content" says
where they are known to differ. An asterisk marks a theorem that takes other statements as hypotheses. All of these are
proved in the folders named above, and `spreadSandpile_holds` has no hypothesis.

The stacks of Lemma 3.1 carry a direction and a bit at every index. The lemma is proved for every stationary law of the
bits. The sandpile has alternating bits with a fair random start at each site, and `ArwStacks.BitLawsStationary_holds`
says that this law is stationary.

| Text | Lean declaration | Content |
| --- | --- | --- |
| Theorem 1.1, stochastic sandpile | `SandpileSpread.spreadSandpile_holds` | the main theorem, `d ≥ 2` |
| Lemma 2.1 | `ArwStacks.GreenBasic_holds` | bounds on the Green function of a finite set; `d ≥ 2`. The bound on the exit time in continuous time is not stated |
| Lemma 2.2 | `ArwStacks.HarmDiff_holds` | differences of order `j` of discrete harmonic functions, on cubes of side at least `4 · 2^(j−1)`; the text has side at least 4 |
| Lemma 2.3 | `ArwPoint.walkConc_holds` | concentration of visit counts of independent walks; `d ≥ 1`, deterministic starting numbers. The Poisson case is not stated |
| Lemma 2.4 | `ArwHighDim.ParityPiece_holds`* | an upper bound for the probability that the visit counts have given parities; `d ≥ 2` |
| Lemma 3.1 (i), existence | `ArwStacks.LeastExists_holds` | the equation for the jump counts has a least solution |
| Lemma 3.1 (i), monotonicity | `ArwStacks.LeastMonotone_holds` | the least solution increases with the source |
| Lemma 3.1 (i), restriction | `ArwStacks.LeastRestrict_holds` | the least solution on a subset |
| Lemma 3.1 (i), bijection | `ArwStacks.ShiftBijection_holds`* | shifting the stacks by the solution carries one conditioned law to the other |
| Lemma 3.1 (i), inverse | `ArwStacks.InverseEquation_holds` | the negative of the jump counts solves the equation for the shifted stacks |
| Lemma 3.1 (i), freshness | `ArwStacks.FreshDirections_holds`* | the unused directions stay independent and fresh |
| Lemma 3.1 (i), normalization | `ArwStacks.SelectionProb_holds` | the conditioning event has probability `det(I − P)`, which is positive |
| Lemma 3.1 (i), subsets | `ArwStacks.Heredity_holds` | the second conditioning event passes to subsets |
| Lemma 3.1 (i), terminal law | `ArwThermodynamic.Sandpile.statInvariant_holds` | the law of the final configuration on the stacks is stationary for the driven sandpile |
| Lemma 3.1 (i), mean | `ArwStacks.MeanJumps_holds` | the mean of the jump counts in terms of the Green function |
| Lemma 3.1 (ii), termination | `ArwStacks.PopStops_holds` | removal of cycles stops almost surely |
| Lemma 3.1 (ii), uniqueness | `ArwStacks.PopUnique_holds` | its result does not depend on the order |
| Lemma 3.1 (ii), law | `ArwStacks.PopLaw_holds` | the remaining stacks have the conditioned law and are independent of the numbers removed |
| Lemma 3.1 (ii), tail | `ArwStacks.PopTail_holds` | the law of the number removed at one site |
| Lemma 3.1 (ii), comparison | `ArwStacks.PopCompare_holds` | the solutions before and after the removal |
| Lemma 3.1 (iii) | `ArwStacks.InverseEstimate_holds` | the solution is close to its mean given the final configuration |
| Proposition 3.2 | `ArwThermodynamic.Sandpile.sandpileDensityTheorem` | concentration of the density on large cubes at some `ρ` in `[0, 1]`; `d ≥ 1` |
| Section 5, identity of the densities | `ArwHighDim.identSSM_holds` | the number `ρ` of Proposition 3.2 is `ρ_c`; `d ≥ 2` |
| Proposition 4.1 | `SandpilePoint.highSSM` | high jump counts on a cube, `d ≥ 1` |
| Lemma 4.2 | `ArwPoint.blockS7_holds` | bounds on the noise from the directions of the jumps, `d ≥ 1` |
| Proposition 4.3 (i), compactness | `SandpilePoint.compactC` | rescaled jump counts have uniformly convergent subsequences, `d ≥ 1` |
| Proposition 4.3 (i), equation | `SandpilePoint.pdeC` | the limit equation, in the sense of distributions only, `d ≥ 1` |
| Proposition 4.3 (ii) | `ArwHighDim.grow_ssm`* | off the critical density, bounded quadratic odometers are exponentially unlikely, `d ≥ 2` |
| Lemma 5.1 | `SandpilePoint.CapPairPiece_holds`* | the pair estimate, for the sandpile written as activated random walk; the middle term of the text is not stated |
| Proposition 5.2 | `SandpilePoint.EmptyPathPiece_holds`* | long paths through an empty region are unlikely, for the sandpile written as activated random walk; `d ≥ 1`, the height `H` is a natural number |
| Section 5, tail of the odometer | `SandpileSpread.BoxTailPiece_holds`* | the tail in finite volume, uniform over lattice cubes and their sites |

The proofs in this folder are those of the last steps. Each has the file of its name, without `_holds`.

| Step | Lean declaration | Content |
| --- | --- | --- |
| part (i) | `BoxConcPiece_holds`* | from large cubes to the boxes `B_R`, `R ≥ 1`, with uniqueness of the stationary law |
| part (ii) | `TailPiece_holds`* | from lattice cubes to `ℤ^d` |
| part (ii) | `MomentsPiece_holds`* | the moments, from the tail |
| part (iii) | `ArrivePiece_holds`* | a site to which a particle jumps is visited also in the description as activated random walk |
| part (iii) | `ConfineDetPiece_holds`* | if a particle leaves `B_{2R}`, then either some site of `B_{3R}` makes many jumps, or there is a long path through an empty region |
| part (iii) | `ConfinePiece_holds`* | both events are exponentially unlikely |

For part (iii) the sandpile is written as activated random walk. At every site, one uses a list in which the entries
number 0, 3, 6, … are sleep instructions and the other entries are the directions of the sandpile in order. The numbers
of jumps are the same. The README of [`sandpile-point-source`](../sandpile-point-source) explains these lists.

## Scope

What the theorem does not cover:

* **Activated random walk.** For that model and `d ≥ 2` the theorem is proved in [`arw-spread`](../arw-spread).
* **Dimension one.** The theorem of this folder has `d ≥ 2`. The theorem for every `d ≥ 1` is
  `SpreadLine.spreadSandpileAll_holds` in [`arw-localization`](../arw-localization), which builds on this folder.
* **Continuous time.** The statement is about sequences of directions. That `rhoCS` is the threshold of fixation of the
  continuous-time sandpile is not formalized.
* **The values of `c` and `C`.**
* **Measurability.** The probabilities in parts (ii) and (iii) are bounded in outer measure, and no measurability is
  claimed.
* **Means above `ρ_c`.** The statement does not say that infinitely many jumps are made from the origin there.

Where the statement has a different form than the text:

* The text writes `π_V` for the stationary law. Lean says that there is exactly one stationary law on `B_R`, and bounds
  every stationary law.
* The bounds `0 < ρ_c ≤ 1` are part of the Lean statement. The text gives them before its theorem.
* In Lean the supremum of an unbounded set of numbers is `0`. The conclusion `0 < rhoCS d` excludes this case.

Where the proof differs from the text:

* The text cites Campailla, Forien and Taggi for `ρ_c > 0`. The Lean proof does not use a result from the literature
  here: it takes a lower bound for `ρ_c` from `strictTwo_holds` of [`critical-densities`](../critical-densities).

Relation to the literature:

* L. T. Rolla and V. Sidoravicius, *Absorbing-state phase transition for driven-dissipative stochastic dynamics on ℤ*,
  Invent. Math. 188 (2012), 127-150, [arXiv:0908.1152](https://arxiv.org/abs/0908.1152): the representation by
  sequences of instructions at the sites.
* C. Campailla, N. Forien and L. Taggi, *The critical density of the Stochastic Sandpile Model*,
  [arXiv:2410.18905](https://arxiv.org/abs/2410.18905): the text cites it for `ρ_c > 0`.
* C. Campailla and N. Forien, *Stochastic Sandpile Model: exact sampling and complete graph*,
  [arXiv:2507.01572](https://arxiv.org/abs/2507.01572): the text builds on it for the stationary law of the sandpile.
* L. Levine and V. Silvestri, *Universality conjectures for activated random walk*, Probab. Surv. 21 (2024), 1-27,
  [arXiv:2306.01698](https://arxiv.org/abs/2306.01698): conjectures on the stationary density of activated random walk,
  to which the text relates part (i).
* T. Johnson and J. Richey, *The odometer in subcritical activated random walk*, Electron. Commun. Probab. 31 (2026),
  no. 74, [arXiv:2510.05514](https://arxiv.org/abs/2510.05514): the stretched exponential tail of the odometer of
  activated random walk in dimension one.

No person has compared the Lean statements with these works.

## Checking the proofs

* The library contains no `sorry`. Its theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`;
  `scripts/check_axioms.py` checks this.
* The workflow behind the first badge scans the sources for forbidden tokens, builds the library and checks the axioms.
* [`SandpileSpreadAudit/`](SandpileSpreadAudit/README.md) restates the theorem using only Mathlib. Its file
  `Challenge.lean` contains one intentional `sorry`, in place of the proof.
* The workflow behind the second badge checks with [leanprover/comparator](https://github.com/leanprover/comparator) that
  the library proves this restated theorem.
* No person has read the argument, and no person has compared the Lean statements with the text.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get
lake build SandpileSpread
python3 -I scripts/check_axioms.py
python3 -I scripts/check_pair.py
lake build SandpileSpreadAudit
./scripts/run_comparators.sh
```

The folder requires [`sandpile-point-source`](../sandpile-point-source) and [`arw-spread`](../arw-spread) by path. These
two require [`critical-densities`](../critical-densities), [`arw-point-source`](../arw-point-source),
[`arw-thermodynamic`](../arw-thermodynamic), [`arw-stacks`](../arw-stacks), [`arw-density`](../arw-density),
[`arw-monotonicity`](../arw-monotonicity) and [`arw-paired-d1`](../arw-paired-d1). The other dependency is
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## Repository layout

| Path | Contents |
| --- | --- |
| `SandpileSpread/Statements.lean` | the definitions and the statement of the theorem |
| `SandpileSpread/Pieces.lean` | the statements of the steps |
| `SandpileSpread/Root.lean` | how the steps give the theorem |
| `SandpileSpread/Main.lean` | the theorem |
| `SandpileSpread/Shared.lean` | small lemmas that several steps use |
| `SandpileSpread/` | the proofs of the steps |
| `SandpileSpreadAudit/` | the theorem restated using only Mathlib |
| `scripts/` | the checks that the workflows run |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel. No person has read the argument. Details are in
[`formalization.yaml`](formalization.yaml).

## Authors and citation

The author of the Lean formalization is Ahmed Bou-Rabee; see [`CITATION.cff`](CITATION.cff). The text it follows is
AI-generated and is cited as in the notice at the top.

## License

Apache 2.0, see [`LICENSE`](LICENSE). [`NOTICE`](NOTICE) says what is taken from other folders.
