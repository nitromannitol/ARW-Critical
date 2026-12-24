# The point-source ball and odometer for activated random walk, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-point-source.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-point-source.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-point-source-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-point-source-comparator.yml)

> **AI-generated text, unverified.** *The point-source ball and odometer for activated random walk and the stochastic
> sandpile.* [PDF](../../results/06-point-source-shape/source.pdf),
> [source](../../results/06-point-source-shape/source.tex). Produced with AI agents run by A. Bou-Rabee. Version of
> 23 December 2026.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Release `n` particles at the origin of `ℤ^d`, `d ≥ 2`, and let them move by activated random walk until all of them
sleep. This library proves that the set of visited sites is close to a Euclidean ball, and that the number of jumps made
from each site, after rescaling, is close to an explicit radial function. The probability of an exception is
exponentially small in `n^(1/d)`. The shape question is from L. Levine and V. Silvestri, who conjectured a ball for
activated random walk. The theorem assumes nothing beyond `d ≥ 2` and a finite sleep rate `λ > 0`.

This is one half of the main theorem of the text. The other half, on the stochastic sandpile, is proved in
[`sandpile-point-source`](../sandpile-point-source).

## The theorem

**The model.** In activated random walk on `ℤ^d` every particle is active or asleep. An active particle jumps at rate 1
to a uniformly chosen nearest neighbour. When it is alone on its site, it also falls asleep at rate `λ > 0`. A sleeping
particle does not move, and it wakes when another particle arrives.

**Instructions.** The Lean statement reads the system through stacks of instructions. Every site has its own independent
sequence of instructions. Each one says "sleep" with probability `λ/(1+λ)`, and otherwise "jump" to a uniform neighbour.
An active particle uses the next instruction of its site. Continuous time is not formalized.

**The critical density.** Start with independent Poisson numbers of active particles, of mean `ρ`, at the sites of a
large box, and count the instructions used at the origin. The critical density `ρ_c` is the supremum of the means `ρ`
for which this count stays tight as the box grows. It is defined in [`arw-density`](../arw-density).

**The point source.** Start `n` active particles at the origin and let the system settle.

* `V_n` is the set of sites at which at least one instruction is used.
* `u_n(x)`, the odometer, is the number of jumps made from `x`. Sleep instructions are not counted.
* `ω_d` is the volume of the unit ball of `ℝ^d`, `r = (ω_d ρ_c)^(−1/d)`, and `a_n = n^(1/d)`.

A ball of radius `a_n r` has volume `n/ρ_c`. The limit of the odometer is the function

```
F(x) = (2/ω_d) ∫_{|x|}^{r} (t^(1−d) − t r^(−d)) dt   for 0 < |x| < r,        F(x) = 0   for |x| ≥ r.
```

**Theorem 1.1 of the text, for activated random walk.** Let `d ≥ 2` and `0 < λ < ∞`. Then `0 < ρ_c ≤ 1`, and almost
surely `V_n` is finite and `u_n` is finite everywhere. Moreover:

* *The ball.* For every `ε` in `(0, 1)` there are `c > 0` and `C` such that for every `n ≥ 1`, with probability at least
  `1 − C e^(−c a_n)`, `V_n` contains the lattice ball of radius `a_n r (1−ε)^(1/d)` and lies in the lattice ball of
  radius `a_n r (1+ε)^(1/d)`.
* *The odometer.* For every compact `K ⊂ ℝ^d` which does not contain `0` and every `δ > 0` there are `c > 0` and `C`
  such that for every `n ≥ 1`, with probability at least `1 − C e^(−c a_n)`,
  `|n^(−2/d) u_n(⌊a_n x⌋) − F(x)| ≤ δ` for all `x` in `K`.

The two balls have volumes `(1−ε) n/ρ_c` and `(1+ε) n/ρ_c`.

## The main theorems in Lean

| Text | Lean declaration | File |
| --- | --- | --- |
| Theorem 1.1, activated random walk | `ArwPoint.mainARW_holds : MainARW` | [`ArwPoint/Main.lean`](ArwPoint/Main.lean) |

The statement is in [`ArwPoint/PointStatements.lean`](ArwPoint/PointStatements.lean):

```lean
def MainARW : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      MainFor d (instrMeasure d lam) (visited d) (jumps d) (rhoC d lam)

def MainFor {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (V : ℕ → Ω → Set (Site d))
    (u : ℕ → Ω → Site d → ℕ∞) (ρ : ℝ) : Prop :=
  (∀ n : ℕ, ∀ᵐ ω ∂μ, (V n ω).Finite ∧ ∀ x, u n ω x ≠ ⊤) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    μ {ω | ¬ (latticeBall d ((n : ℝ) ^ ((d : ℝ)⁻¹) * critRad d ρ * (1 - ε) ^ ((d : ℝ)⁻¹)) ⊆ V n ω ∧
        V n ω ⊆ latticeBall d ((n : ℝ) ^ ((d : ℝ)⁻¹) * critRad d ρ * (1 + ε) ^ ((d : ℝ)⁻¹)))}
      ≤ ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ((d : ℝ)⁻¹)))) ∧
  (∀ K : Set (E d), IsCompact K → (0 : E d) ∉ K → ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      μ {ω | ∃ x ∈ K, δ < |((u n ω (latticePt d n x)).toNat : ℝ) / (n : ℝ) ^ ((2 : ℝ) / d)
          - profile d ρ x|}
        ≤ ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ((d : ℝ)⁻¹))))
```

The definitions it uses are in `PointStatements.lean` and [`ArwPoint/PointSource.lean`](ArwPoint/PointSource.lean):

```lean
noncomputable def instrMeasure : Measure (Site d → ℕ → Instr d) :=
  Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam

def source (n : ℕ) (ins : Site d → ℕ → Instr d) : Stacks d := (Pi.single 0 n, ins)

def visited (n : ℕ) (ins : Site d → ℕ → Instr d) : Set (Site d) :=
  {x | odometer d (source d n ins) x ≠ 0}

noncomputable def jumps (n : ℕ) (ins : Site d → ℕ → Instr d) (x : Site d) : ℕ∞ :=
  if odometer d (source d n ins) x = ⊤ then ⊤
  else (jumpsOut d (source d n ins) x (odometer d (source d n ins) x).toNat : ℕ∞)

abbrev E := EuclideanSpace ℝ (Fin d)

def toE (x : Site d) : E d := WithLp.toLp 2 fun i => (x i : ℝ)

noncomputable def ballVol : ℝ := (volume (Metric.ball (0 : E d) 1)).toReal

def latticeBall (s : ℝ) : Set (Site d) := {y | ‖toE d y‖ ≤ s}

noncomputable def critRad (ρ : ℝ) : ℝ := (ballVol d * ρ) ^ (-(d : ℝ)⁻¹)

noncomputable def profile (ρ : ℝ) (x : E d) : ℝ :=
  if ‖x‖ < critRad d ρ then
    2 / ballVol d *
      ∫ t in ‖x‖..critRad d ρ, (t ^ ((1 : ℤ) - d) - t * (critRad d ρ ^ d)⁻¹)
  else 0

noncomputable def latticePt (n : ℕ) (x : E d) : Site d := fun i => ⌊(n : ℝ) ^ ((d : ℝ)⁻¹) * x i⌋
```

**How to read the statement.** `Site`, `Instr` and `odometer` are those of [`arw-density`](../arw-density) and
[`arw-monotonicity`](../arw-monotonicity); this `odometer` counts all instructions, and `jumps` only the jumps. The
constants `c` and `C` may depend on everything chosen before them. The bad events are bounded in outer measure, and no
measurability is claimed. The value of `profile` at `0` has no meaning and is not used.

## All numbered results

"Both" in the third column means activated random walk and the stochastic sandpile, and "ARW" activated random walk
only. "Any" means every model of the structure `Model` in
[`ArwPoint/StatementsInner2.lean`](ArwPoint/StatementsInner2.lean), which describes what the proof uses of a particle
model. A dash marks a fact about the lattice or about simple random walk, with no particle model. The names that begin
with `ArwStacks` are theorems of the library [`arw-stacks`](../arw-stacks).

| Text | Lean declaration | Model | Content |
| --- | --- | --- | --- |
| Theorem 1.1 | `mainARW_holds` | ARW | the ball and the odometer of the point source |
| Lemma 2.1 | `ArwStacks.GreenBasic_holds` | — | global bounds for the killed Green function |
| Lemma 2.2 | `ArwStacks.GreenPointwise_holds` | — | pointwise bounds for the Green function of a box |
| Lemma 2.3 | `ArwStacks.HarmDiff_holds` | — | differences of harmonic functions |
| Lemma 2.4 | `walkConc_holds` | — | concentration of visit counts, for deterministic starting numbers |
| Lemma 2.5 | not proved here | sandpile | parity of visit counts; see Scope |
| Lemma 3.1 | the nine theorems listed below | both | the equations of the two-sided stacks, and the shift between the two conditioned laws |
| Lemma 3.2 | `ArwStacks.MeanJumps_holds` | both | the mean number of jumps |
| Lemma 3.3 | the five theorems listed below | both | cycle popping |
| Lemma 3.4 | `ArwStacks.InverseEstimate_holds` | both | the jumps, given the terminal state |
| Proposition 4.1 | `ArwStacks.TestARW_holds`, `ArwStacks.TestSSM_holds` | both | a product bound for events in disjoint cubes |
| Lemma 4.2 | `ArwStacks.PotentialNet_holds` | — | a small net of potentials |
| Lemma 4.3 | `ArwStacks.GoodScale_holds` | — | quadratic approximation of potentials at a good scale |
| Proposition 4.4 | `ArwStacks.FirstARW_proved`, `ArwStacks.FirstSSM_proved` | both | the density along a sequence of cubes |
| Theorem 4.5 | `ArwStacks.ThermoARW_holds`, `ArwStacks.ThermoSSM_holds` | both | from this sequence to all large cubes; the full theorem is in [`arw-thermodynamic`](../arw-thermodynamic) |
| Proposition 5.1 | `highARW_holds` | ARW | domination by the stationary law where the odometer is large |
| Lemmas 5.2, 5.3 | `blockS7_holds` | directions | gradients of the Green function, and the noise of the jump directions |
| Lemma 5.4 | `blockCompact` | any | compactness of the rescaled odometers |
| Proposition 5.5 | `blockPde` | any | the equation of a scaling limit, in the distributional sense only |
| Proposition 5.6 | `grow_holds` | ARW | growth of the odometer |
| Proposition 6.1 | `rhoEqARW_holds` | ARW | the stationary density is `ρ_c` |
| Lemma 7.1 | `CapPair_holds` | ARW | the final bound for pairs of neighbouring sites; the probability of a visit in between is not stated |
| Proposition 7.2 | `emptyPath_holds` | ARW | paths through empty regions, with `H` a natural number |
| Lemma 8.1 | `GlobalBound_holds`, `GreenSums_holds` | ARW | the global bound, and its consequences |
| Proposition 8.2 | `blockKilled` | ARW | convergence of the odometer killed outside a large box |

The parts of the two lemmas on stacks are these theorems of `arw-stacks`:

| Text | Part | Lean declaration |
| --- | --- | --- |
| Lemma 3.1 | least solutions exist, are monotone and restrict to subsets | `LeastExists_holds`, `LeastMonotone_holds`, `LeastRestrict_holds` |
| Lemma 3.1 | the shift and its inverse | `ShiftBijection_holds`, `InverseEquation_holds` |
| Lemma 3.1 | unused directions stay fresh | `FreshDirections_holds` |
| Lemma 3.1 | the probability of the conditioning, and its restriction to subsets | `SelectionProb_holds`, `Heredity_holds` |
| Lemma 3.1 | the terminal state has the stationary law, for activated random walk only | `TerminalLawARW_holds` |
| Lemma 3.3 | popping stops, and its result is unique | `PopStops_holds`, `PopUnique_holds` |
| Lemma 3.3 | the law after popping, and the tail of the number of popped cycles | `PopLaw_holds`, `PopTail_holds` |
| Lemma 3.3 | comparison of the two environments | `PopCompare_holds` |

**Hypotheses in the tables.** These theorems of the tables take other statements of the libraries as hypotheses:

* `CapPair_holds`, `GlobalBound_holds`, `GreenSums_holds`, `blockCompact`, `blockPde` and `blockKilled` of this folder;
* `ShiftBijection_holds` and `FreshDirections_holds` of `arw-stacks`.

All of these statements are proved in the libraries, and [`ArwPoint/Main.lean`](ArwPoint/Main.lean) supplies those that
the main theorem needs. The other theorems of the tables have no such hypothesis.

**Closeness to the text.** The statements of the library are not those of the text word for word, and no person has
compared them. Where a Lean statement is known to differ, the header of its file says how; see
[`StatementsInner2.lean`](ArwPoint/StatementsInner2.lean) and [`StatementsA.lean`](ArwPoint/StatementsA.lean).

## Scope

* **The stochastic sandpile is not in the theorem.** It is proved in
  [`sandpile-point-source`](../sandpile-point-source), without a hypothesis. This folder has only the statement
  `MainSSM`. Its premise `CFTPositive` is the positivity of the critical density of the sandpile (Campailla, Forien and
  Taggi, Theorem 1.1). The premise follows from `strictTwo_holds` of [`critical-densities`](../critical-densities).
* **The identity of `ρ_c` with the stationary density is not in the theorem.** The text states it beside its theorem;
  `MainARW` does not. For activated random walk, `densityTheorem` of [`arw-thermodynamic`](../arw-thermodynamic) says
  that the stationary density on cubes concentrates at `ρ_c`.
* **Proposition 6.1 has another proof here.** It is taken from `density_conjecture_holds` of
  [`arw-density`](../arw-density), which is not the argument of the text. For the sandpile this folder has only the
  statement `RhoEqSSM`; `identSSM_holds` of [`critical-densities`](../critical-densities) proves it without the premise
  `CFTPositive`.
* **Lemma 2.4** is proved for deterministic starting numbers. The Poisson case of the text is not stated.
* **Lemma 2.5** is used for the sandpile only. `WalkParity` is its statement, and
  [`critical-densities`](../critical-densities) proves it in `HighDim/Ident/P3.lean`.
* **Not covered:** dimension one, any process in continuous time, and `λ = ∞`.
* **No rate** better than `exp(−c n^(1/d))` is proved, and no values of `c` and `C` are given.
* **No person has checked the text**, and no person has compared the Lean statements with the literature.

### Literature

* L. Levine and V. Silvestri, *Universality conjectures for activated random walk*, Probab. Surv. 21 (2024), 1-27,
  [arXiv:2306.01698](https://arxiv.org/abs/2306.01698). The text relates its theorem to their Conjectures 1, 6, 10 and
  11. The text speaks there of the density identity too, which `MainARW` does not contain. No person has compared the
  Lean statements with those conjectures.
* C. Hoffman, T. Johnson and M. Junge, *The density conjecture for activated random walk*,
  [arXiv:2406.01731](https://arxiv.org/abs/2406.01731): dimension one.
* Y. Shmalo, *The density and hockey-stick limits for activated random walk on lattice cubes*,
  [10.5281/zenodo.25144440](https://doi.org/10.5281/zenodo.25144440), and *Density, aggregate shape and relaxation for
  activated random walk*, [10.5281/zenodo.25151397](https://doi.org/10.5281/zenodo.25151397), December 2026. Concurrent
  work on the density limit and on the shape from a point source in `d ≥ 2`. We have not checked those papers.
* The credit for the density conjecture and for the facts used about it is given in the README of
  [`arw-density`](../arw-density).

## Checking the proofs

* The library has no `sorry`, and its theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
* The CI workflow scans the sources for forbidden tokens, builds the library, and checks the axioms of every theorem.
* [`ArwPointAudit/`](ArwPointAudit/README.md) restates the theorem using only Mathlib. Its `Challenge.lean` contains the
  one intentional `sorry`. The second workflow checks with
  [leanprover/comparator](https://github.com/leanprover/comparator) that the library proves the restated theorem.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get
lake build ArwPoint ArwStacks
python3 -I scripts/check_axioms.py
./scripts/run_comparators.sh
```

The files of this folder, of `arw-stacks` and of `arw-thermodynamic` build without warnings, apart from the intentional
`sorry` of the audit. The other libraries give three warnings: in `ArwMonotonicity/Sampling.lean` an unreferenced
variable name, in `ArwMonotonicity/Root.lean` a deprecated lemma name, and in `ArwMonotonicity/BeforeCone.lean` an
unused simp argument.

The folder requires [`arw-thermodynamic`](../arw-thermodynamic) and [`arw-stacks`](../arw-stacks) by path. They require
[`arw-density`](../arw-density), which requires [`arw-monotonicity`](../arw-monotonicity), in the same way.
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) is pinned at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## Repository layout

| Path | Contents |
| --- | --- |
| `ArwPoint/PointSource.lean`, `ArwPoint/PointStatements.lean` | the definitions and the theorem |
| `ArwPoint/Main.lean` | the proof of the theorem, assembled from its parts |
| `ArwPoint/RootB.lean` | how the parts give the theorem |
| `ArwPoint/` | the parts of the proof |
| `ArwPointAudit/` | the theorem restated using only Mathlib |
| `scripts/` | the checks that the workflows run |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel. No person has read the argument.

## Authors and citation

The author of the Lean formalization is Ahmed Bou-Rabee. The text it follows is AI-generated and is cited as in the
notice at the top.

## License

Apache 2.0, see [`LICENSE`](LICENSE).
