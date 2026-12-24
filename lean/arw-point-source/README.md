# The ball and the odometer of activated random walk from a point source, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-point-source.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-point-source.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-point-source-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-point-source-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It formalizes **one half** of the main theorem of this
text, the half on activated random walk, in `d ≥ 2`:

> **AI-generated text, unverified.** *The point-source ball and odometer for activated random walk and the stochastic
> sandpile.* [PDF](../../results/06-point-source-shape/source.pdf),
> [source](../../results/06-point-source-shape/source.tex). Line numbers "l." below and in the Lean files are those of
> `source.tex` at commit `3a349ca743da0fb055312cb5033cffef651ab37d`.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder. **Two things which the text says with its
theorem are not in the theorem proved here: the stochastic sandpile, which is stated here and proved in
[`sandpile-point-source`](../sandpile-point-source), and the identity of `ρ_c` with the stationary density.**

## The theorem

**The model.** Activated random walk on `ℤ^d`. An active particle jumps to a uniformly chosen nearest neighbour at rate
1. When it is alone on its site, it also falls asleep at rate `λ > 0`. A sleeping particle does not move, and it wakes
when another particle arrives. Here the system is read through stacks of instructions, one independent sequence at each
site: sleep with probability `λ/(1+λ)`, otherwise jump to a uniform neighbour. Continuous time is not formalized.

Start `n` active particles at the origin and let the system settle. Let `V_n` be the set of sites at which at least one
instruction is used, and `u_n(x)` the number of jumps made from `x`. Let `ρ_c` be the fixation threshold `rhoC` of
[`arw-density`](../arw-density#the-critical-density), which is defined from finite boxes, let `ω_d` be the volume of
the unit ball, `r = (ω_d ρ_c)^(−1/d)`, and `a_n = n^(1/d)`.

Let `d ≥ 2` and `0 < λ < ∞`. Then `0 < ρ_c ≤ 1`, the sets `V_n` are finite and `u_n` is finite everywhere, almost
surely, and:

* for every `ε` in `(0, 1)` there are `c > 0` and `C` such that for every `n ≥ 1`, with probability at least
  `1 − C e^(−c a_n)`, `V_n` contains the lattice ball of radius `a_n r (1−ε)^(1/d)` and lies in the lattice ball of
  radius `a_n r (1+ε)^(1/d)`;
* for every compact `K ⊂ ℝ^d` which does not contain `0` and every `δ > 0` there are `c > 0` and `C` such that for
  every `n ≥ 1`, with probability at least `1 − C e^(−c a_n)`,
  `|n^(−2/d) u_n(⌊a_n x⌋) − F(x)| ≤ δ` for all `x` in `K`.

Here `F(x) = (2/ω_d) ∫_{|x|}^{r} (t^(1−d) − t r^(−d)) dt` for `0 < |x| < r`, and `F(x) = 0` for `|x| ≥ r`.

## The statement in Lean

`MainARW` in [`ArwPoint/PointStatements.lean`](ArwPoint/PointStatements.lean), namespace `ArwPoint`;
[`ArwPoint.mainARW_holds`](ArwPoint/Main.lean) proves it, with no hypothesis.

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

and the definitions, in [`ArwPoint/PointSource.lean`](ArwPoint/PointSource.lean) and `PointStatements.lean`:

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

`Site`, `Instr` and `odometer` are those of [`arw-density`](../arw-density) and
[`arw-monotonicity`](../arw-monotonicity). The bad events are bounded in outer measure; no measurability is claimed.
The value of `profile` at `0` has no meaning and is not used.

## What of the text is formalized

The second column names the Lean theorem. In the third, "both" means activated random walk and the stochastic
sandpile, "ARW" activated random walk only, and a dash a fact about the lattice or about simple random walk, with no
particle model. Several theorems of the second column take other statements of the library as hypotheses.
[`ArwPoint/Main.lean`](ArwPoint/Main.lean) proves those and supplies them; `mainARW_holds`, `grow_holds` and
`emptyPath_holds` have no such hypothesis. The statements of the library are not those of the text word for word, and no person has
compared them. Where a Lean statement is known to differ, the header of its file says how
([`StatementsInner2.lean`](ArwPoint/StatementsInner2.lean), [`StatementsA.lean`](ArwPoint/StatementsA.lean)).

| Text | Lean | Models |
| --- | --- | --- |
| Theorem `t:main` (l.67) | `mainARW_holds`; for the sandpile only the statement `MainSSM`; the theorem is proved in [`sandpile-point-source`](../sandpile-point-source) | ARW |
| `l:green_basic` (l.137) | `ArwStacks.GreenBasic_holds` | — |
| `l:green_pointwise` (l.163) | `ArwStacks.GreenPointwise_holds` | — |
| `l:harm_diff` (l.207) | `ArwStacks.HarmDiff_holds` | — |
| `l:walk` (l.234) | `walkConc_holds`, for deterministic starting numbers; the Poisson case of the text is not stated | — |
| `l:parity` (l.253) | not proved here (`WalkParity` is its statement); proved in [`critical-densities`](../critical-densities), `HighDim/Ident/P3.lean`; only the sandpile uses it | sandpile |
| `l:map` (l.318) | `LeastExists_holds`, `LeastMonotone_holds`, `LeastRestrict_holds`, `ShiftBijection_holds`, `InverseEquation_holds`, `FreshDirections_holds`, `SelectionProb_holds`, `Heredity_holds`; that the terminal state has law `π_V` for ARW: `TerminalLawARW_holds` | both, the last for ARW |
| `l:mean` (l.356) | `ArwStacks.MeanJumps_holds` | both |
| `l:pop` (l.372) | `PopStops_holds`, `PopUnique_holds`, `PopLaw_holds`, `PopTail_holds`, `PopCompare_holds` | both |
| `le:inverse` (l.402) | `ArwStacks.InverseEstimate_holds` | both |
| `p:test` (l.451) | `ArwStacks.TestARW_holds`, `TestSSM_holds` | both |
| `le:net` (l.517) | `ArwStacks.PotentialNet_holds` | — |
| `l:good` (l.541) | `ArwStacks.GoodScale_holds` | — |
| `p:first` (l.574) | `ArwStacks.FirstARW_proved`, `FirstSSM_proved` | both |
| `t:thermo` (l.617) | `ArwStacks.ThermoARW_holds`, `ThermoSSM_holds`; see [`arw-thermodynamic`](../arw-thermodynamic) | both |
| `p:high` (l.667) | `highARW_holds` | ARW |
| `l:grad_green` (l.722), `l:dir_lp` (l.757) | `blockS7_holds` | the directions of the jumps |
| `l:compact` (l.825) | `blockCompact` | ARW |
| `p:pde` (l.857) | `blockPde`; the equation in the distributional sense only | ARW |
| `p:grow` (l.904) | `grow_holds` | ARW |
| `p:rho_eq` (l.930) | `rhoEqARW_holds`, from the theorem `density_conjecture_holds` of [`arw-density`](../arw-density), which is not the proof of the text; for the sandpile only the statement `RhoEqSSM`; `identSSM_holds` of [`critical-densities`](../critical-densities) proves it without the premise `CFTPositive` | ARW |
| `l:pair` (l.985) | `CapPair_holds` | ARW |
| `p:empty_path` (l.1025) | `emptyPath_holds`, with `H` a natural number | ARW |
| `l:global_bound` (l.1078) | `GlobalBound_holds` for the bound `e:global`; its consequences are `GreenSums_holds` | ARW |
| `p:killed_conv` (l.1117) | `blockKilled` | ARW |

## What is not proved here

* Theorem `t:main` for the stochastic sandpile. It is proved in [`sandpile-point-source`](../sandpile-point-source),
  without a hypothesis. The statement `MainSSM` of this folder has the premise `CFTPositive`, the positivity of the
  critical density of the sandpile (Campailla, Forien and Taggi, Theorem 1.1), which follows from `strictTwo_holds` of
  [`critical-densities`](../critical-densities).
* The identity of `ρ_c` with the stationary density on cubes, which the text states after its theorem (l.81). `MainARW`
  does not say it. For activated random walk, concentration of the stationary density at `ρ_c` is the theorem
  `densityTheorem` of [`arw-thermodynamic`](../arw-thermodynamic).
* Dimension one.
* Any process in continuous time, and `λ = ∞`.
* No rate better than `exp(−c n^(1/d))`, and no values of `c` and `C`.
* No person has checked the text.

## Literature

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
  [`arw-density`](../arw-density#credit).

## Where to read

* `ArwPoint/PointSource.lean`, `ArwPoint/PointStatements.lean`: the definitions and the theorem.
* `ArwPoint/Main.lean`: the theorem, assembled from the parts of the proof.
* `ArwPoint/RootB.lean`: how the parts give the theorem.
* [`arw-stacks`](../arw-stacks): the representation by stacks of instructions and the lemmas on it.
* [`ArwPointAudit/`](ArwPointAudit/README.md): the theorem restated using only Mathlib.
  `./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
  library proves it.

The theorem has no hypotheses beyond `d ≥ 2` and `λ > 0`. It uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Libraries used

[`arw-thermodynamic`](../arw-thermodynamic) and [`arw-stacks`](../arw-stacks), the folders beside this one, as path
requirements; they require [`arw-density`](../arw-density), which requires [`arw-monotonicity`](../arw-monotonicity),
in the same way. Mathlib at `065356127b1d`, and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## How this was made

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
No person has read the argument, and no person has yet compared the Lean statements with the literature.

## Build

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`.

From this folder:

```bash
lake exe cache get
lake build ArwPoint ArwStacks
python3 -I scripts/check_axioms.py
```

Apart from the intentional `sorry` of `ArwPointAudit/Challenge.lean`, the files of this folder, of `arw-stacks` and of
`arw-thermodynamic` build without warnings. The other libraries give three warnings, which are not changed here:
in `ArwMonotonicity/Sampling.lean` an unreferenced variable name, in `ArwMonotonicity/Root.lean` a deprecated lemma
name, and in `ArwMonotonicity/BeforeCone.lean` an unused simp argument.

## Licence

Apache 2.0, see `LICENSE`.
