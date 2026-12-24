/-
Letters read one at a time.

`FreshSigns`, `FreshMoments`: an exploration of an independent array reads an independent
sequence, so sums of predictable weights times a centred function of the letter read are
martingales. `ReadOrder`: the stabilizations of the model are such an exploration of the
instructions, which can be read on after the last toppling.

This file has statements only.
-/
import ArwInterface.Model
import LatticeProb.Prob.ProductMeasuresAndResampling.ExplorationCond

open MeasureTheory Filter LatticeProb ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwInterface

/-! ### Explorations of an independent array -/

/-- `f t` depends only on what the exploration `idx` has read before the step `t`. -/
def Predictable {ι α β : Type} (idx : ℕ → (ι → α) → ι) (f : ℕ → (ι → α) → β) : Prop :=
  ∀ (t : ℕ) (ω ω' : ι → α),
    (∀ s < t, idx s ω = idx s ω' ∧ ω (idx s ω) = ω' (idx s ω)) → f t ω = f t ω'

/-- The first `N` terms of the sum of `w t` times `h` of the letter read at the step `t`. -/
def readSum {ι α : Type} (idx : ℕ → (ι → α) → ι) (h : α → ℝ) (w : ℕ → (ι → α) → ℝ) (N : ℕ)
    (ω : ι → α) : ℝ :=
  ∑ t ∈ Finset.range N, w t ω * h (ω (idx t ω))

/-- The sum of the squares of all terms. -/
noncomputable def readSq {ι α : Type} (idx : ℕ → (ι → α) → ι) (h : α → ℝ)
    (w : ℕ → (ι → α) → ℝ) (ω : ι → α) : ℝ≥0∞ :=
  ∑' t, ENNReal.ofReal ((w t ω * h (ω (idx t ω))) ^ 2)

/-- The martingale identity. If the sum of the squares of the terms has finite mean, then the sums
converge almost surely and in `L^2` to a limit with mean `0`, whose second moment is that mean.
No bound on the number of steps; a stop is a weight `0`. -/
def FreshSigns : Prop :=
  ∀ (ι α : Type) [Countable ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] (h : α → ℝ), (∀ a, |h a| ≤ 1) → ∫ a, h a ∂ν = 0 →
    ∀ idx : ℕ → (ι → α) → ι, IsExploration (X := fun _ => α) idx →
      ReadsOnlyRevealed (X := fun _ => α) idx →
    ∀ w : ℕ → (ι → α) → ℝ, (∀ t, Measurable (w t)) → (∃ B : ℝ, ∀ t ω, |w t ω| ≤ B) →
      Predictable idx w →
    ∫⁻ ω, readSq idx h w ω ∂Measure.infinitePi (fun _ : ι => ν) ≠ ⊤ →
    ∃ S : (ι → α) → ℝ, MemLp S 2 (Measure.infinitePi fun _ : ι => ν) ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun _ : ι => ν),
        Tendsto (fun N => readSum idx h w N ω) atTop (𝓝 (S ω))) ∧
      Tendsto (fun N => eLpNorm (readSum idx h w N - S) 2 (Measure.infinitePi fun _ : ι => ν))
        atTop (𝓝 0) ∧
      ∫ ω, S ω ∂Measure.infinitePi (fun _ : ι => ν) = 0 ∧
      ∫⁻ ω, ENNReal.ofReal (S ω ^ 2) ∂Measure.infinitePi (fun _ : ι => ν)
        = ∫⁻ ω, readSq idx h w ω ∂Measure.infinitePi (fun _ : ι => ν)

/-- The moments of order `p ≥ 2` (Burkholder, Davis, Gundy). The constant depends on `p` only; the
right side may be infinite. -/
def FreshMoments : Prop :=
  ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ (ι α : Type) [Countable ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
      [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
      (ν : Measure α) [IsProbabilityMeasure ν] (h : α → ℝ), (∀ a, |h a| ≤ 1) → ∫ a, h a ∂ν = 0 →
      ∀ idx : ℕ → (ι → α) → ι, IsExploration (X := fun _ => α) idx →
        ReadsOnlyRevealed (X := fun _ => α) idx →
      ∀ (w : ℕ → (ι → α) → ℝ) (B : ℝ), (∀ t, Measurable (w t)) → 0 ≤ B → (∀ t ω, |w t ω| ≤ B) →
        Predictable idx w →
      ∀ S : (ι → α) → ℝ,
        (∀ᵐ ω ∂Measure.infinitePi (fun _ : ι => ν),
          Tendsto (fun N => readSum idx h w N ω) atTop (𝓝 (S ω))) →
        ∫⁻ ω, ENNReal.ofReal (|S ω| ^ p) ∂Measure.infinitePi (fun _ : ι => ν)
          ≤ ENNReal.ofReal C *
              (∫⁻ ω, readSq idx h w ω ^ (p / 2) ∂Measure.infinitePi (fun _ : ι => ν)
                + ENNReal.ofReal (B ^ p))

/-! ### The model as an exploration -/

/-- A position of the instructions: a site and an index. -/
abbrev Coord := Site 1 × ℕ

/-- Independent instructions, one for each position. -/
noncomputable def coordLaw (lam : ℝ) : Measure (Coord → Instr 1) :=
  Measure.infinitePi fun _ : Coord => instrLaw 1 lam

/-- The instructions of the model read by positions have the law `coordLaw`. -/
def UncurryLaw : Prop :=
  ∀ lam : ℝ, 0 < lam →
    MeasurePreserving (fun (ins : Site 1 → ℕ → Instr 1) (c : Coord) => ins c.1 c.2)
      (insLaw lam) (coordLaw lam)

/-- The sign of an instruction has mean `0` (a sleep instruction has sign `0`). -/
def SignMean : Prop :=
  ∀ lam : ℝ, 0 < lam → ∫ e, (signOf e : ℝ) ∂instrLaw 1 lam = 0

/-- For every first state, every choice of the addition sites and every numbers `q j` there is an
exploration of the instructions in three phases, which follow each other: `0`, the topplings of the
`n` stabilizations; `1`, reading on in the list of each `j` up to its jump instruction number
`q j`, if that was not reached; `2`, positions which play no part. The phases `0` and `1` read each
list in its order (every outcome). Almost surely the phase `0` reads exactly the instructions used,
and the phases `0` and `1` read exactly those together with all positions before which there are
fewer than `q j` jump instructions. -/
def ReadOrder : Prop :=
  ∀ (n : ℕ) (lam : ℝ), 0 < lam → ∀ (ξ : dom n → Bool) (X : Fin n → dom n) (q : ℕ → ℕ),
    ∃ (idx : ℕ → (Coord → Instr 1) → Coord) (phase : ℕ → (Coord → Instr 1) → Fin 3),
      IsExploration (X := fun _ => Instr 1) idx ∧
      ReadsOnlyRevealed (X := fun _ => Instr 1) idx ∧
      (∀ t, Measurable (phase t)) ∧
      Predictable idx phase ∧
      (∀ ω, Monotone fun t => phase t ω) ∧
      (∀ ω t, phase t ω ≠ 2 → ∀ k < (idx t ω).2, ∃ s < t, idx s ω = ((idx t ω).1, k)) ∧
      ∀ᵐ ω ∂coordLaw lam,
        (∀ c : Coord, (∃ t, phase t ω = 0 ∧ idx t ω = c) ↔
          c.1 ∈ dom n ∧ c.2 < (final n (ξ, X, Function.curry ω)).2.1 c.1) ∧
        (∀ c : Coord, (∃ t, phase t ω ≠ 2 ∧ idx t ω = c) ↔
          c.1 ∈ dom n ∧ (c.2 < (final n (ξ, X, Function.curry ω)).2.1 c.1 ∨
            jumpsOut 1 (0, Function.curry ω) c.1 c.2 < q (c.1 0).toNat))

end ArwInterface
