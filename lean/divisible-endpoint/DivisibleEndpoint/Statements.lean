/-
The endpoint `p = 3` for the divisible sandpile on graphs of bounded degree: the goal and the
pieces of its proof. DEFINITIONS ONLY. The objects are those of the library `RWRS`, the
formalization of arXiv:2604.13968; the question is in its last section, on endpoint moment
conditions.

In the pieces, `ν` is the law of `σ - 1` after the values below `-M` have been raised to `-M`.
-/
import RWRS.Setting

open MeasureTheory
open scoped ENNReal

namespace DivisibleEndpoint

universe u

/-- **The goal.** Masses i.i.d. with mean in `[-∞, 1)` and finite third moment of the positive
part, on an infinite connected graph of bounded degree: the expected odometer is bounded
uniformly in the vertex, and the sandpile stabilizes almost surely. These are the words of
`RWRS.stabilization`, with `p = 3` and first moment of the odometer. The hypothesis
`RWRS.HasExtMean ν` follows from the moment condition and is left out. -/
def Goal : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V} [G.LocallyFinite] [Infinite V] [MeasurableSpace V]
    [MeasurableSingletonClass V], G.Connected → ∀ d : ℕ, RWRS.BoundedDegree G d →
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν → RWRS.extMean ν < 1 →
      RWRS.posMoment ν 3 ≠ ⊤ →
        (⨆ v : V, ∫⁻ σ, RWRS.odometerLimit G σ v ∂(RWRS.iidLaw V ν)) ≠ ⊤ ∧
          RWRS.iidLaw V ν {σ : V → ℝ | RWRS.Stabilizes G σ} = 1

/-! ### Objects -/

/-- The mass cut at height `√n`. -/
noncomputable def cut (n : ℕ) (z : ℝ) : ℝ := min z (Real.sqrt n)

/-- The mean of the cut mass. -/
noncomputable def cutMean (ν : Measure ℝ) (n : ℕ) : ℝ := ∫ z, cut n z ∂ν

/-- The `k`-th absolute moment of the cut and centred mass. -/
noncomputable def cutMoment (ν : Measure ℝ) (n k : ℕ) : ℝ :=
  ∫ z, |cut n z - cutMean ν n| ^ k ∂ν

/-- The mean of the part of the mass above `√n`. -/
noncomputable def excessMean (ν : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ z, max (z - Real.sqrt n) 0 ∂ν

variable {V : Type u}

/-- `L_n(v) / deg v`, the coefficient of the mass at `v` in the payoff up to time `n`. -/
noncomputable def coef (G : SimpleGraph V) [G.LocallyFinite] (n : ℕ) (X : ℕ → V) (v : V) : ℝ :=
  (RWRS.localTime n v X : ℝ) / G.degree v

open scoped Classical in
/-- `∑_v coef(v)^k` over the vertices visited before time `n`. -/
noncomputable def powSum (G : SimpleGraph V) [G.LocallyFinite] (n : ℕ) (X : ℕ → V) (k : ℕ) :
    ℝ :=
  ∑ v ∈ (Finset.range n).image X, coef G n X v ^ k

/-- The bound for the sixth moment over the masses, the walk `X` being fixed. The numbers
`a k` stand for the `k`-th absolute moments of one centred mass. -/
noncomputable def phi (G : SimpleGraph V) [G.LocallyFinite] (n : ℕ) (X : ℕ → V)
    (a2 a3 a4 a6 : ℝ) : ℝ :=
  a6 * powSum G n X 6 + 15 * (a4 * powSum G n X 4) * (a2 * powSum G n X 2)
    + 10 * (a3 * powSum G n X 3) ^ 2 + 15 * (a2 * powSum G n X 2) ^ 3

/-- The term of the series that is summed over `n` at the end of the proof. -/
noncomputable def term (s : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(5 : ℝ) / 2) * min s (Real.sqrt n) ^ 6 + max (s - Real.sqrt n) 0

/-! ### Pieces -/

/-- **P1.** The sixth moment of a sum of independent bounded centred variables. -/
def SixthMoment : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (ι : Type u) (Y : ι → Ω → ℝ), (∀ i, Measurable (Y i)) →
      ProbabilityTheory.iIndepFun Y P → (∀ i, ∃ C : ℝ, ∀ ω, |Y i ω| ≤ C) →
      (∀ i, ∫ ω, Y i ω ∂P = 0) → ∀ s : Finset ι,
        ∫ ω, (∑ i ∈ s, Y i ω) ^ 6 ∂P ≤
          (∑ i ∈ s, ∫ ω, |Y i ω| ^ 6 ∂P)
            + 15 * (∑ i ∈ s, ∫ ω, |Y i ω| ^ 4 ∂P) * (∑ i ∈ s, ∫ ω, |Y i ω| ^ 2 ∂P)
            + 10 * (∑ i ∈ s, ∫ ω, |Y i ω| ^ 3 ∂P) ^ 2
            + 15 * (∑ i ∈ s, ∫ ω, |Y i ω| ^ 2 ∂P) ^ 3

/-- **P2.** The walk average of the bound of P1. -/
def WalkPowers : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V} [G.LocallyFinite] [Infinite V], G.Connected →
    ∀ d : ℕ, RWRS.BoundedDegree G d → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : V) (n : ℕ), 1 ≤ n → ∀ a2 a3 a4 a6 : ℝ, 0 ≤ a2 → 0 ≤ a3 → 0 ≤ a4 → 0 ≤ a6 →
        RWRS.walkExp G n x (fun X => phi G n X a2 a3 a4 a6) ≤
          C * (a6 * (n : ℝ) ^ ((7 : ℝ) / 2) + (a4 * a2 + a3 ^ 2) * (n : ℝ) ^ 4
            + a2 ^ 3 * (n : ℝ) ^ ((9 : ℝ) / 2))

/-- **P3.** The walk being fixed, the probability over the masses that the payoff up to time
`n` is positive. -/
def SceneryTail : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V} [G.LocallyFinite] [Countable V], (∀ v, 1 ≤ G.degree v) →
    ∀ d : ℕ, 1 ≤ d → RWRS.BoundedDegree G d → ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      ∀ M m : ℝ, (∀ᵐ z ∂ν, -M ≤ z) → Integrable (fun z => |z| ^ 3) ν → ∫ z, z ∂ν = m →
        m < 0 → ∀ n : ℕ, 1 ≤ n → ∀ X : ℕ → V,
          RWRS.iidLaw V ν {ξ | 0 < RWRS.payoff G ξ n X} ≤
            ENNReal.ofReal ((2 * d / (-m * n)) ^ 6 *
                phi G n X (cutMoment ν n 2) (cutMoment ν n 3) (cutMoment ν n 4)
                  (cutMoment ν n 6))
              + ENNReal.ofReal (2 * d / (-m) * excessMean ν n)

/-- **P4.** The moments of one cut and centred mass under a finite third moment. -/
def TruncMoments : Prop :=
  ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ∀ M m : ℝ, (∀ᵐ z ∂ν, -M ≤ z) →
    Integrable (fun z => |z| ^ 3) ν → ∫ z, z ∂ν = m → m < 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        cutMoment ν n 2 ≤ C ∧ cutMoment ν n 3 ≤ C ∧
          cutMoment ν n 4 ≤ C * Real.sqrt n ∧
          cutMoment ν n 6 ≤ C * (1 + ∫ z, min (max z 0) (Real.sqrt n) ^ 6 ∂ν)

/-- **P5.** The series over the times for one value `s` of the positive part. -/
def SeriesSum : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s →
    ∑' n : ℕ, ENNReal.ofReal (term s (n + 1)) ≤ ENNReal.ofReal (C * s ^ 3)

/-- The expected supremum of the payoff is bounded uniformly in the starting vertex. -/
def CoreBound : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V} [G.LocallyFinite] [Infinite V] [MeasurableSpace V]
    [MeasurableSingletonClass V], G.Connected → ∀ d : ℕ, RWRS.BoundedDegree G d →
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ∀ M m : ℝ, (∀ᵐ z ∂ν, -M ≤ z) →
      Integrable (fun z => |z| ^ 3) ν → ∫ z, z ∂ν = m → m < 0 →
        ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ x : V,
          ∫⁻ z, RWRS.supPayoff G z.1 z.2 ∂(RWRS.jointLaw G ν x) ≤ B

/-- **P6.** The pieces P2 to P5 give the uniform bound. -/
def CoreAssembly : Prop :=
  WalkPowers.{u} → SceneryTail.{u} → TruncMoments → SeriesSum → CoreBound.{u}

end DivisibleEndpoint
