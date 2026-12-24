import Hyperuniformity.PenaltyEll

/-!
# `PenaltyProj` from three steps

`μ(y) = E[e^{-tJ}; the bits after the drive are y]`. Step a says that `μ` is a slice of the
stationary column on which the projection at the weight `e^{-tw}` is nonnegative. Steps b and c
write the damped mean reward of one further particle through `μ`. Step e writes `D - P D` through
the projection at weight one. Then `twopay_proj` gives the bound.
-/

open MeasureTheory
open scoped ENNReal NNReal Classical
open ArwMonotonicity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys)

/-- `E[e^{-tJ}; the bits after the drive h are y]`. -/
noncomputable def dampCol (w : ∀ k, S.A k → ℝ≥0) (h : S.V → ℕ) (t : ℝ≥0) (y : S.V → Bool) : ℝ :=
  ∫ ω in {ω | S.finalBits h ω = y}, S.damp w h t ω ∂S.law

end Sys

/-- N3, step a. -/
def DampColumn : Prop :=
  ∀ (S : Sys) (w : ∀ k, S.A k → ℝ≥0) (h : S.V → ℕ) (t : ℝ≥0),
    (∀ y, 0 ≤ S.dampCol w h t y) ∧
    (∀ y, S.dampCol w h t y ≤ S.law.real {ω | bits0 ω = y}) ∧
    ∀ x y, 0 ≤ S.Qop (S.tiltW w t) x (S.dampCol w h t) y

/-- N3, steps b and c. -/
def DampReward : Prop :=
  ∀ (S : Sys) (w v : ∀ k, S.A k → ℝ≥0) (h : S.V → ℕ) (t : ℝ≥0) (x : S.V),
    Integrable (fun ω => S.damp w h t ω * (S.addReward v x (S.after h ω)).toReal) S.law ∧
    -(S.walkReward v x) ≤ S.penD w v h t x ∧
    ∫ ω, S.damp w h t ω * (S.addReward v x (S.after h ω)).toReal ∂S.law
      = ∑ y, S.dampCol w h t y * (S.freshReward v x y).toReal

/-- N3, step e. -/
def PenaltyStep : Prop :=
  ∀ (S : Sys) (w v : ∀ k, S.A k → ℝ≥0) (h : S.V → ℕ) (t : ℝ≥0) (x : S.V),
    S.penD w v h t x - ∑ y, S.net.P x y * S.penD w v h t y
      = S.s x * ∑ y, (S.ell v x y).toReal * S.Qop (fun _ _ => 1) x (S.dampCol w h t) y

theorem pN3_of_parts
    (ha : SharedUsed → RestUsed → TimeZeroLaw → LabelledRealizes → WeightFacts → DampColumn)
    (hb : SharedUsed → RestUsed → TimeZeroLaw → LabelledRealizes → WeightFacts → DampReward)
    (he : SharedUsed → RestUsed → TimeZeroLaw → LabelledRealizes → WeightFacts → DampColumn →
      DampReward → PenaltyStep) : pN3 := by
  intro sh re tz lr wf neg S w v h t x
  have a := ha sh re tz lr wf
  have b := hb sh re tz lr wf
  obtain ⟨h0, h1, h2⟩ := a S w h t
  refine ⟨(b S w v h t x).1, (b S w v h t x).2.1, ?_⟩
  rw [he sh re tz lr wf a b S w v h t x]
  exact S.twopay_proj sh re lr wf neg w v t x _ h0 h1 (h2 x)

end ArwLower
