import D4.Stage3.Statements3

/-! The tests `φ_ε^x(z) = ε^{-4} φ((z - x)/ε)` (l.1957): they are tests, and their integral and
the integral of their absolute value do not depend on `ε` and `x`. -/

open MeasureTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped Topology

namespace D4

theorem isTestFn_shrink {φ : E4 → ℝ} (hφ : IsTestFn Set.univ φ) {ε : ℝ} (hε : 0 < ε) (x : E4) :
    IsTestFn Set.univ (shrink ε x φ) := by
  refine ⟨?_, ?_, Set.subset_univ _⟩
  · exact contDiff_const.mul (hφ.1.comp ((contDiff_id.sub contDiff_const).const_smul _))
  · have h : HasCompactSupport fun z : E4 => φ (ε⁻¹ • (z - x)) := by
      have he : (fun z : E4 => φ (ε⁻¹ • (z - x))) =
          φ ∘ ((Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero ε⁻¹ (inv_pos.2 hε).ne')) := by
        funext z; rfl
      rw [he]
      exact hφ.2.1.comp_homeomorph _
    exact h.mul_left

/-- The substitution `z = x + ε w`. -/
theorem integral_shrink_mul (φ g : E4 → ℝ) {ε : ℝ} (hε : 0 < ε) (x : E4) :
    ∫ z, g z * shrink ε x φ z = ∫ w, g (x + ε • w) * φ w := by
  have h1 : ∫ w : E4, g (x + ε • w) * φ w =
      ∫ w : E4, (fun z : E4 => g (x + z) * φ (ε⁻¹ • z)) (ε • w) := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  have h2 := Measure.integral_comp_smul (volume : Measure E4)
    (fun z : E4 => g (x + z) * φ (ε⁻¹ • z)) ε
  have h3 : ∫ z : E4, g z * φ (ε⁻¹ • (z - x)) = ∫ z : E4, g (x + z) * φ (ε⁻¹ • z) := by
    rw [← integral_add_left_eq_self (fun z : E4 => g z * φ (ε⁻¹ • (z - x))) x]
    simp only [add_sub_cancel_left]
  rw [h1, h2, ← h3, finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [shrink]
  ring

theorem integral_shrink (φ : E4 → ℝ) {ε : ℝ} (hε : 0 < ε) (x : E4) :
    ∫ z, shrink ε x φ z = ∫ w, φ w := by
  simpa using integral_shrink_mul φ (fun _ => 1) hε x

theorem integral_abs_shrink (φ : E4 → ℝ) {ε : ℝ} (hε : 0 < ε) (x : E4) :
    ∫ z, |shrink ε x φ z| = ∫ w, |φ w| := by
  have h : ∀ z, |shrink ε x φ z| = shrink ε x (fun w => |φ w|) z := fun z => by
    simp only [shrink, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hε 4))]
  simp only [h]
  exact integral_shrink _ hε x

end D4
