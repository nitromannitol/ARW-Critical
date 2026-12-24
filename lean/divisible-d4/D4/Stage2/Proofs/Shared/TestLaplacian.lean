/- The Laplacian of a smooth compactly supported test function is a test function. -/
import LatticeProb.Analysis.Sobolev.Defs
import Mathlib.Analysis.InnerProductSpace.Laplacian

open LatticeProb.Sobolev

namespace D4

/-- The Laplacian of a test function on `D` is a test function on `D`. -/
theorem testFn_laplacian {d : ℕ} {D : Set (Space d)} {ψ : Space d → ℝ} (hψ : IsTestFn D ψ) :
    IsTestFn D (Laplacian.laplacian ψ) := by
  have hle : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := le_of_eq rfl
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.1.fderiv_right hle).fderiv_right hle
  have e : Laplacian.laplacian ψ = fun z => ∑ i, fderiv ℝ (fderiv ℝ ψ) z
      (stdOrthonormalBasis ℝ (Space d) i) (stdOrthonormalBasis ℝ (Space d) i) := by
    funext z
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis ψ
      (stdOrthonormalBasis ℝ (Space d))]
    exact Finset.sum_congr rfl fun i _ => by simp [iteratedFDeriv_two_apply]
  have h0 : ∀ z, z ∉ tsupport ψ → Laplacian.laplacian ψ z = 0 := by
    intro z hz
    have hz' : z ∉ tsupport (fderiv ℝ (fderiv ℝ ψ)) := fun h =>
      hz (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
    rw [e]
    simp [image_eq_zero_of_notMem_tsupport hz']
  have hsub : tsupport (Laplacian.laplacian ψ) ⊆ tsupport ψ :=
    closure_minimal (fun z hz => by_contra fun h => hz (h0 z h)) (isClosed_tsupport ψ)
  refine ⟨?_, HasCompactSupport.intro hψ.2.1 h0, hsub.trans hψ.2.2⟩
  rw [e]
  exact ContDiff.sum fun i _ => (h2.clm_apply contDiff_const).clm_apply contDiff_const

end D4
#print axioms D4.testFn_laplacian
