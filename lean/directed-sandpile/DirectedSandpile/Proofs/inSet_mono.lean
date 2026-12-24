/-
The condition from below passes to open subsets: a test function of the smaller set is
cut off to one of the larger set, without changing it near the point of contact.
-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

theorem inSet_mono (S : Set (SymMat d × ℝ)) (U V : Set (ℝ × Rd d)) (hU : IsOpen U) (hUV : U ⊆ V)
    (v : ℝ × Rd d → ℝ) (h : InSet S V v) : InSet S U v := by
  intro φ hφ z hz hmin
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU z hz
  let f : ContDiffBump z := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  have hsupp : tsupport f ⊆ U := by
    rw [f.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show ρ / 2 < ρ by linarith)).trans hball
  set ψ : ℝ × Rd d → ℝ := fun y => f y * φ y with hψ
  have hψs : ContDiff ℝ ∞ ψ := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ U
    · exact f.contDiff.contDiffAt.mul (hφ.contDiffAt (hU.mem_nhds hy))
    · have h0 : (f : ℝ × Rd d → ℝ) =ᶠ[𝓝 y] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun hc => hy (hsupp hc)
      have h1 : ψ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [h0] with x hx
        simp only [hψ, hx, Pi.zero_apply, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  have heq : ψ =ᶠ[𝓝 z] φ := by
    filter_upwards [f.eventuallyEq_one] with x hx
    simp only [hψ, hx, Pi.one_apply, one_mul]
  have hmin' : IsLocalMin (fun y => v y - ψ y) z := by
    have he : (fun y => v y - φ y) =ᶠ[𝓝 z] fun y => v y - ψ y := by
      filter_upwards [heq] with x hx
      rw [hx]
    have hz' : v z - φ z = v z - ψ z := by rw [heq.eq_of_nhds]
    filter_upwards [hmin, he] with x h1 h2
    rw [← h2, ← hz']
    exact h1
  have hmem := h ψ hψs.contDiffOn z (hUV hz) hmin'
  have hdt : dt ψ z = dt φ z := by
    simp only [dt, heq.fderiv_eq]
  have hdx : ∀ j : Fin d, dx j ψ =ᶠ[𝓝 z] dx j φ := fun j => by
    filter_upwards [heq.fderiv (𝕜 := ℝ)] with x hx
    simp only [dx, hx]
  have hhess : hess ψ z = hess φ z := by
    ext i j
    show fderiv ℝ (dx j ψ) z (0, EuclideanSpace.single i 1) =
      fderiv ℝ (dx j φ) z (0, EuclideanSpace.single i 1)
    rw [(hdx j).fderiv_eq]
  have hsym : symHess ψ z = symHess φ z := by
    apply Subtype.ext
    simp only [symHess, hhess]
  rwa [hsym, hdt] at hmem

end DirectedSandpile
