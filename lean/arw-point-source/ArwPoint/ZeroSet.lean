/-
A bounded distributional Laplacian of a continuous function vanishes almost everywhere on the zero
set of the function. For the limit equation.
-/
import ArwPoint.CutIdentity

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace ArwPoint

open Moll

theorem ZeroSet_holds : ZeroSet := by
  intro cut second level d hd Ω hΩ U f hU hfm hB hdist
  refine ae_iff.2 (measure_null_of_locally_null _ fun x hx => ?_)
  have hxΩ : x ∈ Ω := by
    by_contra h
    exact hx fun h' => absurd h' h
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hxΩ)
  let χ : ContDiffBump x := ⟨r / 2, r, by positivity, half_lt_self hr⟩
  have hχ : Test (χ : E d → ℝ) := ⟨χ.contDiff, χ.hasCompactSupport⟩
  have hχs : tsupport (χ : E d → ℝ) ⊆ Ω := by
    rw [χ.tsupport_eq]
    exact hsub
  refine ⟨_, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x (half_pos hr)), ?_⟩
  obtain ⟨g, G, hg, hG, hGd, hGf⟩ := cut d hd Ω hΩ U f hU hfm hB hdist χ hχ.1 hχ.2 hχs
  set v : E d → ℝ := fun y => χ y * U y with hv
  have hvc : Continuous v := continuous_cut hΩ hU hχ.continuous hχs
  have hvs : HasCompactSupport v := hχ.2.mul_right
  have hv2 : MemLp v 2 volume := hvc.memLp_of_hasCompactSupport hvs
  obtain ⟨H, hH, htr⟩ := second d hd v G g hvc hvs hG hg hGd
  have l1 : ∀ᵐ y : E d, ∀ j, v y = 0 → g j y = 0 :=
    ae_all_iff.2 fun j => level d v (g j) _ hv2 (hg j).1 (hg j).2
  have l2 : ∀ᵐ y : E d, ∀ j, g j y = 0 → H j j y = 0 :=
    ae_all_iff.2 fun j => level d (g j) (H j j) _ (hg j).1 (hH j j).1 (hH j j).2
  have key : ∀ᵐ y : E d, ¬(y ∈ {z | ¬(z ∈ Ω → U z = 0 → f z = 0)}
      ∧ y ∈ Metric.ball x (r / 2)) := by
    filter_upwards [l1, l2, htr, hGf] with y h1 h2 h3 h4 ⟨hbad, hy⟩
    have h1χ : ∀ z ∈ Metric.ball x (r / 2), χ z = 1 := fun z hz =>
      χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    have hint : y ∈ interior ((χ : E d → ℝ) ⁻¹' {1}) :=
      interior_maximal (fun z hz => h1χ z hz) Metric.isOpen_ball hy
    refine hbad fun _ hU0 => ?_
    have hv0 : v y = 0 := by simp [hv, hU0]
    rw [← h4 hint, ← h3]
    exact Finset.sum_eq_zero fun j _ => h2 j (h1 j hv0)
  have := ae_iff.1 key
  simp only [not_not] at this
  exact this

end ArwPoint
