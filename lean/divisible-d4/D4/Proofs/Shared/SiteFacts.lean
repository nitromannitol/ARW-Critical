/- The lattice sites whose rescaled points lie in a compact set. -/
import D4.Pieces.Evolution

open scoped Topology

namespace D4

/-- Only finitely many sites have their rescaled point in a compact set. -/
lemma finite_sites_rescaled {N : ℝ} (hN : 0 < N) {K : Set E4} (hK : IsCompact K) :
    {x : Z4 | N⁻¹ • toE x ∈ K}.Finite := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin 4 => Set.Icc (-⌈N * R⌉) ⌈N * R⌉)
    (fun _ => Set.finite_Icc _ _)) ?_
  intro x hx i _
  have h1 : ‖N⁻¹ • toE x‖ ≤ R := by simpa using hR hx
  have h2 : ‖(N⁻¹ • toE x) i‖ ≤ ‖N⁻¹ • toE x‖ := PiLp.norm_apply_le _ i
  have h3 : (N⁻¹ • toE x) i = N⁻¹ * (x i : ℝ) := by simp [toE]
  rw [h3, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hN)] at h2
  have h4 : |(x i : ℝ)| ≤ N * R := by
    have := h2.trans h1
    rwa [inv_mul_le_iff₀ hN] at this
  have h5 : |(x i : ℝ)| ≤ (⌈N * R⌉ : ℝ) := h4.trans (Int.le_ceil _)
  have h6 : |x i| ≤ ⌈N * R⌉ := by exact_mod_cast h5
  exact Set.mem_Icc.2 (abs_le.1 h6)

end D4
