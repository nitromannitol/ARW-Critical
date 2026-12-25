import StoredChipsShape.Claims

/-! # The means over small cubes are close to the density (`LocalMeans`)

The limit of the counts is bounded below on a closed box, so for large indices all counts in the box
are of order `L^2`, and local density applies to every small cube inside the box. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

private lemma localMean_isCompact {d : ℕ} (a b : Fin d → ℝ) :
    IsCompact {x : Pt d | ∀ i, a i ≤ x i ∧ x i ≤ b i} := by
  have h : {x : Pt d | ∀ i, a i ≤ x i ∧ x i ≤ b i}
      = (fun v : Fin d → ℝ => (WithLp.toLp 2 v : Pt d)) '' Set.Icc a b := by
    ext x
    constructor
    · intro hx
      exact ⟨fun i => x i, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩ i
      exact ⟨hv.1 i, hv.2 i⟩
  rw [h]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

private lemma localMean_cell {d : ℕ} {L : ℝ} (hL : 0 < L) (y : Site d) :
    cellOf L (L⁻¹ • toPt y) = y := by
  funext k
  have h : L * (L⁻¹ • toPt y) k = (y k : ℝ) := by
    change L * (L⁻¹ * (y k : ℝ)) = (y k : ℝ)
    rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  change ⌊L * (L⁻¹ • toPt y) k⌋ = y k
  rw [h, Int.floor_intCast]

/-- Proof of `LocalMeans`. -/
theorem localMeans_holds : LocalMeans := by
  intro d _ ρ L U η g O hL hLD hO hg hgpos hconv a b hbox δ hδ
  have hK := localMean_isCompact a b
  obtain ⟨c, hc, hcg⟩ := hK.exists_forall_le' (hg.mono hbox) (a := 0)
    fun x hx => hgpos x (hbox hx)
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).1 hconv _ hbox hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (c / 2) (half_pos hc),
    hLD (min δ (c / 2)) (lt_min hδ (half_pos hc)), hL.eventually_gt_atTop 0]
    with k h1 h2 h3 z hz
  refine (h2 z fun y hy => ?_).trans (min_le_left _ _)
  have hyK : (L k)⁻¹ • toPt y ∈ {x : Pt d | ∀ i, a i ≤ x i ∧ x i ≤ b i} := by
    intro i
    have e : ((L k)⁻¹ • toPt y) i = (y i : ℝ) / L k := by
      rw [div_eq_inv_mul]
      rfl
    rw [e]
    exact hz y hy i
  have h4 := h1 _ hyK
  rw [localMean_cell h3, Real.dist_eq] at h4
  have h5 := hcg _ hyK
  have h6 : c / 2 ≤ U k y / L k ^ 2 := by
    have := (abs_lt.1 h4).2
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) ?_
  exact (le_div_iff₀ (pow_pos h3 2)).1 h6

end HeightStacks.Shape
