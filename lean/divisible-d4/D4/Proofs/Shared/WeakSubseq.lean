/-
Sequential compactness of uniformly bounded functions against `L^1`: a subsequence
along which every integral against an integrable function converges.  Mathlib only.
-/
import Mathlib

open MeasureTheory Filter
open scoped Topology ENNReal

namespace D4

/-- Functions with values in `[-1, 1]` have a subsequence along which the integral
against every integrable function converges. -/
theorem exists_subseq_tendsto_integral_mul_one {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] (ν : Measure α) [SigmaFinite ν]
    (q : ℕ → α → ℝ) (hm : ∀ n, AEStronglyMeasurable (q n) ν) (hb : ∀ n x, |q n x| ≤ 1) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ f : α → ℝ, Integrable f ν →
      ∃ L : ℝ, Tendsto (fun j => ∫ x, q (k j) x * f x ∂ν) atTop (𝓝 L) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  set e : ℕ → Lp ℝ 1 ν := TopologicalSpace.denseSeq (Lp ℝ 1 ν) with he
  have hint : ∀ (n : ℕ) (f : α → ℝ), Integrable f ν → Integrable (fun x => q n x * f x) ν := by
    intro n f hf
    refine hf.bdd_mul (c := 1) (hm n) (Eventually.of_forall fun x => ?_)
    simpa [Real.norm_eq_abs] using hb n x
  have hle : ∀ (n : ℕ) (f : α → ℝ), Integrable f ν →
      |∫ x, q n x * f x ∂ν| ≤ ∫ x, ‖f x‖ ∂ν := by
    intro n f hf
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hf.norm (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    have : ‖q n x‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hb n x
    exact mul_le_of_le_one_left (norm_nonneg _) this
  have hmem : ∀ n : ℕ, (fun i => ∫ x, q n x * e i x ∂ν) ∈
      Set.pi Set.univ (fun i => Set.Icc (-‖e i‖) ‖e i‖) := by
    intro n i _
    have h := hle n _ (L1.integrable_coeFn (e i))
    rw [← L1.norm_eq_integral_norm] at h
    exact abs_le.mp h
  obtain ⟨L, _, k, hk, hL⟩ :=
    (isCompact_univ_pi fun i => isCompact_Icc).tendsto_subseq hmem
  refine ⟨k, hk, fun f hf => cauchySeq_tendsto_of_complete ?_⟩
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq (Lp ℝ 1 ν)).exists_dist_lt
    (hf.toL1 f) (show 0 < ε / 3 by positivity)
  rw [← he] at hi
  have hi' : Tendsto (fun j => ∫ x, q (k j) x * e i x ∂ν) atTop (𝓝 (L i)) :=
    (tendsto_pi_nhds.mp hL) i
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hi'.cauchySeq (ε / 3) (by positivity)
  have happ : ∀ n : ℕ, dist (∫ x, q n x * f x ∂ν) (∫ x, q n x * e i x ∂ν) < ε / 3 := by
    intro n
    have h1 : ∫ x, q n x * f x ∂ν = ∫ x, q n x * (hf.toL1 f) x ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toL1] with x hx
      rw [hx]
    have h2 : ∫ x, ‖(hf.toL1 f - e i : Lp ℝ 1 ν) x‖ ∂ν
        = ∫ x, ‖(hf.toL1 f) x - e i x‖ ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hf.toL1 f) (e i)] with x hx
      rw [hx, Pi.sub_apply]
    have hsub : Integrable (fun x => (hf.toL1 f) x - e i x) ν :=
      (L1.integrable_coeFn _).sub (L1.integrable_coeFn _)
    rw [h1, Real.dist_eq, ← integral_sub (hint n _ (L1.integrable_coeFn _))
      (hint n _ (L1.integrable_coeFn _))]
    simp_rw [← mul_sub]
    refine lt_of_le_of_lt (hle n _ hsub) ?_
    rw [← h2, ← L1.norm_eq_integral_norm, ← dist_eq_norm]
    exact hi
  refine ⟨N, fun a ha b hb' => ?_⟩
  calc dist (∫ x, q (k a) x * f x ∂ν) (∫ x, q (k b) x * f x ∂ν)
      ≤ dist (∫ x, q (k a) x * f x ∂ν) (∫ x, q (k a) x * e i x ∂ν)
        + dist (∫ x, q (k a) x * e i x ∂ν) (∫ x, q (k b) x * e i x ∂ν)
        + dist (∫ x, q (k b) x * e i x ∂ν) (∫ x, q (k b) x * f x ∂ν) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · exact happ _
        · exact hN a ha b hb'
        · rw [dist_comm]; exact happ _
    _ = ε := by ring

end D4
