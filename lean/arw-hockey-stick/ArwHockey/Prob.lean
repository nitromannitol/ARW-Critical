import ArwHockey.Box

/-!
Convergence in probability at a fixed time, from the uniform bound on the mean.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity
open scoped Topology NNReal

namespace ArwHockey

theorem probPiece : ProbPiece := by
  intro hM hH d lam hd hlam t ht ε hε
  have htime : Tendsto (fun L : ℕ => (⌊t * (L : ℝ) ^ d⌋₊ : ℝ) / (L : ℝ) ^ d) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht).comp (tendsto_volume hd)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with L hL
    refine ha.trans_le (Finset.sum_nonneg fun y _ => ?_)
    exact (hM d lam hd hlam _ (vbox_nonempty d hL) _).1.1 y
  · set η : ℝ := ε * a / 3 with hη
    have hη0 : 0 < η := by positivity
    filter_upwards [eventually_ge_atTop 1, hH d lam hd hlam η hη0,
      htime.eventually (Metric.closedBall_mem_nhds t hη0)] with L hL hmean hclose
    obtain ⟨⟨hnn, hsum⟩, _⟩ := hM d lam hd hlam _ (vbox_nonempty d hL) ⌊t * (L : ℝ) ^ d⌋₊
    set k := ⌊t * (L : ℝ) ^ d⌋₊ with hk
    rw [Real.dist_eq] at hclose
    have htot : ∑ y, chain d lam (vbox d L) k y * |frac y - curve d lam t| ≤ η + η := by
      have h : ∀ y : vbox d L → Bool, chain d lam (vbox d L) k y * |frac y - curve d lam t| ≤
          chain d lam (vbox d L) k y * |frac y - curve d lam ((k : ℝ) / (L : ℝ) ^ d)| +
            chain d lam (vbox d L) k y * η := fun y => by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hnn y)
        refine (abs_sub_le _ (curve d lam ((k : ℝ) / (L : ℝ) ^ d)) _).trans ?_
        exact add_le_add le_rfl ((curve_sub_curve_le d lam _ _).trans hclose)
      refine (Finset.sum_le_sum fun y _ => h y).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
      exact add_le_add (hmean k) le_rfl
    have hmarkov : (∑ y ∈ Finset.univ.filter
          (fun y : vbox d L → Bool => ε < |frac y - curve d lam t|),
          chain d lam (vbox d L) k y) * ε ≤
        ∑ y, chain d lam (vbox d L) k y * |frac y - curve d lam t| := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left h.le (hnn y)
      · exact mul_nonneg (hnn y) (abs_nonneg _)
    refine lt_of_mul_lt_mul_right ((hmarkov.trans htot).trans_lt ?_) hε.le
    have : η + η = 2 / 3 * (a * ε) := by rw [hη]; ring
    rw [this]
    have h0 : 0 < a * ε := mul_pos ha hε
    linarith

#print axioms probPiece

end ArwHockey
