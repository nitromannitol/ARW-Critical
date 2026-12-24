import HyperuniformD1.Balanced.Statements

/-! # The count bound for prefixes at the common scale `n ^ β` -/

open ArwStacks ArwDensity ArwMonotonicity

namespace ArwHyper

theorem NeedCountStmt_holds : NeedCountStmt := by
  intro hF lam β hlam hβ
  obtain ⟨c, C, hc, hC, h1, -⟩ := hF lam hlam β hβ
  refine ⟨c, C, hc, hC, fun n k hk hkn t ht => ?_⟩
  have hk0 : (0 : ℝ) < (k : ℝ) ^ β := Real.rpow_pos_of_pos (by exact_mod_cast hk) β
  have hle : (k : ℝ) ^ β ≤ (n : ℝ) ^ β :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkn) (by linarith)
  have htt : t ≤ t * (n : ℝ) ^ β / (k : ℝ) ^ β := by
    rw [le_div_iff₀ hk0]
    exact mul_le_mul_of_nonneg_left hle (by linarith)
  have hsub : seg 1 k ⊆ seg 1 n :=
    Finset.map_subset_map.2 (Finset.Ico_subset_Ico le_rfl (by omega))
  have h := h1 n 1 k hk hsub _ (ht.trans htt)
  rw [div_mul_cancel₀ _ hk0.ne'] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left htt hc.le))) hC.le)

end ArwHyper
