/-
Lines 852, 1227: the response unit at the record length is
`n ^ (1/2 + o(1))`. The lower bound is `A >= 1`, the upper one is part 1 of the theorem on the
critical fluctuations.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ArwHyper

theorem RecordsRateStmt_holds (𝓜 : Set Model) : RecordsRateStmt 𝓜 := by
  intro crit lam ε S h δ hδ
  obtain ⟨K, hK, hb⟩ := crit lam (1 / 2 + δ / 2) h.lam_mem (by linarith)
  have hn : ∀ j, (0 : ℝ) < S.n j := fun j => by exact_mod_cast h.n_pos j
  have hunit : ∀ j, S.unit j = dNorm lam (S.n j) := by
    intro j
    rw [Scales.unit, h.Q_eq, div_self (hn j).ne', Real.one_rpow, mul_one]
  have hncast : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.n_top
  have hpow : Tendsto (fun j => (S.n j : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hδ)).comp hncast
  filter_upwards [h.eps_zero.eventually (gt_mem_nhds hδ), h.low_top.eventually_ge_atTop 1,
    hpow.eventually_ge_atTop K] with j hε hlow hKj
  rw [hunit]
  constructor
  · have hQ1 : S.Q j 1 = dNorm lam (S.n j) * (1 / (S.n j : ℝ)) ^ (1 / 2 - ε j) := by
      rw [h.Q_eq, ite_eq_left (h.n_pos j), Nat.cast_one]
    rw [hQ1, one_div, Real.inv_rpow (hn j).le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (hn j) _), one_mul] at hlow
    refine le_trans ?_ hlow
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h.n_pos j) (by linarith)
  · have hd : dNorm lam (S.n j) ≤ K * (S.n j : ℝ) ^ (1 / 2 + δ / 2) := by
      rw [← h.attained j]
      exact csInf_le ⟨0, fun v hv => hv.1.le⟩
        ⟨mul_pos hK (Real.rpow_pos_of_pos (hn j) _), hb _ (h.n_pos j) _⟩
    refine hd.trans ?_
    calc K * (S.n j : ℝ) ^ (1 / 2 + δ / 2)
        ≤ (S.n j : ℝ) ^ (δ / 2) * (S.n j : ℝ) ^ (1 / 2 + δ / 2) :=
          mul_le_mul_of_nonneg_right hKj (Real.rpow_nonneg (hn j).le _)
      _ = (S.n j : ℝ) ^ (1 / 2 + δ) := by
          rw [← Real.rpow_add (hn j)]
          ring_nf

end ArwHyper

#print axioms ArwHyper.RecordsRateStmt_holds
