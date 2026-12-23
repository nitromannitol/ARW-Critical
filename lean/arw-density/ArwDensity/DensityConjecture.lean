import ArwDensity.AboveThreshold
import ArwDensity.DensityExists
/-
Activated random walk, the density conjecture from the lemmas. The last theorem takes `MissAbove` and
`LossBelow`, two facts from Rolla's theorems, as hypotheses. Both are proved in this library
(`missAbove_holds`, `lossBelow_holds`); the theorems without them are in
`DensityConjectureFinal.lean`.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

/-! ### The theorems from the lemmas -/

theorem densLeOfMiss : DensLeOfMiss :=
  fun _ _ hd hlam r hr hmiss μ hμ => dens_le_of_miss hd hlam r hr hmiss μ hμ

theorem leDensOfLoss : LeDensOfLoss :=
  fun _ _ hd hlam r hloss μ hμ => le_dens_of_loss hd hlam r hloss μ hμ

/-- The density conjecture with the two hypotheses `MissAbove` and `LossBelow`. The theorem
without them is `density_conjecture_holds`. -/
theorem density_conjecture_of_rolla : DensityConjectureOfRolla := by
  intro d lam hd hlam H1 H3
  obtain ⟨μ, hμ⟩ := exists_isWiredLimit (d := d) hd hlam
  have hb := dens_bounds hd hlam μ hμ
  have h0 : 0 ≤ dens d μ := measureReal_nonneg
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, (m : ℝ) = dens d μ := ⟨⟨dens d μ, h0⟩, rfl⟩
  have hge : rhoC d lam ≤ m := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    have h := le_dens_of_loss hd hlam r (H3 r hr) μ hμ
    rw [← hm] at h
    exact_mod_cast h
  have hle : m ≤ rhoC d lam := by
    refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
    have hr0 : 0 < r := bot_lt_of_lt hr
    have h := dens_le_of_miss hd hlam r hr0 (H1 r hr) μ hμ
    rw [← hm] at h
    exact_mod_cast h
  have heq : dens d μ = (rhoC d lam : ℝ) := by rw [← hm, le_antisymm hle hge]
  have hl : (0 : ℝ) < lam / (1 + lam) := div_pos hlam (by linarith)
  have hpos : (0 : ℝ) < rhoC d lam := by rw [← heq]; exact lt_of_lt_of_le hl hb.1
  have hone : (rhoC d lam : ℝ) ≤ 1 := by rw [← heq]; exact hb.2
  refine ⟨by exact_mod_cast hpos, by exact_mod_cast hone, ?_, μ, hμ, heq⟩
  rw [← heq]
  exact mean_cube (wired d lam) (family_wired hd hlam) μ hμ hd

end ArwDensity
