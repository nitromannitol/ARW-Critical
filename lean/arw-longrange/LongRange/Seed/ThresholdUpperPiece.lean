import LongRange.StageBThreshold
import LongRange.WalkMassPiece

/-!
# The long-range walk, second stage: the upper bound on the critical density

Survival has positive probability at `r_h + ε^k`, and this density lies in `[0, 1]` for small `α`;
hence `r_c ≤ r_h + ε^k`.
-/

namespace ArwLongrange
namespace StageB

theorem ThresholdUpperPiece_holds : ThresholdUpperPiece := by
  intro hSurv hCrit d hd lam hlam k h hk hh
  obtain ⟨α₁, δ₁, hα₁, hδ₁, hθ⟩ := hSurv d hd lam hlam k h hk hh (1 / 2) (by norm_num)
  obtain ⟨α₂, C₁, hα₂, hC₁, hcr⟩ := hCrit d hd lam hlam h (by omega)
  obtain ⟨-, c, C, hc, hcC, hW⟩ := WalkMassPiece_holds d hd
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have hs0 : 0 < sOf lam := div_pos hlam (by linarith)
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  set e : ℝ := min δ₁ (min 1 ((1 - sOf lam) / (C₁ + 1))) with he_def
  have he : 0 < e :=
    lt_min hδ₁ (lt_min one_pos (div_pos (by linarith) (by linarith)))
  refine ⟨min α₁ (min α₂ (min (1 / 4) (e / C))),
    lt_min hα₁ (lt_min hα₂ (lt_min (by norm_num) (div_pos he hC))), fun α hα => ?_⟩
  obtain ⟨hα0, hαle⟩ := hα
  have hle1 : α ≤ α₁ := hαle.trans (min_le_left _ _)
  have hle2 : α ≤ α₂ := hαle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle4 : α ≤ 1 / 4 :=
    hαle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hleC : α ≤ e / C :=
    hαle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hlo, hhi, -, -⟩ := hW α ⟨hα0, hle4⟩
  have hε : 0 < eps d α := lt_of_lt_of_le (mul_pos hc hα0) hlo
  have hεe : eps d α ≤ e := by
    refine hhi.trans ?_
    rw [le_div_iff₀ hC] at hleC
    linarith
  have hεδ : eps d α ≤ δ₁ := hεe.trans (min_le_left _ _)
  have hε1 : eps d α ≤ 1 := hεe.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεs : eps d α ≤ (1 - sOf lam) / (C₁ + 1) :=
    hεe.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpow : eps d α ^ k ≤ eps d α := pow_le_of_le_one hε.le hε1 (by omega)
  have hpow0 : 0 < eps d α ^ k := pow_pos hε k
  have hr0 : 0 ≤ rCrit d lam α h := Real.sInf_nonneg fun r hr => hr.1.1
  have hr1 : rCrit d lam α h + eps d α ^ k ≤ 1 := by
    have h1 := (abs_le.mp (hcr α ⟨hα0, hle2⟩).1).2
    rw [le_div_iff₀ (by linarith)] at hεs
    nlinarith
  have hpos : 0 < theta d lam α (rCrit d lam α h + eps d α ^ k) := by
    refine lt_of_lt_of_le ?_ (hθ α ⟨hα0, hle1⟩ _ ⟨le_rfl, hpow.trans hεδ⟩)
    exact div_pos (mul_pos (by norm_num) hpow0) hs0
  exact csInf_le ⟨0, fun r hr => hr.1.1⟩ ⟨⟨add_nonneg hr0 hpow0.le, hr1⟩, hpos⟩

end StageB
end ArwLongrange
