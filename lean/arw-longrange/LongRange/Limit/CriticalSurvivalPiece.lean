/-
`CriticalSurvivalPiece`: `θ(ρ_⋆) = o(α^j)`. By monotonicity `θ(ρ_⋆) ≤ θ(ρ_⋆ + ε^(j+1))`, which is
asymptotic to `ε^(j+1) / s`, and `ε ≤ C α`. That `ρ_⋆ + ε^(j+1) ≤ 1` follows from `ρ_⋆ → s < 1`.
-/
import LongRange.StageBLimitPieces

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped Topology

namespace ArwLongrange
namespace StageB

theorem CriticalSurvivalPiece_holds : CriticalSurvivalPiece := by
  intro hM hcrit hloc hmono hmf d hd lam hlam j hj
  obtain ⟨-, c, C, hc, hcC, hb⟩ := hM d hd
  have hC : 0 < C := hc.trans_le hcC
  obtain ⟨α₁, C₁, hα₁, -, hr⟩ := hcrit d hd lam hlam 4 (by norm_num)
  obtain ⟨C₂, α₂, -, hα₂, hL⟩ := hloc d hd lam hlam 4 4 le_rfl le_rfl
  rw [tendsto_iff_seq_tendsto]
  intro α hα
  obtain ⟨h0, hαpos⟩ := tendsto_nhdsWithin_iff.1 hα
  have hmem : ∀ a : ℝ, 0 < a → ∀ᶠ m in atTop, α m ∈ Set.Ioc (0 : ℝ) a := fun a ha => by
    filter_upwards [hαpos, h0.eventually_le_const ha] with m h1 h2
    exact ⟨h1, h2⟩
  have hs0 : 0 < sOf lam := by
    unfold sOf
    positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  have hε : Tendsto (fun m => eps d (α m)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun m => C * α m) ?_ ?_ (by simpa using h0.const_mul C)
    · filter_upwards [hmem (1 / 4) (by norm_num)] with m hm
      exact (mul_pos hc hm.1).le.trans (hb _ hm).1
    · filter_upwards [hmem (1 / 4) (by norm_num)] with m hm
      exact (hb _ hm).2.1
  have hδ : Tendsto (fun m => eps d (α m) ^ (j + 1)) atTop (𝓝 0) := by
    have := hε.rpow_const (p := j + 1) (Or.inr (by linarith))
    rwa [Real.zero_rpow (by linarith : j + 1 ≠ 0)] at this
  -- `ρ_⋆ → s`
  have hρ : Tendsto (fun m => rhoStar d lam (α m)) atTop (𝓝 (sOf lam)) := by
    have hg : Tendsto (fun m => C₁ * eps d (α m) + C₂ * eps d (α m) ^ 4) atTop (𝓝 0) := by
      simpa using (hε.const_mul C₁).add ((hε.pow 4).const_mul C₂)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
    filter_upwards [hmem α₁ hα₁, hmem α₂ hα₂] with m h1 h2
    have e1 := (hr _ h1).1
    have e2 := hL _ h2
    rw [Real.norm_eq_abs]
    calc |rhoStar d lam (α m) - sOf lam|
        ≤ |rhoStar d lam (α m) - rCrit d lam (α m) 4| + |rCrit d lam (α m) 4 - sOf lam| :=
          abs_sub_le _ _ _
      _ ≤ _ := by linarith
  have hsum : ∀ᶠ m in atTop, rhoStar d lam (α m) + eps d (α m) ^ (j + 1) ≤ 1 := by
    have := hρ.add hδ
    rw [add_zero] at this
    exact this.eventually_le_const hs1
  -- the statement at `ρ_⋆` needs a positive `δ` at every index
  have hgood : ∀ᶠ m in atTop, α m ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧
      rhoStar d lam (α m) + eps d (α m) ^ (j + 1) ≤ 1 :=
    (hmem (1 / 4) (by norm_num)).and hsum
  obtain ⟨M, hM'⟩ := eventually_atTop.1 hgood
  rw [← tendsto_add_atTop_iff_nat M]
  set β := fun m => α (m + M) with hβ
  have hβmem : ∀ m, β m ∈ Set.Ioc (0 : ℝ) (1 / 4) := fun m => (hM' _ (by omega)).1
  have hεpos : ∀ m, 0 < eps d (β m) := fun m =>
    (mul_pos hc (hβmem m).1).trans_le (hb _ (hβmem m)).1
  have hβ0 : Tendsto β atTop (𝓝[>] 0) := hα.comp (tendsto_add_atTop_nat M)
  have hlim := hmf d hd lam hlam (j + 1) (by linarith) β (fun m => eps d (β m) ^ (j + 1)) hβ0
    (hδ.comp (tendsto_add_atTop_nat M)) (fun m => Real.rpow_pos_of_pos (hεpos m) _)
    (fun _ => le_rfl)
  have hbound : Tendsto (fun m => C ^ (j + 1) * β m / sOf lam) atTop (𝓝 0) := by
    simpa using ((tendsto_nhds_of_tendsto_nhdsWithin hβ0).const_mul (C ^ (j + 1))).div_const
      (sOf lam)
  have hprod := hlim.mul hbound
  rw [one_mul] at hprod
  refine squeeze_zero (fun m => ?_) (fun m => ?_) hprod
  · exact div_nonneg measureReal_nonneg (Real.rpow_nonneg (hβmem m).1.le _)
  have hα0 := (hβmem m).1
  have hδ0 : 0 < eps d (β m) ^ (j + 1) := Real.rpow_pos_of_pos (hεpos m) _
  have hρ0 : 0 ≤ rhoStar d lam (β m) := Real.sInf_nonneg fun r hr => hr.1.1
  have hθ : theta d lam (β m) (rhoStar d lam (β m))
      ≤ theta d lam (β m) (rhoStar d lam (β m) + eps d (β m) ^ (j + 1)) :=
    hmono d lam _ _ _ hd hlam (hβmem m) hρ0 (by linarith) (hM' _ (by omega)).2
  have hδle : eps d (β m) ^ (j + 1) ≤ C ^ (j + 1) * β m * β m ^ j := by
    calc eps d (β m) ^ (j + 1) ≤ (C * β m) ^ (j + 1) :=
          Real.rpow_le_rpow (hεpos m).le (hb _ (hβmem m)).2.1 (by linarith)
      _ = C ^ (j + 1) * β m * β m ^ j := by
          rw [Real.mul_rpow hC.le hα0.le, Real.rpow_add hα0, Real.rpow_one]
          ring
  have hθ0 : 0 ≤ theta d lam (β m) (rhoStar d lam (β m) + eps d (β m) ^ (j + 1)) :=
    measureReal_nonneg
  change theta d lam (β m) (rhoStar d lam (β m)) / β m ^ j ≤ _
  set t := theta d lam (β m) (rhoStar d lam (β m) + eps d (β m) ^ (j + 1)) with ht
  set e := eps d (β m) ^ (j + 1) with he
  have hαj : 0 < β m ^ j := Real.rpow_pos_of_pos hα0 _
  have hR : t / (e / sOf lam) * (C ^ (j + 1) * β m / sOf lam)
      = t * (C ^ (j + 1) * β m) / e := by
    have := hs0.ne'
    have := hδ0.ne'
    field_simp
  rw [hR, div_le_div_iff₀ hαj hδ0]
  calc _ ≤ t * e := mul_le_mul_of_nonneg_right hθ hδ0.le
    _ ≤ t * (C ^ (j + 1) * β m * β m ^ j) := mul_le_mul_of_nonneg_left hδle hθ0
    _ = t * (C ^ (j + 1) * β m) * β m ^ j := by ring

end StageB
end ArwLongrange
