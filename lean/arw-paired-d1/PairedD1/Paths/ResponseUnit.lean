/-
The unit function of the limit: `q 1 = 1` and the two ratio bounds.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

theorem QStmt_holds (𝓜 : Set Model) : QStmt 𝓜 := by
  intro lam b B κ q S hS
  have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hS.n_top
  have hn1 : ∀ᶠ j in atTop, 1 ≤ S.n j := hS.n_top.eventually_ge_atTop 1
  have hunit : ∀ᶠ j in atTop, 0 < S.unit j := hn1.mono fun j hj => hS.pos j _ hj
  have hdiv : ∀ l : ℝ, 0 < l →
      Tendsto (fun j => (⌊l * (S.n j : ℝ)⌋₊ : ℝ) / S.n j) atTop (𝓝 l) := fun l hl =>
    (tendsto_nat_floor_mul_div_atTop hl.le).comp hn
  have hq : ∀ l : ℝ, 0 < l →
      Tendsto (fun j => S.Q j ⌊l * (S.n j : ℝ)⌋₊ / S.unit j) atTop (𝓝 (q l)) := fun l hl =>
    hS.conv _ l hl (hdiv l hl)
  have hbig : ∀ l : ℝ, 0 < l → ∀ᶠ j in atTop, 1 ≤ ⌊l * (S.n j : ℝ)⌋₊ := fun l hl =>
    (tendsto_nat_floor_atTop.comp (hn.const_mul_atTop hl)).eventually_ge_atTop 1
  have hB : 0 < B := lt_of_lt_of_le hS.b_pos hS.b_le
  have h1 : q 1 = 1 := by
    have hself : Tendsto (fun j => (S.n j : ℝ) / S.n j) atTop (𝓝 1) := by
      refine Tendsto.congr' (hn1.mono fun j hj => ?_) tendsto_const_nhds
      have : (S.n j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      exact (div_self this).symm
    have h2 := hS.conv S.n 1 one_pos hself
    have h3 : Tendsto (fun j => S.Q j (S.n j) / S.unit j) atTop (𝓝 1) := by
      refine Tendsto.congr' (hunit.mono fun j hj => ?_) tendsto_const_nhds
      exact (div_self hj.ne').symm
    exact tendsto_nhds_unique h2 h3
  have hpos : ∀ l : ℝ, 0 < l → 0 < q l := by
    intro l hl
    rcases le_total l 1 with h | h
    · have hlim : Tendsto (fun j => ((⌊l * (S.n j : ℝ)⌋₊ : ℝ) / S.n j) ^ B) atTop (𝓝 (l ^ B)) :=
        (hdiv l hl).rpow_const (Or.inl hl.ne')
      refine lt_of_lt_of_le (Real.rpow_pos_of_pos hl B)
        (le_of_tendsto_of_tendsto hlim (hq l hl) ?_)
      filter_upwards [hbig l hl] with j hj
      have hle : ⌊l * (S.n j : ℝ)⌋₊ ≤ S.n j := by
        refine Nat.floor_le_of_le ?_
        calc l * (S.n j : ℝ) ≤ 1 * (S.n j : ℝ) :=
              mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
          _ = _ := one_mul _
      exact (hS.ratio j _ _ hj hle).1
    · have hlim : Tendsto (fun j => ((⌊l * (S.n j : ℝ)⌋₊ : ℝ) / S.n j) ^ b) atTop (𝓝 (l ^ b)) :=
        (hdiv l hl).rpow_const (Or.inl hl.ne')
      refine lt_of_lt_of_le (Real.rpow_pos_of_pos hl b)
        (le_of_tendsto_of_tendsto hlim (hq l hl) ?_)
      filter_upwards [hn1, hunit] with j hj hu
      have hle : S.n j ≤ ⌊l * (S.n j : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        calc (S.n j : ℝ) = 1 * (S.n j : ℝ) := (one_mul _).symm
          _ ≤ l * (S.n j : ℝ) := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
      have hm : 0 < S.Q j ⌊l * (S.n j : ℝ)⌋₊ := hS.pos j _ (le_trans hj hle)
      have hr := (hS.ratio j _ _ hj hle).2
      have hn0 : (0 : ℝ) < S.n j := by exact_mod_cast hj
      have hm0 : (0 : ℝ) < (⌊l * (S.n j : ℝ)⌋₊ : ℝ) := by exact_mod_cast le_trans hj hle
      have hx : (0 : ℝ) < (S.n j : ℝ) / (⌊l * (S.n j : ℝ)⌋₊ : ℝ) := div_pos hn0 hm0
      have hinv := inv_anti₀ (div_pos hu hm) hr
      rw [← Real.inv_rpow hx.le, inv_div, inv_div] at hinv
      exact hinv
  refine ⟨h1, fun r s hr hrs => ?_⟩
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  have hrs0 : r / s ≠ 0 := (div_pos hr hs).ne'
  have hkm : Tendsto (fun j => (⌊r * (S.n j : ℝ)⌋₊ : ℝ) / (⌊s * (S.n j : ℝ)⌋₊ : ℝ)) atTop
      (𝓝 (r / s)) := by
    refine Tendsto.congr' (hn1.mono fun j hj => ?_) ((hdiv r hr).div (hdiv s hs) hs.ne')
    have : (S.n j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact div_div_div_cancel_right₀ this _ _
  have hQ : Tendsto (fun j => S.Q j ⌊r * (S.n j : ℝ)⌋₊ / S.Q j ⌊s * (S.n j : ℝ)⌋₊) atTop
      (𝓝 (q r / q s)) := by
    refine Tendsto.congr' (hunit.mono fun j hj => ?_)
      ((hq r hr).div (hq s hs) (hpos s hs).ne')
    exact div_div_div_cancel_right₀ hj.ne' _ _
  have hev : ∀ᶠ j in atTop,
      ((⌊r * (S.n j : ℝ)⌋₊ : ℝ) / (⌊s * (S.n j : ℝ)⌋₊ : ℝ)) ^ B
          ≤ S.Q j ⌊r * (S.n j : ℝ)⌋₊ / S.Q j ⌊s * (S.n j : ℝ)⌋₊ ∧
        S.Q j ⌊r * (S.n j : ℝ)⌋₊ / S.Q j ⌊s * (S.n j : ℝ)⌋₊
          ≤ ((⌊r * (S.n j : ℝ)⌋₊ : ℝ) / (⌊s * (S.n j : ℝ)⌋₊ : ℝ)) ^ b := by
    filter_upwards [hbig r hr] with j hj
    refine hS.ratio j _ _ hj (Nat.floor_le_floor ?_)
    exact mul_le_mul_of_nonneg_right hrs (Nat.cast_nonneg _)
  refine ⟨hpos r hr, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto (hkm.rpow_const (Or.inl hrs0)) hQ (hev.mono fun j h => h.1)
  · exact le_of_tendsto_of_tendsto hQ (hkm.rpow_const (Or.inl hrs0)) (hev.mono fun j h => h.2)

end ArwHyper.Paths

#print axioms ArwHyper.Paths.QStmt_holds
