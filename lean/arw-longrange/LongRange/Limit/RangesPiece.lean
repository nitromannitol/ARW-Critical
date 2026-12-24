/-
`eq:sus` for `|r - s| ≤ 2 ε` (lines 305 and 311). Below `s - C₀ ε²` this is `SusFar`; from there up,
either `r ≥ r_h - C ε^q` and nothing is claimed, or `r < r_h ≤ s + K ε²`, and `SusNear` applies.
-/
import LongRange.StageBLimitPieces

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-- `P^{*2}(0)` as the second convolution power. -/
private lemma convPow_two_origin {d : ℕ} (α : ℝ) :
    convPow (fun x : Site d => stepP α x) 2 0 = returnTwo d α := by
  have h1 : ∀ z : Site d, convPow (fun x : Site d => stepP α x) 1 z = stepP α z := by
    intro z
    show ∑' y : Site d, stepP α y * (if z - y = 0 then 1 else 0) = stepP α z
    rw [tsum_eq_single z]
    · rw [ite_eq_left (sub_self z), mul_one]
    · intro y hy
      rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm hy)), mul_zero]
  show ∑' y : Site d, stepP α y * convPow (fun x : Site d => stepP α x) 1 (0 - y) = _
  simp only [h1, zero_sub]
  rfl

/-- Lowering the constant in the statement of `eq:sus` makes it stronger. -/
private lemma sus_mono {R r s e C C' b : ℝ} {q : ℕ} {E : ℝ≥0∞} (he : 0 ≤ e) (hC : C' ≤ C)
    (hb : 0 ≤ b) (h : r < R - C' * e ^ q →
      ENNReal.ofReal (R - C' * e ^ q - r) * E ≤ ENNReal.ofReal ((1 + C' * s) * b))
    (hs : 0 ≤ s) (hr : r < R - C * e ^ q) :
    ENNReal.ofReal (R - C * e ^ q - r) * E ≤ ENNReal.ofReal ((1 + C * s) * b) := by
  have h1 : C' * e ^ q ≤ C * e ^ q := mul_le_mul_of_nonneg_right hC (pow_nonneg he q)
  refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
    (le_trans (h (by linarith)) (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_mul_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_right hC hs]) hb

theorem RangesPiece_holds : RangesPiece := by
  intro mass walk second near far d hd lam hlam q h hq hqh
  obtain ⟨-, cm, Cm, hcm, hcC, hm⟩ := mass d hd
  obtain ⟨Cb, hCb, hB⟩ := walk mass d hd 2 (by norm_num)
  obtain ⟨C₂, α₂, hC₂, hα₂, hR⟩ := second d hd lam hlam h (le_trans hq hqh)
  obtain ⟨C₀f, Cf, αf, hC₀f, hCf, hαf, hF⟩ := far d hd lam hlam q h hq hqh
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  have hu0 : 0 < uOf lam := by unfold uOf; linarith
  set K : ℝ := sOf lam * uOf lam * Cb + C₂ with hKdef
  set C₀ : ℝ := max C₀f K with hC₀def
  have hC₀ : 0 < C₀ := lt_of_lt_of_le hC₀f (le_max_left _ _)
  obtain ⟨Cn, αn, hCn, hαn, hN⟩ := near d hd lam hlam q h hq hqh C₀ hC₀
  set η : ℝ := min (min (sOf lam / 2) (uOf lam / 2)) 1 with hηdef
  have hη : 0 < η := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hCm : 0 < Cm := lt_of_lt_of_le hcm hcC
  refine ⟨max Cn Cf, min (min (min αn αf) α₂) (min (1 / 4) (η / Cm)),
    lt_of_lt_of_le hCn (le_max_left _ _),
    lt_min (lt_min (lt_min hαn hαf) hα₂) (lt_min (by norm_num) (by positivity)), ?_⟩
  intro α hα β hβ r hr2 hlt
  have hα0 : 0 < α := hα.1
  have h3 : α ≤ min (min αn αf) α₂ := le_trans hα.2 (min_le_left _ _)
  have hαN : α ≤ αn := le_trans h3 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hαF : α ≤ αf := le_trans h3 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hαR : α ≤ α₂ := le_trans h3 (min_le_right _ _)
  have hα4 : α ≤ 1 / 4 := le_trans hα.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hαη : α ≤ η / Cm := le_trans hα.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨hlow, hup, -, -⟩ := hm α ⟨hα0, hα4⟩
  have he0 : 0 < eps d α := lt_of_lt_of_le (mul_pos hcm hα0) hlow
  have heη : eps d α ≤ η := by
    refine le_trans hup ?_
    have := (le_div_iff₀ hCm).mp hαη
    linarith
  have hes : eps d α ≤ sOf lam / 2 := le_trans heη (le_trans (min_le_left _ _) (min_le_left _ _))
  have heu : eps d α ≤ uOf lam / 2 := le_trans heη (le_trans (min_le_left _ _) (min_le_right _ _))
  have he1 : eps d α ≤ 1 := le_trans heη (min_le_right _ _)
  have h2 := abs_le.mp hr2
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h4 : uOf lam = 1 - sOf lam := rfl
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hb : (0 : ℝ) ≤ ((β.sum fun _ n => n : ℕ) : ℝ) := Nat.cast_nonneg _
  by_cases hfar : r < sOf lam - C₀f * eps d α ^ 2
  · refine sus_mono he0.le (le_max_right Cn Cf) hb (fun _ => ?_) he0.le hlt
    exact hF α ⟨hα0, hαF⟩ β hβ r hr (by linarith [h2.1]) hfar
  · refine sus_mono he0.le (le_max_left Cn Cf) hb (fun hlt' => ?_) he0.le hlt
    refine hN α ⟨hα0, hαN⟩ β hβ r hr ?_ hlt'
    have he2 : 0 ≤ eps d α ^ 2 := sq_nonneg _
    have hR2 : rCrit d lam α h ≤ sOf lam + K * eps d α ^ 2 := by
      have h5 := (abs_le.mp (hR α ⟨hα0, hαR⟩)).2
      have h6 : returnTwo d α ≤ Cb * eps d α ^ 2 := by
        rw [← convPow_two_origin]
        exact ((hB α ⟨hα0, hα4⟩).2.2.1 0).2
      have h7 : eps d α ^ 3 ≤ eps d α ^ 2 := pow_le_pow_of_le_one he0.le he1 (by norm_num)
      have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hs0.le hu0.le)
      have h9 := mul_le_mul_of_nonneg_left h7 hC₂.le
      have h10 : K * eps d α ^ 2
          = sOf lam * uOf lam * (Cb * eps d α ^ 2) + C₂ * eps d α ^ 2 := by rw [hKdef]; ring
      linarith
    have hup2 : r ≤ sOf lam + C₀ * eps d α ^ 2 := by
      have h5 : 0 ≤ max Cn Cf * eps d α ^ q :=
        mul_nonneg (le_trans hCn.le (le_max_left _ _)) (pow_nonneg he0.le q)
      have h6 := mul_le_mul_of_nonneg_right (le_max_right C₀f K) he2
      rw [← hC₀def] at h6
      linarith
    have hlo2 : sOf lam - C₀ * eps d α ^ 2 ≤ r := by
      have h6 := mul_le_mul_of_nonneg_right (le_max_left C₀f K) he2
      rw [← hC₀def] at h6
      linarith [not_lt.mp hfar]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end StageB
end ArwLongrange
