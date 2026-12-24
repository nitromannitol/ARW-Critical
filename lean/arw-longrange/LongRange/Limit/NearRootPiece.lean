/-
`eq:A` at `p = 1` (lines 126 and 305): `A_h(r_h) = 0` and `∂_r A_h = -1 + O(ε)`, so
`A_h(r) ≥ (1 - C ε) (r_h - r)`, and the bound with `A_h(1)` becomes the bound with `r_h - r`.
-/
import LongRange.StageBLimitPieces

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-- The arithmetic of the bound with `r_h - r = t` in place of `A_h(1) = A`. -/
private lemma nearRoot_arith {t A e x C C₁ C₂ : ℝ} (he : 0 < e) (ht : 0 < t) (hx : 0 ≤ x)
    (hC : 0 < C) (hC₁ : 0 < C₁) (hC1 : 2 * C₁ ≤ C) (hC2 : 2 * C₂ ≤ C)
    (hCe : C * e ≤ 1) (hAt : (1 - C₂ * e) * t ≤ A) :
    t - C * x ≤ (1 + C * e) * (A - C₁ * x) := by
  have hC2e : C₂ * e ≤ 1 / 2 := by nlinarith
  have h2 : t ≤ (1 + C * e) * ((1 - C₂ * e) * t) := by
    have h3 : 1 ≤ (1 + C * e) * (1 - C₂ * e) := by
      have h4 : 0 ≤ e * (C - C₂ - C * (C₂ * e)) := by
        refine mul_nonneg he.le ?_
        nlinarith
      nlinarith
    nlinarith
  have h5 : (1 + C * e) * C₁ ≤ C := by nlinarith
  have h6 := mul_le_mul_of_nonneg_right h5 hx
  have h7 : 0 ≤ 1 + C * e := by positivity
  have h8 := mul_le_mul_of_nonneg_left hAt h7
  nlinarith

theorem NearRootPiece_holds : NearRootPiece := by
  intro mass deriv crit near d hd lam hlam q h hq hqh C₀ hC₀
  have h1 : 1 ≤ h := by omega
  obtain ⟨-, cm, Cm, hcm, hcC, hm⟩ := mass d hd
  obtain ⟨δ₀, ρ, C₂, hδ₀, hρ, hC₂, hD⟩ := deriv h h1 lam hlam
  obtain ⟨α₃, C₃, hα₃, hC₃, hR⟩ := crit d hd lam hlam h h1
  obtain ⟨C₁, α₁, hC₁, hα₁, hA⟩ := near d hd lam hlam q h hq hqh C₀ hC₀
  set C : ℝ := max (max (2 * C₁) (2 * C₂)) 1 with hCdef
  have hC1 : 2 * C₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : 2 * C₂ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  set η : ℝ := min (min (min δ₀ (1 / C)) (min (ρ / C₃) (ρ / C₀))) 1 with hηdef
  have hη : 0 < η :=
    lt_min (lt_min (lt_min hδ₀ (by positivity)) (lt_min (by positivity) (by positivity))) one_pos
  have hCm : 0 < Cm := lt_of_lt_of_le hcm hcC
  refine ⟨C, min (min α₁ α₃) (min (1 / 4) (η / Cm)), hC,
    lt_min (lt_min hα₁ hα₃) (lt_min (by norm_num) (by positivity)), ?_⟩
  intro α hα β hβ r hr hrs hlt
  have hα0 : 0 < α := hα.1
  have hαA : α ≤ α₁ := le_trans hα.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hαR : α ≤ α₃ := le_trans hα.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hα4 : α ≤ 1 / 4 := le_trans hα.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hαη : α ≤ η / Cm := le_trans hα.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨hlow, hup, hstep, hsum⟩ := hm α ⟨hα0, hα4⟩
  have he0 : 0 < eps d α := lt_of_lt_of_le (mul_pos hcm hα0) hlow
  have heη : eps d α ≤ η := by
    refine le_trans hup ?_
    have := (le_div_iff₀ hCm).mp hαη
    linarith
  have heδ : eps d α ≤ δ₀ := le_trans heη
    (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have heC : eps d α ≤ 1 / C := le_trans heη
    (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have he3 : eps d α ≤ ρ / C₃ := le_trans heη
    (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have he4 : eps d α ≤ ρ / C₀ := le_trans heη
    (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have he1 : eps d α ≤ 1 := le_trans heη (min_le_right _ _)
  have hlaw : IsStepLaw (fun x : Site d => stepP α x) (eps d α) :=
    ⟨fun x => (hstep x).1, hsum, fun x => (hstep x).2.1⟩
  obtain ⟨hroot, hzero⟩ := hR α ⟨hα0, hαR⟩
  -- both ends lie in the window of the derivative
  have hr_in : r ∈ Set.Icc (sOf lam - ρ) (sOf lam + ρ) := by
    have h2 : C₀ * eps d α ^ 2 ≤ ρ := by
      have h3 : eps d α ^ 2 ≤ eps d α := by nlinarith
      have h4 := (le_div_iff₀ hC₀).mp he4
      nlinarith
    have h5 := abs_le.mp (le_trans hrs h2)
    exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
  have hR_in : rCrit d lam α h ∈ Set.Icc (sOf lam - ρ) (sOf lam + ρ) := by
    have h2 : C₃ * eps d α ≤ ρ := by
      have h4 := (le_div_iff₀ hC₃).mp he3
      linarith
    have h5 := abs_le.mp (le_trans hroot h2)
    exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
  have heq : 0 ≤ eps d α ^ q := by positivity
  have hrR : r < rCrit d lam α h := by
    have : 0 ≤ C * eps d α ^ q := mul_nonneg hC.le heq
    linarith
  -- the mean value theorem
  have hder : ∀ x ∈ Set.Icc r (rCrit d lam α h), ∃ D : ℝ,
      HasDerivAt (fun y : ℝ => branchA (fun x : Site d => stepP α x) (sOf lam) y 1 h) D x ∧
        |D + 1| ≤ C₂ * eps d α := by
    intro x hx
    have hxρ : |x - sOf lam| ≤ ρ :=
      abs_le.mpr ⟨by linarith [hx.1, hr_in.1], by linarith [hx.2, hR_in.2]⟩
    exact (hD (Site d) _ _ hlaw heδ x 1 hxρ ⟨by norm_num, le_rfl⟩).2
  choose! D hDd hDb using hder
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun y : ℝ => branchA (fun x : Site d => stepP α x) (sOf lam) y 1 h) D hrR
    (fun x hx => (hDd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hDd x (Set.Ioo_subset_Icc_self hx))
  have hξb := abs_le.mp (hDb ξ (Set.Ioo_subset_Icc_self hξ))
  set t : ℝ := rCrit d lam α h - r with htdef
  have ht : 0 < t := by linarith
  set A : ℝ := branchA (fun x : Site d => stepP α x) (sOf lam) r 1 h with hAdef
  have hAt : (1 - C₂ * eps d α) * t ≤ A := by
    have h2 : D ξ * t = 0 - A := by
      rw [hslope, hzero, div_mul_cancel₀ _ ht.ne']
    nlinarith [hξb.2]
  -- the arithmetic
  have hCe : C * eps d α ≤ 1 := by
    have h4 := (le_div_iff₀ hC).mp heC
    linarith
  have hkey := nearRoot_arith he0 ht heq hC hC₁ hC1 hC2 hCe hAt
  have h1e : 0 ≤ 1 + C * eps d α := by positivity
  have hbound := hA α ⟨hα0, hαA⟩ β hβ r hr hrs
  have hlhs : rCrit d lam α h - C * eps d α ^ q - r = t - C * eps d α ^ q := by
    rw [htdef]; ring
  rw [hlhs, ENNReal.ofReal_mul h1e]
  refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hkey) _) ?_
  rw [ENNReal.ofReal_mul h1e, mul_assoc]
  exact mul_le_mul_right hbound _

end StageB
end ArwLongrange
