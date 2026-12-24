/-
Survival at `r_h + δ` is at least `(1 - o(1)) δ / s`: a box is open with about this probability,
open boxes percolate with almost the same probability, and percolation of boxes is survival.

Text: line 175.
-/
import LongRange.StageBSeed
import LongRange.WalkMassPiece
import LongRange.Tree.CritPiece

open MeasureTheory

namespace ArwLongrange
namespace StageB

private lemma openProb_le_one (d k : ℕ) (lam α r c : ℝ) : openProb d k lam α r c ≤ 1 := by
  by_cases h : IsProbabilityMeasure ((coin r).prod ((coin (sOf lam)).prod
      (kindLaw d α (shortSteps d k α) (c * (boxSide d k α : ℝ) ^ (-α)))))
  · have : IsProbabilityMeasure
        (boxLaw d lam α r (shortSteps d k α) (c * (boxSide d k α : ℝ) ^ (-α))) := by
      unfold boxLaw
      infer_instance
    exact measureReal_le_one
  · have h0 : boxLaw d lam α r (shortSteps d k α) (c * (boxSide d k α : ℝ) ^ (-α)) = 0 := by
      unfold boxLaw Measure.infinitePi
      exact dite_eq_right fun h' => h (h' [])
    simp [openProb, h0]

theorem SurvivalLowerPiece_holds : SurvivalLowerPiece := by
  intro opn coarse perc d hd lam hlam k h hk hh η hη
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    exact (div_lt_one (by positivity)).2 (by linarith)
  set s := sOf lam with hsdef
  obtain ⟨c₀, hc₀, hopen⟩ := opn d hd
  obtain ⟨c₁, hc₁, hcoarse⟩ := coarse d hd
  set c := min c₀ c₁ with hc
  have hc0 : 0 < c := lt_min hc₀ hc₁
  set η₁ := min η 1 / 2 with hη₁
  have hη₁0 : 0 < η₁ := by
    have := lt_min hη one_pos
    positivity
  have hη₁h : η₁ ≤ 1 / 2 := by
    have := min_le_right η 1
    linarith
  obtain ⟨α₁, δ₁, hα₁, hδ₁, hop⟩ := hopen c ⟨hc0, min_le_left _ _⟩ lam hlam k h hk hh η₁ hη₁0
  obtain ⟨α₂, hα₂, hco⟩ := hcoarse c ⟨hc0, min_le_right _ _⟩ lam hlam k hk
  obtain ⟨α₃, hα₃, hpe⟩ := perc d hd k hk η₁ hη₁0
  obtain ⟨α₄, C, hα₄, hC, hcrit⟩ := CritPiece_holds d hd lam hlam h (by omega)
  obtain ⟨-, a₀, a₁, ha₀, ha, hmass⟩ := WalkMassPiece_holds d hd
  have ha₁ : 0 < a₁ := ha₀.trans_le ha
  -- the largest mass is small
  set t : ℝ := min (1 / 2) (min (s / C) ((1 - s) / 2 / C)) with ht
  have ht0 : 0 < t := by
    have h1 : 0 < 1 - s := by linarith
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  set α₀ := min (min (min α₁ α₂) (min α₃ α₄)) (min (1 / 4) (t / a₁)) with hα₀
  refine ⟨α₀, min δ₁ ((1 - s) / 2),
    lt_min (lt_min (lt_min hα₁ hα₂) (lt_min hα₃ hα₄)) (lt_min (by norm_num) (by positivity)),
    lt_min hδ₁ (by linarith), fun α hα δ hδ => ?_⟩
  have hαm := hα.2.trans (min_le_left _ _)
  have hα1 : α ∈ Set.Ioc (0 : ℝ) α₁ :=
    ⟨hα.1, hαm.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hα2 : α ∈ Set.Ioc (0 : ℝ) α₂ :=
    ⟨hα.1, hαm.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hα3 : α ∈ Set.Ioc (0 : ℝ) α₃ :=
    ⟨hα.1, hαm.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hα4 : α ∈ Set.Ioc (0 : ℝ) α₄ :=
    ⟨hα.1, hαm.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hαq : α ∈ Set.Ioc (0 : ℝ) (1 / 4) :=
    ⟨hα.1, hα.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨hlow, hupp, -⟩ := hmass α hαq
  have hε0 : 0 < eps d α := (mul_pos ha₀ hα.1).trans_le hlow
  have hεt : eps d α ≤ t := by
    have := hα.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ ha₁] at this
    linarith
  have hδ0 : 0 < δ := (pow_pos hε0 k).trans_le hδ.1
  have hδs : δ ≤ δ / s := (le_div_iff₀ hs0).2 (mul_le_of_le_one_right hδ0.le hs1.le)
  -- `r_h + δ` is a density
  have hr : rCrit d lam α h + δ ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 (hcrit α hα4).1
    have h2 : C * eps d α ≤ s := by
      have := hεt.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ hC] at this
      linarith
    have h3 : C * eps d α ≤ (1 - s) / 2 := by
      have := hεt.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ hC] at this
      linarith
    have h4 := hδ.2.trans (min_le_right _ _)
    rw [← hsdef] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  set a := openProb d k lam α (rCrit d lam α h + δ) c with hadef
  have hopn : (1 - η₁) * δ / s ≤ a :=
    hop α hα1 δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have ha_low : eps d α ^ (k + 1) ≤ a := by
    have h1 : eps d α ^ (k + 1) ≤ eps d α ^ k * (1 / 2) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (hεt.trans (min_le_left _ _)) (pow_nonneg hε0.le k)
    have h2 : (1 / 2) * (δ / s) ≤ (1 - η₁) * δ / s := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ0.le hs0.le)
    linarith [hδ.1]
  have hperc := hpe α hα3 a ⟨ha_low, openProb_le_one _ _ _ _ _ _⟩
  have hsurv := hperc.trans (hco α hα2 _ hr)
  have h1 : η₁ * eps d α ^ k ≤ η₁ * (δ / s) :=
    mul_le_mul_of_nonneg_left (hδ.1.trans hδs) hη₁0.le
  have h2 : (1 - η) * (δ / s) ≤ (1 - 2 * η₁) * (δ / s) :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_left η 1]) (div_nonneg hδ0.le hs0.le)
  rw [mul_div_assoc] at hopn ⊢
  linear_combination hopn + hsurv + h1 + h2

end StageB
end ArwLongrange
