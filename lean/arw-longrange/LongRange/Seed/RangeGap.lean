/-
The number of jumps is large and the range is small only on three events of small probability
(line 159): a repeat outside the ancestor subtree, a difference between the lookbacks, and many
repeats inside the subtree.
-/
import LongRange.Seed.RepeatBound
import LongRange.Seed.RepeatDet
import LongRange.Model.MeasurablePiece
import LongRange.StepLaw
import LongRange.MarkLaws

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB
namespace Reps

open Coinc

variable {d : ℕ}

/-- **The tail of `J` without that of `R`, in the tree.** -/
lemma gap_le {lam α r : ℝ} (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hd : 1 ≤ d)
    (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hA : ActualPiece) (h L N K : ℕ) (hNL : N ≤ L) (e : ℝ)
    (he : 0 ≤ e) (hstep : ∀ y : Site d, 0 ≤ stepP α y ∧ stepP α y ≤ e)
    (hprob : IsProbabilityMeasure (stepLaw d α)) (η₁ η₂ : ℝ)
    (h1 : (markLaw d lam α r).real {ω | ¬ NoOutsideRepeat Set.univ h L (rootZero ω)} ≤ η₁)
    (h2 : (markLaw d lam α r).real
      {ω | after Set.univ h L (rootZero ω) ≠ after Set.univ L L (rootZero ω)} ≤ η₂) :
    (law d lam α r).real {ω | (N : ℕ∞) ≤ J ω ∧ ¬ (K : ℕ∞) ≤ R ω}
      ≤ η₁ + η₂ + (1 + 2 ^ (h + 1) * e) ^ (2 * N) / 2 ^ (N + 1 - K) := by
  have hs0 := Short.MarkLaws.sOf_nonneg hlam
  have hs1 := (Short.MarkLaws.sOf_lt_one hlam).le
  have hrc : IsProbabilityMeasure (coin r) := Short.MarkLaws.coin_prob hr.1 hr.2
  have hsc : IsProbabilityMeasure (coin (sOf lam)) := Short.MarkLaws.coin_prob hs0 hs1
  have hinstr : IsProbabilityMeasure (instrLawP d lam α) := by
    constructor
    simp only [instrLawP, uOf, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hs0 (by linarith)]
    norm_num
  have hlaw : IsProbabilityMeasure (law d lam α r) := by
    unfold law
    infer_instance
  set ν : Measure (Mark d) := (coin r).prod ((coin (sOf lam)).prod (stepLaw d α)) with hν
  have hM : markLaw d lam α r = Measure.infinitePi fun _ : List (Fin 2) => ν := rfl
  have hmp : IsProbabilityMeasure (markLaw d lam α r) := by
    rw [hM]
    infer_instance
  have hR : Measurable (R : Env d → ℕ∞) := (MeasurablePiece_holds.2.2 d).2
  have hJ : Measurable (J : Env d → ℕ∞) := (MeasurablePiece_holds.2.2 d).1
  have hsplit : (law d lam α r).real {ω | (N : ℕ∞) ≤ J ω ∧ ¬ (K : ℕ∞) ≤ R ω}
      = (law d lam α r).real {ω | (N : ℕ∞) ≤ J ω ∧ ((0 : ℕ) : ℕ∞) ≤ R ω}
        - (law d lam α r).real {ω | (N : ℕ∞) ≤ J ω ∧ (K : ℕ∞) ≤ R ω} := by
    rw [← measureReal_sdiff]
    · congr 1
      ext ω
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Nat.cast_zero, zero_le, and_true]
      tauto
    · exact fun ω hω => ⟨hω.1, by simp⟩
    · exact (hJ (MeasurableSet.of_discrete (s := Set.Ici (N : ℕ∞)))).inter
        (hR (MeasurableSet.of_discrete (s := Set.Ici (K : ℕ∞))))
  rw [hsplit, hA d hd lam hlam α hα r hr N 0, hA d hd lam hlam α hα r hr N K]
  refine (le_measureReal_sdiff).trans ?_
  set B := {ω : List (Fin 2) → Mark d | N + 1 - K ≤ score h (after Set.univ L N (rootZero ω))}
    with hB
  have h3 : (markLaw d lam α r).real B
      ≤ (1 + 2 ^ (h + 1) * e) ^ (2 * N) / 2 ^ (N + 1 - K) := by
    have hπ : ∀ z : Site d, ν {m | m.2.2 = z} = stepLaw d α {z} := by
      intro z
      have : {m : Mark d | m.2.2 = z} = Set.univ ×ˢ (Set.univ ×ˢ {z}) := by
        ext m
        simp
      rw [this, hν, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul,
        one_mul]
    have hp : ∀ F : Finset (Site d), F.card ≤ 2 ^ (h + 1) →
        stepLaw d α F ≤ ENNReal.ofReal (2 ^ (h + 1) * e) := by
      intro F hF
      rw [← sum_measure_singleton]
      refine (Finset.sum_le_card_nsmul F _ (ENNReal.ofReal e) fun y _ => ?_).trans ?_
      · rw [Short.StepLawFacts.single]
        exact ENNReal.ofReal_le_ofReal (hstep y).2
      · rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        gcongr
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
        exact_mod_cast hF
    have : IsProbabilityMeasure ν := by
      rw [hν]
      infer_instance
    have key := tail_le h L ν (stepLaw d α) hπ _ hp N (N + 1 - K)
    rw [← hM, ← hB] at key
    have h0 : (0 : ℝ) ≤ 2 ^ (h + 1) * e := by positivity
    have := ENNReal.toReal_mono
      (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)) key
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_add (by simp) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h0,
      ENNReal.toReal_one, ENNReal.toReal_ofNat] at this
    rw [le_div_iff₀ (by positivity)]
    exact this
  refine le_trans ?_ (add_le_add (add_le_add h1 h2) h3)
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))
  rintro ω ⟨⟨hsize, -⟩, hsites⟩
  by_cases hno : NoOutsideRepeat Set.univ h L (rootZero ω)
  · by_cases heq : after Set.univ h L (rootZero ω) = after Set.univ L L (rootZero ω)
    · exact Or.inr (many _ h L N K hNL hsize (fun c => hsites ⟨hsize, c⟩) hno heq)
    · exact Or.inl (Or.inr heq)
  · exact Or.inl (Or.inl hno)

end Reps
end StageB
end ArwLongrange
