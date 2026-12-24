import LongRange.StageBReleaseBasic

/-!
# The coefficients of one monomial

A product of the flags of `F` and of the centred bits of `C`, with the centres of `F` zero, has one
coefficient only, that of `F ∪ C`.
-/

namespace ArwLongrange
namespace StageB
namespace Release

/-- The sum over one coordinate of a centred factor, or of one, against a weight of the
coefficient. -/
private lemma mono_coord (a b : Prop) [Decidable a] [Decidable b] (q : ℝ) :
    ∑ c : Bool, (if a then (if c then (1 : ℝ) else 0) - q else 1) *
        (if b then (if c then 1 else -1) else (if c then q else 1 - q)) =
      if (a ↔ b) then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> (simp [ha, hb]; try ring)

theorem CubeMonoPiece_holds : CubeMonoPiece := by
  intro V _ _ ρ t F C hFC hF B
  have hform : ∀ x : V → Bool,
      (∏ i ∈ F, if x i then (1 : ℝ) else 0) * ∏ c ∈ C, ((if x c then (1 : ℝ) else 0) - ρ c) =
        ∏ i, if i ∈ F ∪ C then (if x i then (1 : ℝ) else 0) - ρ i else 1 := by
    intro x
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_union hFC]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hF i hi, sub_zero]
  have hsum : cf ρ (fun x => t * (∏ i ∈ F, if x i then (1 : ℝ) else 0) *
        ∏ c ∈ C, ((if x c then (1 : ℝ) else 0) - ρ c)) B =
      t * ∏ i, if (i ∈ F ∪ C ↔ i ∈ B) then (1 : ℝ) else 0 := by
    rw [Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) =>
      (mono_coord (i ∈ F ∪ C) (i ∈ B) (ρ i)).symm]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib, ← hform]
    ring
  rw [hsum]
  by_cases hB : B = F ∪ C
  · subst hB
    simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ F ∪ C ↔ i ∈ B) := by
      by_contra h
      push Not at h
      exact hB (Finset.ext fun i => (h i).symm)
    rw [ite_eq_right hB, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]

end Release
end StageB
end ArwLongrange
