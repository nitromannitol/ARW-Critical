import FinalRotors.S5
import AlignedRotor.Circularity

/-!
# A set inside the inner ball and away from the source is a comparison region
-/

namespace FinalRotors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

theorem zdNorm_mulI (x : Fin 2 → ℤ) : zdNorm (mulI x) = zdNorm x := by
  unfold zdNorm
  congr 1
  simp [Fin.sum_univ_two, mulI, add_comm]

theorem zdNorm_sub_e1 (x : Fin 2 → ℤ) : zdNorm (x - ![1, 0]) ≤ zdNorm x + 1 := by
  unfold zdNorm
  have h0 : (0 : ℝ) ≤ ∑ i, ((x i : ℤ) : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hs := Real.sq_sqrt h0
  have hn := Real.sqrt_nonneg (∑ i, ((x i : ℤ) : ℝ) ^ 2)
  rw [Real.sqrt_le_left (by linarith)]
  have hx0 : -(x 0 : ℝ) ≤ Real.sqrt (∑ i, ((x i : ℤ) : ℝ) ^ 2) := by
    refine le_trans (neg_le_abs _) (Real.abs_le_sqrt ?_)
    rw [Fin.sum_univ_two]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have e : ∑ i, (((x - ![1, 0] : Fin 2 → ℤ) i : ℤ) : ℝ) ^ 2
      = (∑ i, ((x i : ℤ) : ℝ) ^ 2) - 2 * (x 0 : ℝ) + 1 := by
    simp [Fin.sum_univ_two]
    ring
  rw [e]
  nlinarith

theorem region_of_large_holds : region_of_large := by
  obtain ⟨C, hC⟩ := alignedCircularity_holds
  refine ⟨max C 0 + 2, fun n A u hagg B hB h0 => ?_⟩
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hCC : C ≤ max C 0 := le_max_left _ _
  have hfired : ∀ x ∈ B, 1 ≤ n ∧ zdNorm x < Real.sqrt (n / Real.pi) - max C 0 - 2 := by
    intro x hx
    have h := hB hx
    change zdNorm x < Real.sqrt (n / Real.pi) - (max C 0 + 2) at h
    refine ⟨?_, by linarith⟩
    by_contra hn
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero, zero_div, Real.sqrt_zero] at h
    have : 0 ≤ zdNorm x := Real.sqrt_nonneg _
    linarith
  have hball : 1 ≤ n → ∀ y : Fin 2 → ℤ, zdNorm y < Real.sqrt (n / Real.pi) - C → 0 < u y := by
    intro hn y hy
    exact ((hC n hn _ rfl).2 A u hagg).1 hy
  have hB' : ∀ x ∈ B, x ≠ 0 ∧ 0 < u x ∧ 0 < u (mulI x) ∧ mulI (x - ![1, 0]) ∈ A := by
    intro x hx
    obtain ⟨hn, hxr⟩ := hfired x hx
    refine ⟨fun h => h0 (h ▸ hx), hball hn x (by linarith), hball hn _ ?_, ?_⟩
    · rw [zdNorm_mulI]
      linarith
    · refine used_mem hagg _ (hball hn _ ?_)
      rw [zdNorm_mulI]
      have := zdNorm_sub_e1 x
      linarith
  refine ⟨hB', ?_, ?_⟩
  · intro x hcyc
    refine AggregateAcyclic_holds n A u hagg x (Relation.TransGen.mono ?_ x x hcyc)
    rintro a b ⟨ha, hb, hab⟩
    exact ⟨(hB' a ha).2.1, (hB' b hb).2.1, hab⟩
  · intro x hcyc
    refine acyclicOn_rotCount_holds n A u hagg x (Relation.TransGen.mono ?_ x x hcyc)
    rintro a b ⟨ha, hb, hab⟩
    exact ⟨(hB' a ha).2.2.1, (hB' b hb).2.2.1, hab⟩

end FinalRotors

#print axioms FinalRotors.region_of_large_holds
