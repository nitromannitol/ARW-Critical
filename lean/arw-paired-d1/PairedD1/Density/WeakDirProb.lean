import PairedD1.Density.ArrowBits
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-
Lines 331-334 of the text: the direction errors at the step levels, tested against the discrete
derivative of a test function, are at most `ε R`.  The sum is a combination of independent fair
steps with a variance of order `R`.
-/

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

theorem WeakDirProb_holds : WeakDirProb := by
  intro p A M hA hM f hf N c ε hN hε
  obtain ⟨L, hL⟩ := hf.1.lipschitzWith_of_hasCompactSupport hf.2.1 two_ne_zero
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set V0 : ℝ := (2 * A + 1) * M * ((L : ℝ) + 1) ^ 2 with hV0
  have hV00 : 0 < V0 := by positivity
  refine ⟨ε ^ 2 / (2 * V0), by positivity, 2, fun R hR => ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set n : ℕ := M * R ^ 2 with hn
  set T := Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R) with hT
  set l : ℤ → ℕ := fun y => stepLevel A M N c R y with hl
  have hln : ∀ y, l y ≤ n := fun y => min_le_left _ _
  set g : ℤ → ℝ := fun y => f (((y : ℝ) + 1) / R) - f (((y : ℝ) - 1) / R) with hg
  have hgle : ∀ y, |g y| ≤ 2 * ((L : ℝ) + 1) / R := by
    intro y
    have h := hL.dist_le_mul (((y : ℝ) + 1) / R) (((y : ℝ) - 1) / R)
    rw [Real.dist_eq, Real.dist_eq] at h
    have e : ((y : ℝ) + 1) / R - ((y : ℝ) - 1) / R = 2 / R := by ring
    rw [e, abs_of_pos (div_pos two_pos hR0)] at h
    refine h.trans ?_
    rw [mul_div_assoc', mul_comm (2 : ℝ)]
    gcongr
    linarith
  set s : Finset (ℤ × ℕ) := (T ×ˢ Finset.range n).filter fun q => q.2 < l q.1 with hs
  have hsum : ∀ F : ℤ → ℕ → ℝ, ∑ q ∈ s, F q.1 q.2 = ∑ y ∈ T, ∑ j ∈ Finset.range (l y), F y j := by
    intro F
    rw [hs, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have := hln y
    omega
  have hX : ∀ ω : SStacks 1, ∑ y ∈ T, dirErr ω y (l y) * g y
      = ∑ q ∈ s, g q.1 * abit q.1 q.2 ω := by
    intro ω
    rw [hsum fun y j => g y * abit y j ω]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [dirErr_eq_sum, mul_comm, Finset.mul_sum]
  have hV : ∑ q ∈ s, g q.1 ^ 2 * (1 / 4) ≤ V0 * R := by
    rw [hsum fun y _ => g y ^ 2 * (1 / 4)]
    have h1 : ∀ y ∈ T, ∑ _j ∈ Finset.range (l y), g y ^ 2 * (1 / 4)
        ≤ M * ((L : ℝ) + 1) ^ 2 := by
      intro y _
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h2 : (l y : ℝ) ≤ M * (R : ℝ) ^ 2 := by
        have h := (Nat.cast_le (α := ℝ)).2 (hln y)
        rw [hn] at h
        exact_mod_cast h
      have h3 : g y ^ 2 ≤ (2 * ((L : ℝ) + 1) / R) ^ 2 :=
        sq_le_sq' (abs_le.1 (hgle y)).1 (abs_le.1 (hgle y)).2
      refine (mul_le_mul h2 (mul_le_mul_of_nonneg_right h3 (by norm_num : (0 : ℝ) ≤ 1 / 4))
        (by positivity) (by positivity)).trans_eq ?_
      field_simp
      ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (card_sites A R hR) (by positivity)).trans_eq ?_
    rw [hV0]
    ring
  have hsub : {ω | ¬ WeakDirOK f A M N c ε R ω}
      ⊆ {ω | ε * R ≤ |∑ q ∈ s, g q.1 * abit q.1 q.2 ω|} := by
    intro ω hω
    change ε * R ≤ |∑ q ∈ s, g q.1 * abit q.1 q.2 ω|
    rw [← hX]
    exact (not_le.1 hω).le
  refine (measure_mono hsub).trans ((tail_sum p s (fun q => g q.1) (V0 * R) (ε * R)
    (by positivity) hV (by positivity)).trans_eq ?_)
  congr 3
  field_simp

end ArwPaired

#print axioms ArwPaired.WeakDirProb_holds
