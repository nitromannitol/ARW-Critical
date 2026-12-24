import PairedD1.Density.ArrowBits

/-
Line 325 of the text: the sum over the sites of the squared maximal direction errors is at most
`K R³`.  The sites are independent and each maximum has a Gaussian tail at the scale `R`.
-/

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

lemma maxErr_eq (ω : SStacks 1) (y : ℤ) (n : ℕ) : maxErr ω y n = walkMax y 0 n ω := by
  unfold maxErr walkMax siteMax
  simp only [dirErr_eq_sum, abit, zero_add]

theorem SquaresProb_holds : SquaresProb := by
  intro p A M hA hM
  obtain ⟨C, hC1, hmom⟩ := walk_sq_moment
  have hlC : 0 ≤ Real.log C := Real.log_nonneg hC1
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set K : ℝ := 2 * M * ((2 * A + 1) * Real.log C + 1) with hK
  refine ⟨K, by positivity, 1, one_pos, 1, fun R hR => ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set n : ℕ := M * R ^ 2 with hn
  have hn1 : 1 ≤ n := Nat.mul_pos hM (pow_pos hR 2)
  have hncast : (n : ℝ) = M * (R : ℝ) ^ 2 := by rw [hn]; push_cast; ring
  set T := Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R) with hT
  set F : ℤ → (ℕ → Fin 1 × Bool) → ℝ := fun _ v => siteMax 0 n v ^ 2 / (2 * n) with hF
  have h := sites_markov p T F
    (fun _ => ((measurable_siteMax 0 n).pow_const 2).div_const _) C (zero_le_one.trans hC1)
    (fun y _ => hmom p y 0 n hn1) (((2 * A + 1) * Real.log C + 1) * R)
  have hsub : {ω | ¬ SquaresOK K A M R ω}
      ⊆ {ω | ((2 * A + 1) * Real.log C + 1) * R ≤ ∑ y ∈ T, F y (ω.2 (pt y))} := by
    intro ω hω
    have h1 : K * (R : ℝ) ^ 3 < ∑ y ∈ T, maxErr ω y n ^ 2 := not_le.1 hω
    have e : ∑ y ∈ T, F y (ω.2 (pt y)) = (∑ y ∈ T, maxErr ω y n ^ 2) / (2 * n) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by rw [maxErr_eq]; rfl
    change ((2 * A + 1) * Real.log C + 1) * R ≤ ∑ y ∈ T, F y (ω.2 (pt y))
    rw [e, le_div_iff₀ (by rw [hncast]; positivity), hncast]
    refine le_of_eq_of_le ?_ h1.le
    rw [hK]
    ring
  refine (measure_mono hsub).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [one_mul, one_mul]
  exact pow_exp_le hC1 (card_sites A R hR) le_rfl

end ArwPaired

#print axioms ArwPaired.SquaresProb_holds
