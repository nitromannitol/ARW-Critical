/-
The diagonal choice: if the events `B R` obey no exponential bound and each of countably many
tests fails with exponentially small probability, then there are realizations of `B (R j)`,
with `R j` tending to infinity, which eventually pass every test.
-/
import PairedD1.Density.LimitStatements

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

theorem Diagonal_holds : Diagonal := by
  intro P _ B ι _ G hB hG
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  choose c hc C hC using hG
  have key : ∀ n : ℕ, ∃ R : ℕ, ∃ ω, 1 ≤ R ∧ n ≤ R ∧ ω ∈ B R ∧ ∀ i, e i ≤ n → ω ∈ G i R := by
    intro n
    have hfin : {i | e i ≤ n}.Finite := (Set.finite_Iic n).preimage he.injOn
    set t := hfin.toFinset with ht
    -- a rate below the rates of the finitely many tests in use
    obtain ⟨c0, hc0, hle⟩ : ∃ c0 : ℝ, 0 < c0 ∧ ∀ i ∈ t, c0 ≤ c i := by
      have hne : (insert 1 (t.image c)).Nonempty := Finset.insert_nonempty _ _
      refine ⟨(insert 1 (t.image c)).min' hne, ?_, fun i hi => ?_⟩
      · rw [Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact one_pos
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
          exact hc i
      · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c hi))
    set K : ℝ := ∑ i ∈ t, |C i| with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => abs_nonneg _
    unfold ExpSmall at hB
    push Not at hB
    set N : ℕ := max n 1 with hN
    obtain ⟨R, hR1, hR⟩ := hB c0 hc0 (Real.exp (c0 * N) + K)
    have hNR : N ≤ R := by
      have h1 := ENNReal.ofReal_lt_one.1 (hR.trans_le prob_le_one)
      have h2 : Real.exp (c0 * N - c0 * R) < 1 := by
        refine lt_of_le_of_lt ?_ h1
        rw [sub_eq_add_neg, Real.exp_add]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK0) (Real.exp_pos _).le
      rw [Real.exp_lt_one_iff, sub_neg] at h2
      exact_mod_cast (lt_of_mul_lt_mul_left h2 hc0.le).le
    have hU : P (⋃ i ∈ t, (G i R)ᶜ) ≤ ENNReal.ofReal (K * Real.exp (-(c0 * R))) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      rw [hK, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
      refine Finset.sum_le_sum fun i hi => (hC i R hR1).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
      exact neg_le_neg (mul_le_mul_of_nonneg_right (hle i hi) (Nat.cast_nonneg _))
    have hne : ¬ B R ⊆ ⋃ i ∈ t, (G i R)ᶜ := by
      intro h
      refine not_lt.2 ((measure_mono h).trans hU) (lt_of_le_of_lt ?_ hR)
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    obtain ⟨ω, hω, hnot⟩ := Set.not_subset.1 hne
    refine ⟨R, ω, hR1, (le_max_left _ _).trans hNR, hω, fun i hi => ?_⟩
    by_contra h
    exact hnot (Set.mem_biUnion (hfin.mem_toFinset.2 hi) h)
  choose R ω h1 h2 h3 h4 using key
  exact ⟨R, ω, h1, tendsto_atTop_mono h2 tendsto_id, h3,
    fun i => (eventually_ge_atTop (e i)).mono fun j hj => h4 j i hj⟩

end ArwPaired
