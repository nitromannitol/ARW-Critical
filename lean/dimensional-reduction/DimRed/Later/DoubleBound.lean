module

public import DimRed.Later.Pieces

@[expose] public section

/-! `A_{2s} ≤ C s²` while `12 s ≤ R`. -/

namespace DimRed.Later

open LatticeProb DimRed Finset

theorem doubleBound_holds : LogEstimate → SourceMonotone → RadFacts → MassBound → DoubleBound := by
  intro hLog hMono _ _
  obtain ⟨C, hC⟩ := hLog
  refine ⟨32 * (|C| + 2), fun n s hs h12 => ?_⟩
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set J := Icc (2 * s) (4 * s) with hJ
  set a := (pu n (2 * s) 0 : ℝ) with ha
  have hmono : ∀ j ∈ J, a ≤ (pu n j 0 : ℝ) := by
    intro j hj
    rw [hJ, mem_Icc] at hj
    have h : pu n (2 * s) 0 ≤ pu n j 0 := by
      unfold pu pv
      refine hMono n _ _ _ (Equiv.refl _) fun i => ?_
      fin_cases i
      · change |(rad 2 n : ℤ) - (j : ℤ)| ≤ |(rad 2 n : ℤ) - 2 * (s : ℤ)|
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
        omega
      · simp
    rw [ha]
    exact_mod_cast h
  have hbound : ∑ j ∈ J, (pu n j 0 : ℝ) / (j : ℝ) ^ 3 ≤ |C| + 3 / 2 := by
    have hsplit : ∀ j ∈ J, (pu n j 0 : ℝ) / (j : ℝ) ^ 3
        ≤ max ((pu n j 0 - tri j : ℤ) : ℝ) 0 / (j : ℝ) ^ 3 + 1 / (2 * (s : ℝ)) := by
      intro j hj
      rw [hJ, mem_Icc] at hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      have h2s : 2 * (s : ℝ) ≤ j := by exact_mod_cast hj.1
      have htri : 2 * (tri (j : ℤ) : ℝ) = (j : ℝ) * ((j : ℝ) + 1) := by
        have h : 2 * tri (j : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by
          unfold tri
          exact Int.mul_ediv_cancel' (Int.even_mul_succ_self _).two_dvd
        exact_mod_cast h
      have htri' : (tri (j : ℤ) : ℝ) / (j : ℝ) ^ 3 ≤ 1 / (2 * (s : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (tri (j : ℤ) : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
        have h3 := mul_le_mul h1 h2s (by positivity) (by positivity)
        nlinarith
      have hmax : (pu n j 0 : ℝ) ≤ max ((pu n j 0 - tri j : ℤ) : ℝ) 0 + (tri (j : ℤ) : ℝ) := by
        have := le_max_left ((pu n j 0 - tri j : ℤ) : ℝ) 0
        push_cast at this ⊢
        linarith
      have h := div_le_div_of_nonneg_right hmax (show (0 : ℝ) ≤ (j : ℝ) ^ 3 by positivity)
      rw [add_div] at h
      linarith
    refine (sum_le_sum hsplit).trans ?_
    rw [sum_add_distrib]
    refine add_le_add ?_ ?_
    · have hsub : J ⊆ Icc 1 (rad 2 n / 3) := by
        intro j hj
        rw [hJ, mem_Icc] at hj
        rw [mem_Icc]
        omega
      refine le_trans ?_ ((hC n).trans (le_abs_self C))
      exact sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
        div_nonneg (le_max_right _ _) (by positivity)
    · rw [sum_const, hJ, Nat.card_Icc, nsmul_eq_mul]
      have h : 4 * s + 1 - 2 * s = 2 * s + 1 := by omega
      rw [h]
      push_cast
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
  have ha0 : 0 ≤ a := by
    rw [ha]
    have h : 0 ≤ pu n (2 * s) 0 := by
      unfold pu pv
      generalize (Classical.epsilon _ : ℕ) = T
      induction T with
      | zero => simp [Sandpile.podo]
      | succ t ih =>
        rw [Sandpile.podo_succ]
        split_ifs <;> omega
    exact_mod_cast h
  have hlow : a / (32 * (s : ℝ) ^ 2) ≤ ∑ j ∈ J, (pu n j 0 : ℝ) / (j : ℝ) ^ 3 := by
    have hterm : ∀ j ∈ J, a / (4 * (s : ℝ)) ^ 3 ≤ (pu n j 0 : ℝ) / (j : ℝ) ^ 3 := by
      intro j hj
      have h1 := hmono j hj
      rw [hJ, mem_Icc] at hj
      have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have h4s : (j : ℝ) ≤ 4 * s := by exact_mod_cast hj.2
      exact div_le_div₀ (ha0.trans h1) h1 (by positivity) (pow_le_pow_left₀ hj0.le h4s 3)
    have h := card_nsmul_le_sum _ _ _ hterm
    refine le_trans ?_ h
    rw [hJ, Nat.card_Icc, nsmul_eq_mul]
    have h' : 4 * s + 1 - 2 * s = 2 * s + 1 := by omega
    rw [h']
    push_cast
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ a * (s : ℝ) ^ 2 := mul_nonneg ha0 (by positivity)
    nlinarith
  have h := hlow.trans hbound
  rw [div_le_iff₀ (by positivity)] at h
  have h2 : 0 ≤ (s : ℝ) ^ 2 := by positivity
  nlinarith

end DimRed.Later
