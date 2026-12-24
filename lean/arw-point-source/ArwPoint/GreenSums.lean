/-
Sums of the bound `2 n G (0, x) + R ^ 2` of the odometer over a centred box: the total sum, the
values away from the source, and the sum near the source.
-/
import ArwPoint.PiecesB
import ArwPoint.GreenBox

open Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology

namespace ArwPoint

variable {d : ℕ}

theorem GreenSums_holds : GreenSums := by
  intro hg hpt d _ hd K hK w
  obtain ⟨CB, hCB, hB⟩ := green_basic_box hg hd
  have hw : ∀ R n x, w R n x = 2 * (n : ℝ) * greenAt d (box d (K * R)) 0 x + (R : ℝ) ^ 2 :=
    fun R n x => by simp only [w, nbox_eq_box]
  have hn : ∀ R n : ℕ, 1 ≤ R → n < (R + 1) ^ d → (n : ℝ) ≤ 2 ^ d * (R : ℝ) ^ d := by
    intro R n hR h
    rw [← mul_pow]
    have h' : n ≤ (2 * R) ^ d := h.le.trans (Nat.pow_le_pow_left (by omega) d)
    exact_mod_cast h'
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨2 * 2 ^ d * (CB * (3 * K) ^ 2) + (3 * K) ^ d, fun R n hR h => ?_⟩
    rw [nbox_eq_box]
    simp only [hw]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_box, nsmul_eq_mul]
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hKR : (1 : ℝ) ≤ (K : ℝ) * R := one_le_mul_of_one_le_of_one_le hK1 hR1
    have hm : ((2 * (K * R) + 1 : ℕ) : ℝ) ≤ 3 * K * R := by
      push_cast
      linarith
    have h1 := (hB (K * R)).1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) hCB.le)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hn R n hR h) zero_le_two) h1
      (Finset.sum_nonneg fun x _ => greenAt_nonneg_box hg hd _ _ _) (by positivity)
    have h3 : (((2 * (K * R) + 1) ^ d : ℕ) : ℝ) * (R : ℝ) ^ 2 ≤ (3 * K * R) ^ d * (R : ℝ) ^ 2 := by
      rw [Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm d) (sq_nonneg _)
    refine (add_le_add h2 h3).trans (le_of_eq ?_)
    rw [mul_pow (3 * (K : ℝ)), pow_add]
    ring
  · intro b hb
    obtain ⟨_, C, _, hC, hP⟩ := hpt d hd
    set A : ℝ := if d = 2 then C * (1 + max (Real.log ((K : ℝ) / b)) 0)
      else C * b ^ ((2 : ℤ) - d) with hA
    have hA0 : 0 ≤ A := by
      simp only [hA]
      split_ifs
      · exact mul_nonneg hC.le (add_nonneg zero_le_one (le_max_right _ _))
      · exact mul_nonneg hC.le (zpow_nonneg hb.le _)
    set A1 : ℝ := CB * Real.log (2 * ((3 : ℕ) : ℝ)) with hA1
    have hA10 : 0 ≤ A1 := mul_nonneg hCB.le (Real.log_nonneg (by norm_num))
    refine ⟨2 * 2 ^ d * (A + A1) + 1, fun R n hR h x hx hbx => ?_⟩
    rw [hw]
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hR0 : (0 : ℝ) < R := by linarith
    have hn' := hn R n hR h
    have hG0 := greenAt_nonneg_box hg hd (K * R) 0 x
    have key : (R : ℝ) ^ d * greenAt d (box d (K * R)) 0 x ≤ (A + A1) * (R : ℝ) ^ 2 := by
      rcases Nat.lt_or_ge (K * R) 2 with hL | hL
      · have hR2 : R = 1 := by
          have : R ≤ K * R := Nat.le_mul_of_pos_left R hK
          omega
        have hL1 : K * R = 1 := by
          have : 0 < K * R := Nat.mul_pos hK hR
          omega
        have h1 : greenAt d (box d (K * R)) 0 x ≤ A1 := by
          rw [hA1, hL1]
          exact (hB 1).2 x
        rw [show (R : ℝ) = 1 by exact_mod_cast hR2, one_pow, one_pow, one_mul, mul_one]
        linarith
      have hxb : x ∈ box d (K * R) := by
        rwa [← nbox_eq_box]
      have hp := (hP (K * R) hL).1 x hxb
      have hbR : (0 : ℝ) < b * R := mul_pos hb hR0
      have h1 : (R : ℝ) ^ d * greenAt d (box d (K * R)) 0 x ≤ A * (R : ℝ) ^ 2 := by
        by_cases h2 : d = 2
        · have h3 : ((K * R : ℕ) : ℝ) / (1 + (supNorm x : ℝ)) ≤ (K : ℝ) / b := by
            rw [div_le_div_iff₀ (by positivity) hb, Nat.cast_mul]
            have h4 := mul_le_mul_of_nonneg_left (hbx.trans (le_add_of_nonneg_left zero_le_one))
              (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
            linarith
          have h4 : (0 : ℝ) < ((K * R : ℕ) : ℝ) / (1 + (supNorm x : ℝ)) := by
            have : (0 : ℝ) < ((K * R : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K * R)
            positivity
          have h5 : greenAt d (box d (K * R)) 0 x ≤ A := by
            refine (hp.1 h2).trans ?_
            simp only [hA, ite_eq_left h2]
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (max_le_max (Real.log_le_log h4 h3) le_rfl)) hC.le
          have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (R : ℝ))
          rw [show (R : ℝ) ^ d = (R : ℝ) ^ 2 by rw [h2]]
          linarith
        · have h3 : (1 + (supNorm x : ℝ)) ^ ((2 : ℤ) - d) ≤ (b * R) ^ ((2 : ℤ) - d) := by
            obtain ⟨m, hm⟩ : ∃ m : ℕ, (2 : ℤ) - d = -(m : ℤ) := ⟨d - 2, by omega⟩
            rw [hm, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (pow_pos hbR _)
              (pow_le_pow_left₀ hbR.le (hbx.trans (le_add_of_nonneg_left zero_le_one)) _)
          have h5 : greenAt d (box d (K * R)) 0 x ≤ A * (R : ℝ) ^ ((2 : ℤ) - d) := by
            refine (hp.2 (by omega)).trans ?_
            simp only [hA, ite_eq_right h2]
            rw [mul_assoc, ← mul_zpow]
            exact mul_le_mul_of_nonneg_left h3 hC.le
          have h6 := mul_le_mul_of_nonneg_left h5 (pow_nonneg hR0.le d)
          refine h6.trans (le_of_eq ?_)
          rw [mul_left_comm, ← zpow_natCast (R : ℝ) d, ← zpow_add₀ hR0.ne',
            show (d : ℤ) + (2 - d) = 2 by ring]
          norm_cast
      exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA10) (sq_nonneg _))
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn' zero_le_two) hG0
    have h2 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 * 2 ^ d)
    linarith
  · intro ε hε
    obtain ⟨CN, hCN, hN⟩ := near_sum hpt hd
    set φ : ℝ → ℝ := fun b => 2 * 2 ^ d * CN * (4 * b ^ 2 + 2 * b * Real.sqrt (K * (2 * b)))
      + (3 * b) ^ d with hφ
    have hφc : Continuous φ := by
      rw [hφ]
      fun_prop
    have hφ0 : φ 0 = 0 := by
      simp [hφ, zero_pow (by omega : d ≠ 0)]
    obtain ⟨b, hbε, hb⟩ : ∃ b, φ b < ε ∧ 0 < b := by
      have h : ∀ᶠ b in 𝓝 (0 : ℝ), φ b < ε :=
        hφc.continuousAt.eventually_lt_const (by rw [hφ0]; exact hε)
      exact ((h.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    refine ⟨b, hb, ?_⟩
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / b),
      eventually_ge_atTop 2] with R hRb hR n h
    rw [div_le_iff₀ hb] at hRb
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
    have hR0 : (0 : ℝ) < R := by linarith
    have hbR : 0 ≤ b * R := (mul_pos hb hR0).le
    set M := ⌊b * R⌋₊ with hM
    have hMle : (M : ℝ) ≤ b * R := Nat.floor_le hbR
    have hM1 : (M : ℝ) + 1 ≤ 2 * (b * R) := by linarith
    have hsub : (nbox (0 : Site d) (K * R)).filter (fun x => (supNorm x : ℝ) ≤ b * R)
        ⊆ box d M := fun x hx =>
      (mem_box_iff_supNorm _ _).2 (Nat.le_floor (Finset.mem_filter.1 hx).2)
    have hw0 : ∀ x, 0 ≤ w R n x := fun x => by
      rw [hw]
      exact add_nonneg (mul_nonneg (by positivity) (greenAt_nonneg_box hg hd _ _ _)) (sq_nonneg _)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hw0 x).trans ?_
    simp only [hw]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_box, nsmul_eq_mul]
    have hL : 2 ≤ K * R := hR.trans (Nat.le_mul_of_pos_left R hK)
    have hS : ∑ x ∈ box d M, greenAt d (box d (K * R)) 0 x
        ≤ CN * ((4 * b ^ 2 + 2 * b * Real.sqrt (K * (2 * b))) * (R : ℝ) ^ 2) := by
      refine (hN (K * R) M hL).trans (mul_le_mul_of_nonneg_left ?_ hCN.le)
      have h1 : ((M : ℝ) + 1) ^ 2 ≤ 4 * b ^ 2 * (R : ℝ) ^ 2 := by
        refine (pow_le_pow_left₀ (by positivity) hM1 2).trans (le_of_eq ?_)
        ring
      have h2 : ((M : ℝ) + 1) * Real.sqrt (((K * R : ℕ) : ℝ) * ((M : ℝ) + 1))
          ≤ 2 * b * Real.sqrt (K * (2 * b)) * (R : ℝ) ^ 2 := by
        have h3 : ((K * R : ℕ) : ℝ) * ((M : ℝ) + 1) ≤ (K : ℝ) * (2 * b) * (R : ℝ) ^ 2 := by
          rw [Nat.cast_mul]
          refine (mul_le_mul_of_nonneg_left hM1 (by positivity)).trans (le_of_eq ?_)
          ring
        have h4 := Real.sqrt_le_sqrt h3
        rw [Real.sqrt_mul (by positivity) ((R : ℝ) ^ 2), Real.sqrt_sq hR0.le] at h4
        refine (mul_le_mul hM1 h4 (Real.sqrt_nonneg _) (by linarith)).trans (le_of_eq ?_)
        ring
      have h5 : 0 ≤ 2 * b * Real.sqrt (K * (2 * b)) * (R : ℝ) ^ 2 := by positivity
      split_ifs <;> linarith
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hn R n (by omega) h) zero_le_two) hS
      (Finset.sum_nonneg fun x _ => greenAt_nonneg_box hg hd _ _ _) (by positivity)
    have h2 : (((2 * M + 1) ^ d : ℕ) : ℝ) * (R : ℝ) ^ 2 ≤ (3 * b * R) ^ d * (R : ℝ) ^ 2 := by
      rw [Nat.cast_pow]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d) (sq_nonneg _)
      push_cast
      linarith
    refine (add_le_add h1 h2).trans ?_
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right hbε.le (pow_nonneg hR0.le (d + 2)))
    rw [hφ]
    simp only [mul_pow (3 * b), pow_add]
    ring

end ArwPoint
