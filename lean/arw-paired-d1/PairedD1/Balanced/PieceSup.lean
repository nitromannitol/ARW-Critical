/-
Lines 863-867: the largest residual on one of the `K` intervals over a box of
radius `C3 K^3 t D_m`. The box bound at the length of the interval is used at `t' = u + t / K^2` with
`H` a multiple of `K^7`, so `log (2 + H)` costs only a multiple of `log (2 + K)`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements
import PairedD1.Balanced.BoxShift

open MeasureTheory
open scoped ENNReal

namespace ArwHyper

theorem PieceSupStmt_holds (𝓜 : Set Model) : PieceSupStmt 𝓜 := by
  intro shift box lam b B h C3 hC3
  obtain ⟨C, hC, hbox⟩ := Lib_BoxShift_bound 𝓜 box shift h
  have hA : (0 : ℝ) ≤ Real.log (3 + 4 * C3) := Real.log_nonneg (by linarith)
  refine ⟨C * (8 + Real.log (3 + 4 * C3)), mul_pos hC (by linarith), fun K hK => ?_⟩
  have hKpos : 0 < K := lt_of_lt_of_le Nat.zero_lt_two hK
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = max 1 (4 * C3 * (K : ℝ) ^ 7) := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := by rw [hH]; exact le_max_left _ _
  have hH7 : 4 * C3 * (K : ℝ) ^ 7 ≤ H := by rw [hH]; exact le_max_right _ _
  obtain ⟨Q0, hQ0⟩ := hbox H hH1
  refine ⟨Q0, fun n Q m hS hQ hKm hmn θ t u ht hu i hi => ?_⟩
  obtain ⟨len, hlen⟩ : ∃ len : ℕ, len = (i + 1) * m / K - i * m / K := ⟨_, rfl⟩
  rw [← hlen]
  -- the length of the interval is between `m / (2K)` and `m`
  have hq : 2 ≤ m / K := (Nat.le_div_iff_mul_le hKpos).2 hKm
  have hfl : m / K ≤ len := by
    have h1 : i * m / K + m / K ≤ (i * m + m) / K := Nat.div_add_div_le_add_div
    have h2 : (i + 1) * m = i * m + m := by ring
    rw [hlen, h2]
    omega
  have hlem : len ≤ m := by
    have h1 : (i + 1) * m ≤ K * m := Nat.mul_le_mul_right _ hi
    have h2 : (i + 1) * m / K ≤ m :=
      (Nat.div_le_div_right h1).trans (Nat.mul_div_cancel_left _ hKpos).le
    rw [hlen]
    exact (Nat.sub_le _ _).trans h2
  have hlen1 : 1 ≤ len := by omega
  have hmlen : m ≤ 2 * K * len := by
    have h1 : m < K * (m / K + 1) := Nat.lt_mul_div_succ m hKpos
    have h2 : K * (m / K + 1) ≤ K * (2 * len) := Nat.mul_le_mul_left _ (by omega)
    have h3 : K * (2 * len) = 2 * K * len := by ring
    omega
  have hm1 : 1 ≤ m := hlen1.trans hlem
  have hQm : 0 < Q m := hS.pos m hm1 hmn
  have hQl : 0 < Q len := hS.pos len hlen1 (hlem.trans hmn)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlr : (0 : ℝ) < len := by exact_mod_cast hlen1
  have hlemr : (len : ℝ) ≤ m := by exact_mod_cast hlem
  have hmlenr : (m : ℝ) ≤ 2 * K * len := by exact_mod_cast hmlen
  have hQQ : Q m ≤ 2 * K * Q len := by
    have h1 := (hS.ratio len m hlen1 hlem hmn).1
    have hx : (len : ℝ) / m ≤ 1 := (div_le_one hmr).2 hlemr
    have h2 : (len : ℝ) / m ≤ ((len : ℝ) / m) ^ B := by
      have := Real.rpow_le_rpow_of_exponent_ge (div_pos hlr hmr) hx h.2.2.2.le
      rwa [Real.rpow_one] at this
    have h3 := h2.trans h1
    rw [div_le_div_iff₀ hmr hQm] at h3
    have h4 : (m : ℝ) * Q len ≤ 2 * K * len * Q len := mul_le_mul_of_nonneg_right hmlenr hQl.le
    refine le_of_mul_le_mul_left ?_ hlr
    linarith
  have hDD : bigD Q m ≤ 4 * (K : ℝ) ^ 2 * bigD Q len := by
    unfold bigD
    have h1 : (m : ℝ) + 1 ≤ 2 * K * ((len : ℝ) + 1) := by linarith
    calc ((m : ℝ) + 1) * Q m ≤ (2 * K * ((len : ℝ) + 1)) * (2 * K * Q len) :=
          mul_le_mul h1 hQQ hQm.le (by positivity)
      _ = 4 * (K : ℝ) ^ 2 * (((len : ℝ) + 1) * Q len) := by ring
  have hDl : 0 < bigD Q len := by unfold bigD; positivity
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  have htK : 0 ≤ t / (K : ℝ) ^ 2 := by positivity
  have hrad : C3 * (K : ℝ) ^ 3 * t * bigD Q m ≤ H * (u + t / K ^ 2) * bigD Q len := by
    have h1 : C3 * (K : ℝ) ^ 3 * t * bigD Q m
        ≤ C3 * (K : ℝ) ^ 3 * t * (4 * (K : ℝ) ^ 2 * bigD Q len) :=
      mul_le_mul_of_nonneg_left hDD (by positivity)
    have h2 : 4 * C3 * (K : ℝ) ^ 7 * (t / K ^ 2) ≤ H * (u + t / K ^ 2) :=
      mul_le_mul hH7 (by linarith) htK (le_trans zero_le_one hH1)
    have h3 : 4 * C3 * (K : ℝ) ^ 7 * (t / K ^ 2) = C3 * (K : ℝ) ^ 3 * t * (4 * (K : ℝ) ^ 2) := by
      have : (K : ℝ) ≠ 0 := by positivity
      field_simp
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_right h2 hDl.le
    linarith
  -- the threshold
  have hL1 : 1 ≤ Real.log (2 + K) := by
    have h1 : Real.exp 1 ≤ 2 + (K : ℝ) := by
      have := Real.exp_one_lt_d9
      have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    exact (Real.le_log_iff_exp_le (by positivity)).2 h1
  have hlog : Real.log (2 + H) ≤ Real.log (3 + 4 * C3) + 7 * Real.log (2 + K) := by
    have h1 : 2 + H ≤ (3 + 4 * C3) * (2 + (K : ℝ)) ^ 7 := by
      have h2 : (1 : ℝ) ≤ (2 + (K : ℝ)) ^ 7 := one_le_pow₀ (by linarith)
      have h3 : (K : ℝ) ^ 7 ≤ (2 + (K : ℝ)) ^ 7 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 7
      have h4 : H ≤ 1 + 4 * C3 * (K : ℝ) ^ 7 := by
        have : (0 : ℝ) ≤ 4 * C3 * (K : ℝ) ^ 7 := by positivity
        rw [hH]
        exact max_le (by linarith) (by linarith)
      have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 4 * C3 by linarith)
      linarith
    refine (Real.log_le_log (by linarith) h1).trans_eq ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hthr : C * (u + t / K ^ 2 + Real.log (2 + H))
      ≤ C * (8 + Real.log (3 + 4 * C3)) * (u + t / K ^ 2 + Real.log (2 + K)) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ u + t / (K : ℝ) ^ 2 by linarith) hA
    have h2 := mul_nonneg hA (le_trans zero_le_one hL1)
    nlinarith only [h1, h2, hlog, hL1, hu, htK]
  have ht' : 1 ≤ u + t / (K : ℝ) ^ 2 := by linarith
  have hR0 : 0 ≤ H * (u + t / K ^ 2) * bigD Q len :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one hH1) (le_trans zero_le_one ht')) hDl.le
  have key := hQ0 n Q hS hQ len hlen1 (hlem.trans hmn) θ (i * m / K : ℕ) (u + t / K ^ 2) 0 0 ht'
    (by rw [abs_zero]; exact hR0) (by rw [abs_zero]; exact hR0)
  refine le_trans (measure_mono fun ω hω => ?_) (le_trans key (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 (by linarith))))
  simp only [Set.mem_ofPred_eq, boxSup, sub_zero] at hω ⊢
  rcases Finset.lt_fold_max _ |>.1 hω with h0 | ⟨p, hp, hlt⟩
  · have : 0 ≤ C * (8 + Real.log (3 + 4 * C3)) * Q len
        * (u + t / K ^ 2 + Real.log (2 + K)) := by
      have : 0 ≤ u + t / (K : ℝ) ^ 2 + Real.log (2 + K) := by linarith
      have : 0 ≤ C * (8 + Real.log (3 + 4 * C3)) := mul_nonneg hC.le (by linarith)
      positivity
    linarith
  · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    have habs : ∀ z : ℤ, -⌊C3 * (K : ℝ) ^ 3 * t * bigD Q m⌋ ≤ z →
        z ≤ ⌊C3 * (K : ℝ) ^ 3 * t * bigD Q m⌋ → |(z : ℝ)| ≤ H * (u + t / K ^ 2) * bigD Q len := by
      intro z h1 h2
      have h3 : |z| ≤ ⌊C3 * (K : ℝ) ^ 3 * t * bigD Q m⌋ := abs_le.2 ⟨h1, h2⟩
      have h4 := Int.le_floor.1 h3
      rw [Int.cast_abs] at h4
      exact h4.trans hrad
    refine ⟨p.1, p.2, habs _ hp.1.1 hp.1.2, habs _ hp.2.1 hp.2.2, lt_of_le_of_lt ?_ hlt⟩
    have := mul_le_mul_of_nonneg_right hthr hQl.le
    linarith

end ArwHyper

#print axioms ArwHyper.PieceSupStmt_holds
