/-
Activated random walk in dimension one, section 8: a dyadic length of about half the index is
negligible against the units of every scale that is used.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Statements

open Filter MeasureTheory
open scoped Topology

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

/-- The arithmetic, with `r ^ 8 = 1 / 2`: the unit at a length is at least that length. -/
private lemma TinyPiece_main {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hr8 : r ^ 8 = 1 / 2)
    {C : ℝ} (hC : 0 < C) {L j : ℕ} (hL : 1 ≤ L) (hj : 16 * j ≤ L) {Q : ℝ}
    (hQ : (1 / 2 : ℝ) ^ j ≤ Q) (hsmall : (2 + C * (2 * L + 3)) * r ^ L ≤ 1) :
    (2 : ℝ) ^ (-(L : ℤ)) / (1 / 2) ^ ((L + 1) / 2)
        + C * Real.sqrt ((1 / 2) ^ ((L + 1) / 2)) *
          (L + Real.log (2 + 1 / (1 / 2 : ℝ) ^ ((L + 1) / 2))) ≤ Q ∧
      (2 : ℝ) ^ (-(L : ℤ)) ≤ (1 / 2) ^ j * Q := by
  set m := (L + 1) / 2 with hm
  have hm1 : L ≤ 2 * m := by omega
  have hm2 : 2 * m ≤ L + 1 := by omega
  have hrpow : ∀ a b : ℕ, a ≤ b → r ^ b ≤ r ^ a := fun a b h =>
    pow_le_pow_of_le_one hr0.le hr1.le h
  have hhalf : ∀ n : ℕ, (1 / 2 : ℝ) ^ n = r ^ (8 * n) := fun n => by rw [pow_mul, hr8]
  have h2L : (2 : ℝ) ^ (-(L : ℤ)) = (1 / 2) ^ L := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hQ1 : r ^ L ≤ Q := by
    refine le_trans ?_ hQ
    rw [hhalf]
    exact hrpow _ _ (by omega)
  refine ⟨?_, ?_⟩
  · have hA : (2 : ℝ) ^ (-(L : ℤ)) / (1 / 2) ^ m ≤ 2 * r ^ (2 * L) := by
      rw [h2L, div_le_iff₀ (by positivity)]
      have h1 : (1 / 2 : ℝ) ^ L ≤ 2 * (1 / 2) ^ m * (1 / 2) ^ m := by
        have : (1 / 2 : ℝ) ^ (2 * m) ≥ (1 / 2) ^ (L + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm2
        rw [pow_succ, two_mul, pow_add] at this
        nlinarith
      refine h1.trans ?_
      have h2 : (1 / 2 : ℝ) ^ m ≤ r ^ (2 * L) := by
        rw [hhalf]
        exact hrpow _ _ (by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num))
        (by positivity)
    have hsq : Real.sqrt ((1 / 2) ^ m) ≤ r ^ (2 * L) := by
      have h1 : (1 / 2 : ℝ) ^ m = (r ^ (4 * m)) ^ 2 := by
        rw [hhalf, ← pow_mul]
        congr 1
        omega
      rw [h1, Real.sqrt_sq (by positivity)]
      exact hrpow _ _ (by omega)
    have hlog : Real.log (2 + 1 / (1 / 2 : ℝ) ^ m) ≤ m + 2 := by
      have h1 : 1 / (1 / 2 : ℝ) ^ m = 2 ^ m := by
        rw [div_pow, one_pow, one_div_one_div]
      have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      have h3 : (2 : ℝ) + 2 ^ m ≤ 2 ^ (m + 2) := by
        rw [pow_add]
        linarith
      rw [h1]
      refine (Real.log_le_log (by positivity) h3).trans ?_
      rw [Real.log_pow]
      have h4 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) by positivity)
      push_cast at h5 ⊢
      linarith
    have hm3 : (m : ℝ) ≤ L + 1 := by exact_mod_cast (show m ≤ L + 1 by omega)
    have hlog0 : 0 ≤ Real.log (2 + 1 / (1 / 2 : ℝ) ^ m) := by
      refine Real.log_nonneg ?_
      have : (0 : ℝ) ≤ 1 / (1 / 2 : ℝ) ^ m := by positivity
      linarith
    have hB : C * Real.sqrt ((1 / 2) ^ m) * (L + Real.log (2 + 1 / (1 / 2 : ℝ) ^ m))
        ≤ C * r ^ (2 * L) * (2 * L + 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq hC.le) (by linarith)
        (add_nonneg (Nat.cast_nonneg _) hlog0) (by positivity)
    have hfin : (2 + C * (2 * L + 3)) * r ^ (2 * L) ≤ r ^ L := by
      have := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hr0.le L)
      rwa [one_mul, mul_assoc, ← pow_add, ← two_mul] at this
    calc _ ≤ 2 * r ^ (2 * L) + C * r ^ (2 * L) * (2 * L + 3) := add_le_add hA hB
      _ = (2 + C * (2 * L + 3)) * r ^ (2 * L) := by ring
      _ ≤ r ^ L := hfin
      _ ≤ Q := hQ1
  · have h1 : r ^ L ≤ (1 / 2 : ℝ) ^ j := by
      rw [hhalf]
      exact hrpow _ _ (by omega)
    have h2 : (2 : ℝ) ^ (-(L : ℤ)) ≤ r ^ L * r ^ L := by
      rw [h2L, hhalf, ← pow_add]
      exact hrpow _ _ (by omega)
    exact h2.trans (mul_le_mul h1 hQ1 (by positivity) (by positivity))

/-- A length of index about `L / 2` is negligible against the units of the scales in use. -/
theorem TinyPiece_holds : TinyPiece := by
  intro Ω _ P _ F G q κ hU C hC
  set r : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 8) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hr8 : r ^ 8 = 1 / 2 := by
    rw [hr, one_div (8 : ℝ)]
    exact Real.rpow_inv_natCast_pow (n := 8) (by norm_num) (by norm_num)
  have hlim : Tendsto (fun L : ℕ => (2 + 3 * C) * r ^ L + 2 * C * ((L : ℝ) * r ^ L)) atTop
      (𝓝 ((2 + 3 * C) * 0 + 2 * C * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul _).add
      ((tendsto_self_mul_const_pow_of_lt_one hr0.le hr1).const_mul _)
  rw [mul_zero, mul_zero, add_zero] at hlim
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max L₀ 1, fun L hL j hj => ?_⟩
  have hjL : 16 * j ≤ L := by
    rw [scales, Finset.mem_Icc] at hj
    omega
  have hdy : ∀ n : ℕ, ((dyad n : ℚ) : ℝ) = (1 / 2) ^ n := fun n => by
    simp only [dyad, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have hs0 : (0 : ℝ) < (1 / 2) ^ j := by positivity
  have hs1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hQ : (1 / 2 : ℝ) ^ j ≤ q ((1 / 2) ^ j) := by
    have h := (hU.ratio _ 1 hs0 hs1).1
    rw [hU.one, div_one, div_one] at h
    exact (Real.self_le_rpow_of_le_one hs0.le hs1 (by norm_num)).trans h
  have hsmall : (2 + C * (2 * L + 3)) * r ^ L ≤ 1 := by
    have h := (hL₀ L (le_trans (le_max_left _ _) hL)).le
    have e : (2 + C * (2 * L + 3)) * r ^ L
        = (2 + 3 * C) * r ^ L + 2 * C * ((L : ℝ) * r ^ L) := by ring
    rw [e]
    exact h
  unfold Dq
  simp only [hdy]
  exact TinyPiece_main hr0 hr1 hr8 hC (le_trans (le_max_right _ _) hL) hjL hQ hsmall

end ArwHyper.RunningMaxima
