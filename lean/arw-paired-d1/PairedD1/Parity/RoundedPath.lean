/-
`RoundedPath`: rounding a path to the prescribed parities. A rounded path has at most `2^(s-1)`
preimages, and Jensen's inequality, in the form of the tangent line of the exponential, bounds the
total weight of the rounded paths from below.
-/
import PairedD1.Parity.LogCostCut

open scoped ENNReal NNReal

namespace ArwPaired

open Parity

private lemma zmod_two_add_one : ∀ a b : ZMod 2, a ≠ b → a + 1 = b := by decide

private lemma parities_round {s : ℕ} (f : ℕ → ZMod 2) (X : Fin (s + 1) → ℕ) :
    HasParities s f (roundUp s f X) := by
  intro j h0 h1
  unfold roundUp
  split_ifs with h
  · push_cast
    exact zmod_two_add_one _ _ h.2.2
  · by_contra hc
    exact h ⟨h0, h1, hc⟩

private lemma weight_pos {k s : ℕ} {X : Fin (s + 1) → ℕ} (h : ExtinctAt k s X) :
    0 < pathWeight s X := by
  refine Finset.prod_pos fun j _ => ?_
  have hx : X j.castSucc ≠ 0 := fun h0 => (Fin.castSucc_lt_last j).ne ((h.2 _).1 h0)
  unfold offspring
  simp only [hx, ite_false]
  exact div_pos (Nat.cast_pos.2 (Nat.choose_pos (by omega))) (by positivity)

private lemma rounded_le (k s : ℕ) (hs : 1 ≤ s) (f : ℕ → ZMod 2)
    [DecidablePred fun X : Fin (s + 1) → ℕ => ExtinctAt k s X] :
    ∑' X : Fin (s + 1) → ℕ,
      (if ExtinctAt k s X then (pathWeight s (roundUp s f X) : ℝ≥0∞) else 0) ≤
      2 ^ (s - 1) * prescribedMass k s f := by
  classical
  let j : Fin (s - 1) → Fin (s + 1) := fun i => ⟨i + 1, by omega⟩
  let Φ : (Fin (s + 1) → ℕ) → (Fin (s + 1) → ℕ) × (Fin (s - 1) → Bool) :=
    fun X => (roundUp s f X, fun i => decide (roundUp s f X (j i) ≠ X (j i)))
  have hfix : ∀ (X : Fin (s + 1) → ℕ) (t : Fin (s + 1)), ¬(0 < (t : ℕ) ∧ (t : ℕ) < s) →
      roundUp s f X t = X t := by
    intro X t ht
    have hc : ¬(0 < (t : ℕ) ∧ (t : ℕ) < s ∧ (X t : ZMod 2) ≠ f t) :=
      fun h => ht ⟨h.1, h.2.1⟩
    unfold roundUp
    simp only [hc, ite_false]
  have hstep : ∀ (X : Fin (s + 1) → ℕ) (t : Fin (s + 1)),
      roundUp s f X t = X t ∨ roundUp s f X t = X t + 1 := by
    intro X t
    unfold roundUp
    split_ifs <;> simp
  have hΦ : Function.Injective Φ := by
    intro X Y h
    funext t
    have h1 : roundUp s f X t = roundUp s f Y t := congrFun (congrArg Prod.fst h) t
    by_cases ht : 0 < (t : ℕ) ∧ (t : ℕ) < s
    · have hi : (t : ℕ) - 1 < s - 1 := by omega
      have ht' : j ⟨(t : ℕ) - 1, hi⟩ = t := by
        apply Fin.ext
        simp only [j]
        omega
      have h2 := congrFun (congrArg Prod.snd h) ⟨(t : ℕ) - 1, hi⟩
      simp only [Φ, ht', decide_eq_decide] at h2
      have hX := hstep X t
      have hY := hstep Y t
      omega
    · rwa [hfix X t ht, hfix Y t ht] at h1
  let G : (Fin (s + 1) → ℕ) × (Fin (s - 1) → Bool) → ℝ≥0∞ :=
    fun p => if ExtinctAt k s p.1 ∧ HasParities s f p.1 then (pathWeight s p.1 : ℝ≥0∞) else 0
  have h1 : ∑' X : Fin (s + 1) → ℕ,
      (if ExtinctAt k s X then (pathWeight s (roundUp s f X) : ℝ≥0∞) else 0) ≤
      ∑' X, G (Φ X) := by
    refine ENNReal.tsum_le_tsum fun X => ?_
    split_ifs with h
    · have := LogCostCut.extinct_round (f := f) h
      simp only [G, Φ, this, parities_round, and_self, ite_true, le_refl]
    · exact zero_le
  refine h1.trans ((ENNReal.tsum_comp_le_tsum_of_injective hΦ G).trans_eq ?_)
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  have : ∀ b : Fin (s - 1) → Bool, ∑' a, G (a, b) = prescribedMass k s f := fun _ => by
    unfold prescribedMass
    refine tsum_congr fun a => ?_
    simp only [G]
    split_ifs <;> rfl
  rw [tsum_congr this, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp

theorem RoundedPath_holds : RoundedPath := by
  intro k _ s hs f hsum
  classical
  set P := (extinctionProb k s).toReal with hP
  set L := ∑' X, logTerm k s f X with hL
  set m := L / P with hm
  rcases eq_or_lt_of_le (show 0 ≤ P from ENNReal.toReal_nonneg) with h0 | hPpos
  · rw [← h0]
    simp
  let W : (Fin (s + 1) → ℕ) → ℝ≥0∞ :=
    fun X => if ExtinctAt k s X then (pathWeight s X : ℝ≥0∞) else 0
  let V : (Fin (s + 1) → ℕ) → ℝ≥0∞ :=
    fun X => if ExtinctAt k s X then (pathWeight s (roundUp s f X) : ℝ≥0∞) else 0
  have hE : extinctionProb k s = ∑' X, W X := by
    unfold extinctionProb
    refine tsum_congr fun X => ?_
    simp only [W]
  have hWfin : ∑' X, W X ≠ ⊤ :=
    hE ▸ ne_top_of_le_ne_top ENNReal.one_ne_top (LogCostCut.extinct_le k s)
  have hVfin : ∑' X, V X ≠ ⊤ := LogCostCut.rounded_total k s f
  have hWne : ∀ X, W X ≠ ⊤ := fun X => ne_top_of_le_ne_top hWfin (ENNReal.le_tsum X)
  have hVne : ∀ X, V X ≠ ⊤ := fun X => ne_top_of_le_ne_top hVfin (ENNReal.le_tsum X)
  have hw : ∑' X, (W X).toReal = P := by rw [← ENNReal.tsum_toReal_eq hWne, ← hE]
  have hpt : ∀ X, (W X).toReal * (Real.exp m * (1 - m)) + logTerm k s f X * Real.exp m ≤
      (V X).toReal := by
    intro X
    by_cases h : ExtinctAt k s X
    · have ha : (0 : ℝ) < pathWeight s X := NNReal.coe_pos.2 (weight_pos h)
      have hb : (0 : ℝ) < pathWeight s (roundUp s f X) :=
        NNReal.coe_pos.2 (weight_pos (LogCostCut.extinct_round h))
      simp only [W, V, logTerm, h, ite_true, ENNReal.coe_toReal]
      set a : ℝ := (pathWeight s X : ℝ)
      set b : ℝ := (pathWeight s (roundUp s f X) : ℝ)
      have hexp : a * Real.exp m * Real.exp (Real.log (b / a) - m) = b := by
        rw [mul_assoc, ← Real.exp_add, add_sub_cancel, Real.exp_log (div_pos hb ha),
          mul_div_cancel₀ b ha.ne']
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log (b / a) - m))
        (mul_nonneg ha.le (Real.exp_pos m).le)
      rw [hexp] at this
      linarith
    · simp [W, V, logTerm, h]
  have hsW : Summable (fun X => (W X).toReal) := ENNReal.summable_toReal hWfin
  have hsV : Summable (fun X => (V X).toReal) := ENNReal.summable_toReal hVfin
  have hs1 := hsW.mul_right (Real.exp m * (1 - m))
  have hs2 := hsum.mul_right (Real.exp m)
  have hle := Summable.tsum_le_tsum hpt (hs1.add hs2) hsV
  rw [hs1.tsum_add hs2, tsum_mul_right, tsum_mul_right, hw, ← hL] at hle
  have hLm : L = m * P := by rw [hm, div_mul_cancel₀ L hPpos.ne']
  have hmain : Real.exp m * P ≤ ∑' X, (V X).toReal :=
    calc Real.exp m * P = P * (Real.exp m * (1 - m)) + m * P * Real.exp m := by ring
      _ = P * (Real.exp m * (1 - m)) + L * Real.exp m := by rw [← hLm]
      _ ≤ _ := hle
  have hV : ENNReal.ofReal (Real.exp m * P) ≤ 2 ^ (s - 1) * prescribedMass k s f := by
    refine (ENNReal.ofReal_le_ofReal hmain).trans ?_
    rw [← ENNReal.tsum_toReal_eq hVne, ENNReal.ofReal_toReal hVfin]
    exact rounded_le k s (by omega) f
  have h2 : (2 : ℝ) ^ (1 - (s : ℤ)) = ((2 : ℝ) ^ (s - 1))⁻¹ := by
    rw [show 1 - (s : ℤ) = -((s - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  rw [h2, show ((2 : ℝ) ^ (s - 1))⁻¹ * P * Real.exp m =
      ((2 : ℝ) ^ (s - 1))⁻¹ * (Real.exp m * P) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  refine (mul_le_mul' le_rfl hV).trans_eq ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]

end ArwPaired
