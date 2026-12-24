import HyperuniformD1.Wired.Statements
import HyperuniformD1.Balanced.CritTwo
import ArwMonotonicity.WiredLimit

/-!
Part 2 of the critical theorem on the interval itself, from the count at zero source and the return
comparison, before the passage to larger domains.
-/

open MeasureTheory ArwStacks ArwDensity ArwMonotonicity
open scoped ENNReal

namespace ArwHyper.Wired

private theorem CritTwoLineStmt_count (x : ℤ) (n : ℕ) (y : seg x n → Bool) :
    countIn (seg x n) (seg x n) y ≤ n := by
  refine le_trans (Finset.card_filter_le _ _) (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_coe]
  unfold seg
  rw [Finset.card_map, Int.card_Ico]
  omega

private theorem CritTwoLineStmt_le_one {lam : ℝ} (hlam : 0 < lam) (V I : Finset (Site 1))
    (m a : ℝ) : tailV lam V I m a ≤ 1 := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun y _ _ => wired_nonneg lawIsProbability le_rfl hlam _ y) ?_
  exact le_of_eq (sum_wired lawIsProbability le_rfl hlam _)

theorem CritTwoLineStmt_holds : CritTwoLineStmt := by
  intro hZero hRet lam β β' hlam hβ hHB hmax hβ'
  have hβ'0 : 0 < β' := lt_of_le_of_lt (le_max_right _ _) hmax
  have hββ' : β < β' := lt_of_le_of_lt (le_max_left _ _) hmax
  set β0 : ℝ := max β (β' / 2) with hβ0def
  have hβ00 : 0 < β0 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hβ0β' : β0 < β' := max_lt hββ' (by linarith)
  have hHB0 : HasBound lam β0 := CritTwoStmt_mono lam β β0 (le_max_left _ _) hHB
  set δ : ℝ := β' - β0 with hδdef
  have hδ : 0 < δ := by linarith
  have hδβ' : δ ≤ β' := by linarith
  obtain ⟨c1, C1z, hc1, hC1z, hzero⟩ := hZero lam β0 hlam hβ00 (by linarith) hHB0
  obtain ⟨c2, C2, hc2, hC2, hret⟩ := hRet lam hlam
  set C1 : ℝ := max 1 C1z with hC1def
  have hC11 : 1 ≤ C1 := le_max_left _ _
  have hC1z' : C1z ≤ C1 := le_max_right _ _
  have hC10 : 0 < C1 := by linarith
  set κ : ℝ := min (c1 / C1) c2 with hκdef
  have hκ : 0 < κ := lt_min (div_pos hc1 hC10) hc2
  set K : ℝ := 4 * C1 + C2 with hKdef
  have hK : 0 < K := by positivity
  set p : ℝ := 1 / δ with hpdef
  have hp : 0 < p := div_pos one_pos hδ
  set M : ℝ := Real.exp (p * Real.log (p / (κ / 2)) - p) with hMdef
  set C : ℝ := max (K * M) (Real.exp (κ / 2 * C1)) with hCdef
  have hC0 : 0 < C := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  refine ⟨κ / 2, C, by positivity, hC0, ?_⟩
  intro n hn t ht
  have ht0 : 0 < t := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set ρ : ℝ := (rhoC 1 lam : ℝ) with hρdef
  have hρ0 : 0 ≤ ρ := NNReal.coe_nonneg _
  have hρ1 : ρ ≤ 1 := by
    have := (density_conjecture_holds 1 lam le_rfl hlam).2.1
    exact_mod_cast this
  have hE : 0 < Real.exp (-(κ / 2 * t)) := Real.exp_pos _
  have hnβ' : 1 ≤ (n : ℝ) ^ β' := Real.one_le_rpow hn1 hβ'0.le
  have hnδ : 1 ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ.le
  have hδle : (n : ℝ) ^ δ ≤ (n : ℝ) ^ β' := Real.rpow_le_rpow_of_exponent_le hn1 hδβ'
  set a : ℝ := t * (n : ℝ) ^ β' with hadef
  by_cases han : (n : ℝ) ≤ a
  · have hempty : (Finset.univ.filter fun y : seg 1 n → Bool =>
        a < |(countIn (seg 1 n) (seg 1 n) y : ℝ) - ρ * n|) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun y _ hy => ?_
      have h1 : (countIn (seg 1 n) (seg 1 n) y : ℝ) ≤ n := by
        exact_mod_cast CritTwoLineStmt_count 1 n y
      have h2 : (0 : ℝ) ≤ countIn (seg 1 n) (seg 1 n) y := Nat.cast_nonneg _
      have h3 : ρ * n ≤ n := mul_le_of_le_one_left hn0.le hρ1
      have h4 : 0 ≤ ρ * n := mul_nonneg hρ0 hn0.le
      have h5 : |(countIn (seg 1 n) (seg 1 n) y : ℝ) - ρ * n| ≤ n := by
        rw [abs_le]
        constructor <;> linarith
      exact absurd (lt_of_lt_of_le hy (le_trans h5 han)) (lt_irrefl _)
    unfold tailV
    rw [hempty, Finset.sum_empty]
    exact mul_nonneg hC0.le hE.le
  have han' : a < n := not_le.1 han
  by_cases hsmall : t * (n : ℝ) ^ δ < C1
  · have htC : t ≤ C1 :=
      le_of_lt (lt_of_le_of_lt (le_mul_of_one_le_right ht0.le hnδ) hsmall)
    have h1 : 1 ≤ Real.exp (κ / 2 * C1) * Real.exp (-(κ / 2 * t)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left htC (show 0 ≤ κ / 2 by positivity)
      linarith
    exact le_trans (CritTwoLineStmt_le_one hlam _ _ _ _)
      (le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) hE.le))
  have hbig : C1 ≤ t * (n : ℝ) ^ δ := not_lt.1 hsmall
  set s : ℝ := t * (n : ℝ) ^ δ / C1 with hsdef
  have hs1 : 1 ≤ s := (one_le_div hC10).2 hbig
  have htδ0 : 0 ≤ t * (n : ℝ) ^ δ := by positivity
  have hsn : s ≤ n := by
    have h1 : s ≤ t * (n : ℝ) ^ δ := div_le_self htδ0 hC11
    have h2 : t * (n : ℝ) ^ δ ≤ a := mul_le_mul_of_nonneg_left hδle ht0.le
    linarith
  have hthr : C1z * s * (n : ℝ) ^ β0 ≤ a := by
    have h1 : C1 * s * (n : ℝ) ^ β0 = a := by
      have h2 : C1 * s = t * (n : ℝ) ^ δ := by rw [hsdef, mul_div_cancel₀ _ hC10.ne']
      rw [h2, mul_assoc, ← Real.rpow_add hn0, hadef, hδdef, sub_add_cancel]
    rw [← h1]
    have hs0 : 0 ≤ s := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1z' hs0)
      (Real.rpow_nonneg hn0.le _)
  set Ev : ℝ := Real.exp (-(κ * (t * (n : ℝ) ^ δ))) with hEvdef
  have hEv : 0 < Ev := Real.exp_pos _
  have hX : (lawLeft lam).real {ω | a < |(respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2 - ρ * n|}
      ≤ C1 * (n + 1) * Ev := by
    have h1 := hzero n hn s hs1 hsn
    have h2 : lawLeft lam {ω | a < |(respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2 - ρ * n|}
        ≤ ENNReal.ofReal (C1z * (n + 1) * Real.exp (-(c1 * s))) :=
      le_trans (measure_mono fun ω hω => lt_of_le_of_lt hthr hω) h1
    have h3 : Real.exp (-(c1 * s)) ≤ Ev := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h4 : c1 * s = c1 / C1 * (t * (n : ℝ) ^ δ) := by rw [hsdef]; ring
      rw [h4]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) htδ0
    have h5 : C1z * (n + 1) * Real.exp (-(c1 * s)) ≤ C1 * (n + 1) * Ev :=
      mul_le_mul (mul_le_mul_of_nonneg_right hC1z' (by positivity)) h3 (Real.exp_pos _).le
        (by positivity)
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (le_trans h2 (ENNReal.ofReal_le_ofReal h5))
  have hV : tailV lam (seg 1 n) (seg 1 n) (ρ * n) a ≤ K * n * Ev := by
    refine le_trans (hret n hn (ρ * n) a) ?_
    have h1 : Real.exp (-(c2 * n)) ≤ Ev := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      refine mul_le_mul (min_le_right _ _) ?_ htδ0 hc2.le
      exact le_trans (mul_le_mul_of_nonneg_left hδle ht0.le) han'.le
    have h2 : C2 * Real.exp (-(c2 * n)) ≤ C2 * n * Ev :=
      mul_le_mul (le_mul_of_one_le_right hC2.le hn1) h1 (Real.exp_pos _).le (by positivity)
    have h3 : C1 * (n + 1) * Ev ≤ C1 * (2 * n) * Ev :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC10.le) hEv.le
    have h4 : K * n * Ev = 2 * (C1 * (2 * n) * Ev) + C2 * n * Ev := by rw [hKdef]; ring
    linarith
  have hpow : (n : ℝ) * Ev ≤ M * Real.exp (-(κ / 2 * t)) := by
    have hy : 0 < (n : ℝ) ^ δ := by linarith
    have h1 := CritTwoStmt_power p (κ / 2) ((n : ℝ) ^ δ) hp (by positivity) hy
    have h2 : p * Real.log ((n : ℝ) ^ δ) = Real.log n := by
      rw [Real.log_rpow hn0, hpdef, ← mul_assoc, div_mul_cancel₀ _ hδ.ne', one_mul]
    rw [h2] at h1
    have h3 : (n : ℝ) * Ev = Real.exp (Real.log n + -(κ * (t * (n : ℝ) ^ δ))) := by
      rw [Real.exp_add, Real.exp_log hn0]
    rw [h3, hMdef, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 : κ / 2 * (n : ℝ) ^ δ ≤ κ / 2 * (t * (n : ℝ) ^ δ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hy.le ht) (by positivity)
    have h5 : κ / 2 * t ≤ κ / 2 * (t * (n : ℝ) ^ δ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht0.le hnδ) (by positivity)
    linarith
  have hfin : tailV lam (seg 1 n) (seg 1 n) (ρ * n) a ≤ K * M * Real.exp (-(κ / 2 * t)) := by
    refine le_trans hV ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow hK.le
  exact le_trans hfin (mul_le_mul_of_nonneg_right (le_max_left _ _) hE.le)

end ArwHyper.Wired
