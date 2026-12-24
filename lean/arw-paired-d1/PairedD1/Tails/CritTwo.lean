/-
Part 2 of the critical theorem on `1, ..., n`: the count of the whole interval is within
`n ^ β'` of its mean, with an exponential tail, at every `β'` with `max β 0 < β' < 1 / 2`.
It follows from the count at zero source and the comparison with the terminal law.
-/
import PairedD1.Balanced.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal

namespace ArwPaired

open ArwHyper

/-- A bound at one exponent is a bound at every larger one. -/
private theorem hasBound_mono (lam : Model) (β β0 : ℝ) (hβ : β ≤ β0) (h : HasBound lam β) :
    HasBound lam β0 := by
  obtain ⟨K, hK, hmom⟩ := h
  refine ⟨K, hK, fun n hn θ => le_trans (lintegral_mono fun ω => ?_) (hmom n hn θ)⟩
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz : 0 ≤ errZero lam θ ω n := le_trans (abs_nonneg _) (le_max_left _ _)
  exact div_le_div_of_nonneg_left hz (mul_pos hK (Real.rpow_pos_of_pos (by linarith) _))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hβ) hK.le)

/-- The count of a set of sites is at most the length of the line. -/
private theorem countIn_le_length (n : ℕ) (I : Finset (Site 1)) (y : seg 1 n → Bool) :
    countIn (seg 1 n) I y ≤ n := by
  refine le_trans (Finset.card_filter_le _ _) (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_coe]
  unfold seg
  rw [Finset.card_map, Int.card_Ico]
  omega

private theorem segSite_surj (n : ℕ) (v : seg 1 n) : ∃ i : Fin n, segSite n i = v := by
  obtain ⟨z, hz, hzv⟩ := Finset.mem_map.1 v.2
  rw [Finset.mem_Ico] at hz
  refine ⟨⟨(z - 1).toNat, by omega⟩, Subtype.ext ?_⟩
  refine Eq.trans (funext fun _ => ?_) hzv
  change 1 + (((z - 1).toNat : ℕ) : ℤ) = z
  omega

/-- The total weight of the terminal patterns is at most one. -/
private theorem sum_lineStat_le (lam : Model) (n : ℕ) (s : Finset (seg 1 n → Bool)) :
    ∑ y ∈ s, lineStat lam n y ≤ 1 := by
  classical
  have : IsProbabilityMeasure (lam.all (Fin n)) := by unfold Model.all; infer_instance
  have : IsProbabilityMeasure (lineZ n).dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure ((lineZ n).law (lam.all (Fin n))) := by
    unfold Net.law; infer_instance
  have : IsZeroOrProbabilityMeasure ((lineZ n).stat (lam.all (Fin n))) := by
    unfold Net.stat Net.lawF
    infer_instance
  set f : (seg 1 n → Bool) → (Fin n → Bool) := fun y i => y (segSite n i) with hf
  have hinj : Function.Injective f := by
    intro y y' h
    funext v
    obtain ⟨i, rfl⟩ := segSite_surj n v
    exact congrFun h i
  have h : ∀ y, lineStat lam n y = ((lineZ n).stat (lam.all (Fin n))).real {f y} := by
    intro y
    unfold lineStat
    rw [Set.ofPred_eq_eq_singleton]
  simp_rw [h]
  rw [← Finset.sum_image (f := fun x => ((lineZ n).stat (lam.all (Fin n))).real {x})
    hinj.injOn, sum_measureReal_singleton]
  exact measureReal_le_one

/-- A logarithm against a power. -/
private theorem log_le_rpow (p a y : ℝ) (hp : 0 < p) (ha : 0 < a) (hy : 0 < y) :
    p * Real.log y - a * y ≤ p * Real.log (p / a) - p := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < a * y / p by positivity)
  have h2 : Real.log (a * y / p) = Real.log y - Real.log (p / a) := by
    rw [← Real.log_div hy.ne' (by positivity)]
    rw [div_div_eq_mul_div, mul_comm a y]
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hp.le
  have h4 : p * (a * y / p - 1) = a * y - p := by
    rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one]
  rw [h4, mul_sub] at h3
  linarith

theorem CritTwoRowStmt_holds (𝓜 : Set Model) : CritTwoRowStmt 𝓜 := by
  intro hZero hRet lam β β' hlam hβ hHB hmax hβ'
  have hβ'0 : 0 < β' := lt_of_le_of_lt (le_max_right _ _) hmax
  have hββ' : β < β' := lt_of_le_of_lt (le_max_left _ _) hmax
  set β0 : ℝ := max β (β' / 2) with hβ0def
  have hβ00 : 0 < β0 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hβ0β' : β0 < β' := max_lt hββ' (by linarith)
  have hHB0 : HasBound lam β0 := hasBound_mono lam β β0 (le_max_left _ _) hHB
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
  set ρ : ℝ := lam.rho with hρdef
  have hρ0 : 0 ≤ ρ := lam.nonneg
  have hρ1 : ρ ≤ 1 := lam.le_one
  have hE : 0 < Real.exp (-(κ / 2 * t)) := Real.exp_pos _
  have hnδ : 1 ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ.le
  have hδle : (n : ℝ) ^ δ ≤ (n : ℝ) ^ β' := Real.rpow_le_rpow_of_exponent_le hn1 hδβ'
  set a : ℝ := t * (n : ℝ) ^ β' with hadef
  by_cases han : (n : ℝ) ≤ a
  · have h0 : tailS lam n (seg 1 n) (ρ * n) a = 0 := by
      unfold tailS
      refine Finset.sum_eq_zero fun y hy => ?_
      have hy' := (Finset.mem_filter.1 hy).2
      have h1 : (countIn (seg 1 n) (seg 1 n) y : ℝ) ≤ n := by
        exact_mod_cast countIn_le_length n (seg 1 n) y
      have h2 : (0 : ℝ) ≤ countIn (seg 1 n) (seg 1 n) y := Nat.cast_nonneg _
      have h3 : ρ * n ≤ n := mul_le_of_le_one_left hn0.le hρ1
      have h4 : 0 ≤ ρ * n := mul_nonneg hρ0 hn0.le
      have h5 : |(countIn (seg 1 n) (seg 1 n) y : ℝ) - ρ * n| ≤ n := by
        rw [abs_le]
        constructor <;> linarith
      exact absurd (lt_of_lt_of_le hy' (le_trans h5 han)) (lt_irrefl _)
    rw [h0]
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
    exact le_trans (sum_lineStat_le lam n _)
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
  have hV : tailS lam n (seg 1 n) (ρ * n) a ≤ K * n * Ev := by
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
    have h1 := log_le_rpow p (κ / 2) ((n : ℝ) ^ δ) hp (by positivity) hy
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
  calc tailS lam n (seg 1 n) (ρ * n) a ≤ K * n * Ev := hV
    _ = K * (n * Ev) := by ring
    _ ≤ K * (M * Real.exp (-(κ / 2 * t))) := mul_le_mul_of_nonneg_left hpow hK.le
    _ = K * M * Real.exp (-(κ / 2 * t)) := by ring
    _ ≤ C * Real.exp (-(κ / 2 * t)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hE.le

end ArwPaired
