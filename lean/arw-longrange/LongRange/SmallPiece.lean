/-
The choice of `α₀` after Lemma 1: every small `α` satisfies `Small`. As `α` decreases to `0` the
probability `ε` tends to `0` and `ε ^ α` tends to `1`, so `η / ε`, `Θ`, `K` and `J_*` tend to
infinity and the series in the last condition tends to `0`.
-/
import LongRange.ShortPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity Filter Topology
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace SmallPiece

private lemma series_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 10) :
    3 * ∑' n : ℕ, x ^ (n + 1) ≤ 1 / 3 := by
  have hx1 : x < 1 := by linarith
  simp_rw [pow_succ']
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 hx1, ← div_eq_mul_inv, ← mul_div_assoc,
    div_le_iff₀ (by linarith)]
  linarith

end SmallPiece

open SmallPiece in
theorem SmallPiece_holds : SmallPiece := by
  intro d hd lam hlam c₀ C₀ hW
  obtain ⟨hc, _, hC, hα⟩ := hW
  have hu : 0 < uOf lam := by
    have : lam / (1 + lam) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    unfold uOf sOf
    linarith
  have hg : 0 < gOf lam := by
    unfold gOf
    linarith
  have ha : 0 < aOf lam := by
    have : Real.exp (-(gOf lam / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    unfold aOf
    exact div_pos (mul_pos hu (by linarith)) two_pos
  have hq : 0 < qOf lam := by
    unfold qOf
    linarith
  have hη : 0 < etaOf lam c₀ :=
    lt_min (by linarith) (lt_min (div_pos hc (by positivity)) one_pos)
  have hκ : 0 < kappaOf d c₀ := by
    unfold kappaOf
    exact mul_pos (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _))
      (Real.rpow_pos_of_pos (by positivity) _)
  have hI : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Set.Ioc (0 : ℝ) (1 / 4) := Ioc_mem_nhdsGT (by norm_num)
  have hid : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have heps0 : Tendsto (eps d) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ∀ C : ℝ, Tendsto (fun α : ℝ => C * α) (𝓝[>] 0) (𝓝 0) := fun C => by
      simpa using hid.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h1 c₀) (h1 C₀) ?_ ?_
    · filter_upwards [hI] with α h using (hα α h).2.2.1
    · filter_upwards [hI] with α h using (hα α h).2.2.2.1
  have heps : Tendsto (eps d) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨heps0, ?_⟩
    filter_upwards [hI] with α h using lt_of_lt_of_le (mul_pos hc h.1) (hα α h).2.2.1
  have hinv : Tendsto (fun α => (eps d α)⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.comp heps
  have hηinv : Tendsto (fun α => etaOf lam c₀ / eps d α) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using hinv.const_mul_atTop hη
  have hΘ : Tendsto (fun α => bigTheta d lam c₀ α) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun α => eps d α ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop := by
      refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hinv).congr' ?_
      filter_upwards [heps.eventually self_mem_nhdsWithin] with α h
      have h0 : 0 ≤ eps d α := le_of_lt h
      rw [Function.comp_apply, Real.inv_rpow h0, Real.rpow_neg h0]
    exact (h1.const_mul_atTop (mul_pos hκ hη)).atTop_div_const (by norm_num)
  -- the conditions, one by one
  have e2 : ∀ᶠ α in 𝓝[>] (0 : ℝ), eps d α ≤ 1 / 2 :=
    heps0.eventually_le_const (by norm_num)
  have e3 : ∀ᶠ α in 𝓝[>] (0 : ℝ), max 2 (kOf lam : ℝ) ≤ etaOf lam c₀ / eps d α :=
    hηinv.eventually_ge_atTop _
  have e4 : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      C₀ * (1 + 1 / c₀) * eps d α ^ (1 / 2 : ℝ) ≤ gOf lam / 8 := by
    have h := (heps0.rpow_const (p := 1 / 2) (Or.inr (by norm_num))).const_mul (C₀ * (1 + 1 / c₀))
    rw [Real.zero_rpow (by norm_num), mul_zero] at h
    exact h.eventually_le_const (by linarith)
  have e5 : ∀ᶠ α in 𝓝[>] (0 : ℝ), 1 / 2 ≤ eps d α ^ α := by
    have h : Tendsto (fun α => Real.exp (α * Real.log c₀ + α * Real.log α)) (𝓝[>] 0)
        (𝓝 (Real.exp 0)) := by
      refine Tendsto.rexp ?_
      have h' : Continuous fun α : ℝ => α * Real.log c₀ + α * Real.log α :=
        (continuous_id.mul continuous_const).add Real.continuous_mul_log
      simpa using (h'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Real.exp_zero] at h
    filter_upwards [hI, h.eventually_const_le (show (1 / 2 : ℝ) < 1 by norm_num)] with α h1 h2
    have hcα : 0 < c₀ * α := mul_pos hc h1.1
    refine le_trans h2 (le_trans (le_of_eq ?_)
      (Real.rpow_le_rpow hcα.le (hα α h1).2.2.1 h1.1.le))
    rw [Real.rpow_def_of_pos hcα, Real.log_mul hc.ne' h1.1.ne']
    ring_nf
  have e6 : ∀ᶠ α in 𝓝[>] (0 : ℝ), α * (1 + 2 / (d : ℝ)) ≤ 1 / 2 := by
    have h := hid.mul_const (1 + 2 / (d : ℝ))
    rw [zero_mul] at h
    exact h.eventually_le_const (by norm_num)
  have e7 : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      1 / 2 ≤ (102 : ℝ) ^ (-(α : ℝ)) * (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-(α / d)) := by
    have h1 : Continuous fun α : ℝ => (102 : ℝ) ^ (-α) :=
      (Real.continuous_const_rpow (by norm_num)).comp continuous_neg
    have h2 : Continuous fun α : ℝ => (2 : ℝ) ^ (-α) :=
      (Real.continuous_const_rpow (by norm_num)).comp continuous_neg
    have h3 : Continuous fun α : ℝ => (2 : ℝ) ^ (-(α / d)) :=
      (Real.continuous_const_rpow (by norm_num)).comp (continuous_id.div_const _).neg
    have h := (((h1.mul h2).mul h3).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [Pi.mul_apply, neg_zero, zero_div, Real.rpow_zero, mul_one] at h
    exact h.eventually_const_le (by norm_num)
  have e8 : ∀ᶠ α in 𝓝[>] (0 : ℝ), 8 * ((kOf lam : ℝ) + 1) ≤ bigTheta d lam c₀ α :=
    hΘ.eventually_ge_atTop _
  have e9 : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      Real.exp (-(bigTheta d lam c₀ α / 16)) ≤ 3 * aOf lam / 8 :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hΘ.atTop_div_const (by norm_num : (0 : ℝ) < 16))).eventually_le_const (by linarith)
  have hJ : Tendsto (fun α => jStar d lam c₀ α) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun α => ⌈bigTheta d lam c₀ α / 4⌉₊ / 2) (𝓝[>] 0) atTop :=
      (Nat.tendsto_div_const_atTop two_ne_zero).comp
        (tendsto_nat_ceil_atTop.comp (hΘ.atTop_div_const (by norm_num : (0 : ℝ) < 4)))
    have h2 : Tendsto (fun α => bigK d lam c₀ α) (𝓝[>] 0) atTop :=
      tendsto_nat_floor_atTop.comp hηinv
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [h1.eventually_ge_atTop n, h2.eventually_ge_atTop n] with α a b
    exact le_min a b
  have e10 : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      Real.exp (-(qOf lam * jStar d lam c₀ α / 8)) ≤ 1 / 10 := by
    have h1 : Tendsto (fun α => (jStar d lam c₀ α : ℝ)) (𝓝[>] 0) atTop :=
      tendsto_natCast_atTop_atTop.comp hJ
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((h1.const_mul_atTop hq).atTop_div_const (by norm_num : (0 : ℝ) < 8))).eventually_le_const
      (by norm_num)
  have hall : ∀ᶠ α in 𝓝[>] (0 : ℝ), Small d lam c₀ C₀ α := by
    filter_upwards [hI, e2, e3, e4, e5, e6, e7, e8, e9, e10] with α h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
    have e : ∀ n : ℕ, Real.exp (-(qOf lam * jStar d lam c₀ α * (n + 1) / 8))
        = Real.exp (-(qOf lam * jStar d lam c₀ α / 8)) ^ (n + 1) := fun n => by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [e]
    exact series_le (Real.exp_pos _).le h10
  obtain ⟨α₀, h0, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hall
  exact ⟨α₀, h0, fun α h => hsub h⟩

end Short
end ArwLongrange
