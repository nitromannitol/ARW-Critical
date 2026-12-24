/-
Two adjacent sites whose first vertices lie in one tree, at tree distance between `t` and `L`, are
counted at their last common ancestor: two fresh walks end at adjacent sites with probability
`O(τ^(q+1))`, and there are boundedly many accepted vertices at each visited site.
-/
import HighDimSeeded.Lower.Proofs.Shared.AccLaw

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

open LowerCut

variable {d n : ℕ}

/-- Two adjacent first vertices in one tree at tree distance in `(t, L]`. -/
theorem ancestorStmt_of (hE : ExploStmt) (hL : LazyStmt) (hR : RecordStmt) : AncestorStmt := by
  intro lam hlam q L₀ hq p₀ hp₀
  classical
  set H := Hsize q L₀ with hHdef
  set L := Lsize q L₀ with hLdef
  have hH : 1 ≤ H := by
    rw [hHdef]
    unfold Hsize
    omega
  obtain ⟨M, hM⟩ := acc_length_le hE hL hR H hH
  obtain ⟨C, hC, hTle⟩ := hT_le (q + 1)
  obtain ⟨d₁, h₁⟩ := shift_mem hlam
  set K : ℕ := (words L ×ˢ words L).card with hK
  refine ⟨2 * C * K * M * 2 ^ q, d₁, fun d hd => ?_⟩
  obtain ⟨hd0, hshift⟩ := h₁ d hd
  refine ⟨L, fun n hn z p hz hp α t ht htL => ?_⟩
  intro r
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hshift z hz)
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  set μ := lawT d n lam r p with hμ
  have hprob : IsProbabilityMeasure μ := isProb_lawT hd0 hlam hr
  set U : Finset (Torus d n) := Finset.univ.image tvec with hU
  set S := pairs t L with hS
  set h₀ : ℝ := 2 * C / (d : ℝ) ^ q with hh₀
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hh₀0 : 0 ≤ h₀ := by positivity
  -- the walk
  have hwalk : ∀ s ∈ S, hT U (s.1.length + s.2.length) 0 ≤ h₀ := by
    intro s hs
    obtain ⟨_, _, hlt, hle⟩ := Finset.mem_filter.1 hs
    refine (hTle d n _ hd0 (by omega) (by omega) U 0).trans ?_
    have hcard : (U.card : ℝ) ≤ 2 * d := by
      have : U.card ≤ 2 * d := Finset.card_image_le.trans (by simp [mul_comm])
      exact_mod_cast this
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    rw [hh₀, pow_succ]
    field_simp
  set B : ℝ≥0∞ := S.card * ENNReal.ofReal h₀ * ENNReal.ofReal (M * Tsum lam r p α) with hB
  have hPhi : ∫⁻ κ, PairSum U S (explo α H κ).acc ∂μ ≤ B :=
    pairSum_le hE hL hR hd0 hlam hr hp' α H hH M (hM d n lam r p hd0 hlam hr hp' α) U S
      (fun s hs => (Finset.mem_filter.1 hs).2.1) _
      (fun s hs => ENNReal.ofReal_le_ofReal (hwalk s hs))
  have hBtop : B ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  -- the difference of the two sums
  have hw0 : ∀ x y : Torus d n, 0 ≤ (walkT d n ^ 1) x y := walkT_pow_nonneg 1
  have hfint := integrable_farSum hE hL hR hd0 hlam hr hp' α H hH 1
  have hrow : ∀ (x : Torus d n) (g : Torus d n → ℝ),
      ∑ y, (walkT d n ^ 1) x y * g y = (∑ e : Fin d × Bool, g (tstep x e)) / (2 * d) := by
    intro x g
    rw [pow_one, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := tstep x) (fun _ _ => Finset.mem_univ _) (fun e => g (tstep x e)), Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => g y) fun e he => by rw [(Finset.mem_filter.1 he).2],
      Finset.sum_const, nsmul_eq_mul]
    unfold walkT
    ring
  -- the structure of the accepted vertices
  have hgood := ae_good hE hL hR hd0 hlam hr hp' α H hH
  have hdiff : ∀ᵐ κ ∂μ,
      ENNReal.ofReal (farSum 1 t (explo α H κ).acc - farSum 1 L (explo α H κ).acc)
      ≤ PairSum U S (explo α H κ).acc / d := by
    refine hgood.mono fun κ hκ => ?_
    set l := (explo α H κ).acc with hl
    have e : farSum 1 t l - farSum 1 L l ≤ (∑ x : Torus d n, ∑ e : Fin d × Bool,
        (if farL l t x (tstep x e) ∧ ¬farL l L x (tstep x e) then (1 : ℝ) else 0)) / (2 * d) := by
      unfold farSum
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hrow, hrow, ← sub_div, ← Finset.sum_sub_distrib]
      gcongr with e _
      by_cases h1 : farL l t x (tstep x e) <;> by_cases h2 : farL l L x (tstep x e) <;>
        simp [h1, h2]
    refine (ENNReal.ofReal_le_ofReal e).trans ?_
    have hnat : ENNReal.ofReal (∑ x : Torus d n, ∑ e : Fin d × Bool,
          (if farL l t x (tstep x e) ∧ ¬farL l L x (tstep x e) then (1 : ℝ) else 0))
        = ∑ x : Torus d n, ∑ e : Fin d × Bool,
          (if farL l t x (tstep x e) ∧ ¬farL l L x (tstep x e) then (1 : ℝ≥0∞) else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun e _ => by
        split_ifs <;> norm_num]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun e _ => by split_ifs <;> norm_num]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp
    rw [ENNReal.ofReal_div_of_pos (by positivity), hnat,
      show ENNReal.ofReal (2 * d) = 2 * (d : ℝ≥0∞) by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]]
    refine (ENNReal.div_le_div_right (count_le l hκ t L) _).trans_eq ?_
    exact ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top
  have hmain : Qfar lam r p α H 1 t - Qfar lam r p α H 1 L ≤ (B / d).toReal := by
    rw [Qfar_eq, Qfar_eq, ← integral_sub (hfint t) (hfint L)]
    refine (le_abs_self _).trans ?_
    have hnn : ∀ κ, 0 ≤ farSum 1 t (explo α H κ).acc - farSum 1 L (explo α H κ).acc := by
      intro κ
      refine sub_nonneg.2 (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left ?_ (hw0 x y))
      by_cases h : farL (explo α H κ).acc L x y
      · have : farL (explo α H κ).acc t x y := by
          obtain ⟨hne, v, w, hv, hw, hlt⟩ := h
          exact ⟨hne, v, w, hv, hw, lt_of_le_of_lt (by exact_mod_cast htL) hlt⟩
        simp [h, this]
      · rw [ite_eq_right h]
        split_ifs <;> norm_num
    rw [abs_of_nonneg (integral_nonneg hnn),
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
        ((hfint t).sub (hfint L)).aestronglyMeasurable]
    refine ENNReal.toReal_mono (ENNReal.div_ne_top hBtop (by exact_mod_cast hd0.ne')) ?_
    refine (lintegral_mono_ae hdiff).trans ?_
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (by exact_mod_cast hd0.ne'))]
    exact mul_le_mul_left hPhi _
  refine hmain.trans ?_
  have hT0 := Tsum_nonneg lam r p α
  have hSK : (S.card : ℝ) ≤ K := by
    exact_mod_cast Finset.card_filter_le _ _
  have hBr : (B / d).toReal = S.card * h₀ * (M * Tsum lam r p α) / d := by
    rw [ENNReal.toReal_div, hB, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hh₀0, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg M) hT0),
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have htau : tauOf d = 1 / (2 * d) := rfl
  have h2q : (1 : ℝ) / (d : ℝ) ^ q = 2 ^ q * tauOf d ^ q := by
    rw [htau, ← mul_pow]
    field_simp
    rw [← mul_pow, mul_one_div_cancel hd'.ne', one_pow]
  rw [hBr]
  have hMT : 0 ≤ M * Tsum lam r p α := mul_nonneg (Nat.cast_nonneg M) hT0
  refine (div_le_self (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hh₀0) hMT) hd1).trans ?_
  have : S.card * h₀ * (M * Tsum lam r p α)
      ≤ K * h₀ * (M * Tsum lam r p α) := by gcongr
  refine this.trans_eq ?_
  rw [hh₀, div_eq_mul_one_div, h2q]
  ring

end ArwHighDim.Seeded.Lower
