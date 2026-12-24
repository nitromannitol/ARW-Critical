import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.LimitFamily.Basics

/-!
Lines 522-528: the induction step about the origin. The short length is `r = ⌊θ n⌋`, the two
boxes about it come from the estimate at that length moved to the centres of the inside inputs,
and `DetStep` compares with the anchors.
-/

open MeasureTheory Filter ArwStacks
open scoped ENNReal Topology

namespace ArwHyper

/-- A small `θ` for which the three terms of the induction step are below `θ ^ (-1/4)`. -/
theorem P1_OriginStep_theta (Ca Cm β : ℝ) (hβ : 0 < β) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
      Ca * (1 + Real.log (2 / θ)) * θ ^ (1 / 4 : ℝ)
        + 2 * Cm * (3 + (Real.log 3 - 10 * Real.log θ)) * θ ^ β
        + 12 * θ ≤ 1 := by
  have hid : Tendsto (fun θ : ℝ => θ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow : ∀ s : ℝ, 0 < s → Tendsto (fun θ : ℝ => θ ^ s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro s hs
    have h := hid.rpow_const (p := s) (Or.inr hs.le)
    rwa [Real.zero_rpow hs.ne'] at h
  have h4 := hpow (1 / 4) (by norm_num)
  have l4 := tendsto_log_mul_rpow_nhdsGT_zero (r := (1 / 4 : ℝ)) (by norm_num)
  have lb := tendsto_log_mul_rpow_nhdsGT_zero hβ
  have T : Tendsto (fun θ : ℝ =>
      Ca * ((1 + Real.log 2) * θ ^ (1 / 4 : ℝ) - Real.log θ * θ ^ (1 / 4 : ℝ))
        + 2 * Cm * ((3 + Real.log 3) * θ ^ β - 10 * (Real.log θ * θ ^ β))
        + 12 * θ) (𝓝[>] (0 : ℝ))
      (𝓝 (Ca * ((1 + Real.log 2) * 0 - 0)
        + 2 * Cm * ((3 + Real.log 3) * 0 - 10 * 0) + 12 * 0)) :=
    ((((h4.const_mul _).sub l4).const_mul Ca).add
      ((((hpow β hβ).const_mul _).sub (lb.const_mul 10)).const_mul (2 * Cm))).add
        (hid.const_mul 12)
  have hz : Ca * ((1 + Real.log 2) * 0 - 0)
      + 2 * Cm * ((3 + Real.log 3) * 0 - 10 * 0) + 12 * 0 = (0 : ℝ) := by ring
  rw [hz] at T
  have e1 := T.eventually_le_const (show (0 : ℝ) < 1 by norm_num)
  have e2 : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), θ ≤ 1 / 2 :=
    hid.eventually_le_const (by norm_num)
  have e3 : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), 0 < θ := eventually_mem_nhdsWithin
  obtain ⟨θ, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
  refine ⟨θ, h3, h2, le_trans (le_of_eq ?_) h1⟩
  rw [Real.log_div two_ne_zero h3.ne']
  ring

/-- The two means at zero input lie between zero and the length. -/
theorem P1_OriginStep_means (𝓜 : Set Model) (hSol : SolAE 𝓜) (hZero : ZeroSol) (lam : Model) (hlam : lam ∈ 𝓜)
    (m : ℕ) : (0 ≤ fmean lam m ∧ fmean lam m ≤ m) ∧ (0 ≤ gmean lam m ∧ gmean lam m ≤ m) := by
  have hae : ∀ᵐ ω ∂lawLeft lam,
      (0 ≤ (respS 0 ω 0 m 0 0).1 ∧ (respS 0 ω 0 m 0 0).1 ≤ m) ∧
      (0 ≤ (respS 0 ω 0 m 0 0).2 ∧ (respS 0 ω 0 m 0 0).2 ≤ m) := by
    filter_upwards [(hSol lam hlam).1] with ω hω
    obtain ⟨h1, h2, h3, _⟩ := hZero ω hω 0 m
    exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
  have key : ∀ f : LineEnv → ℝ, (∀ᵐ ω ∂lawLeft lam, 0 ≤ f ω ∧ f ω ≤ m) →
      0 ≤ ∫ ω, f ω ∂lawLeft lam ∧ ∫ ω, f ω ∂lawLeft lam ≤ m := by
    intro f hf
    refine ⟨integral_nonneg_of_ae (hf.mono fun ω h => h.1), ?_⟩
    have hb : ∀ᵐ ω ∂lawLeft lam, ‖f ω‖ ≤ (m : ℝ) := by
      filter_upwards [hf] with ω h
      rw [Real.norm_of_nonneg h.1]
      exact h.2
    have h := norm_integral_le_of_norm_le_const hb
    rw [probReal_univ, mul_one] at h
    exact le_trans (le_abs_self _) h
  exact ⟨key _ (hae.mono fun ω h => h.1), key _ (hae.mono fun ω h => h.2)⟩

set_option maxHeartbeats 1000000 in
-- one long chain of real inequalities with many local abbreviations
theorem P1_OriginStep_holds (𝓜 : Set Model) : P1_OriginStep 𝓜 := by
  intro hSol _hMeas hZero hTr hMove hAnch hDet lam hlam β hβ hβ1
  obtain ⟨Cm, hCm, hMove⟩ := hMove
  obtain ⟨Ca, hCa, hAnch⟩ := hAnch lam hlam β hβ hβ1
  have hβ0 : 0 < β := by linarith
  obtain ⟨θ, hθ, hθ2, hsmall⟩ := P1_OriginStep_theta Ca Cm β hβ0
  have hθ1 : θ < 1 := by linarith
  set C0 : ℝ := θ ^ (-(1 / 4) : ℝ) with hC0
  have hC01 : 1 ≤ C0 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ hθ1.le (by norm_num)
  set B : ℝ := (θ ^ 10)⁻¹ with hB
  have hθ10 : 0 < θ ^ 10 := pow_pos hθ 10
  have hB1 : 1 ≤ B := (one_le_inv₀ hθ10).2 (pow_le_one₀ hθ.le hθ1.le)
  obtain ⟨A1, hA1, hAnch⟩ := hAnch θ hθ hθ1
  obtain ⟨A2, _, hMove⟩ := hMove lam hlam β hβ hβ1 C0 hC01 B hB1
  refine ⟨θ, C0, max A1 A2, hθ, hθ1, hC01, le_trans hA1 (le_max_left _ _), ?_⟩
  intro A hA N n hInd hn hnN hIH t ht
  have hAA1 : A1 ≤ A := le_trans (le_max_left _ _) hA
  have hAA2 : A2 ≤ A := le_trans (le_max_right _ _) hA
  have hA1' : 1 ≤ A := le_trans hA1 hAA1
  have ht0 : 0 < t := by linarith
  -- the short length
  have hθn : 2 ≤ θ * n := by
    rw [div_le_iff₀ hθ] at hn
    linarith
  set r : ℕ := ⌊θ * n⌋₊ with hr
  have hrle : (r : ℝ) ≤ θ * n := Nat.floor_le (by positivity)
  have hrlt : θ * n < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr1 : 1 ≤ r := Nat.le_floor (by push_cast; linarith)
  have hrge : θ * n / 2 ≤ (r : ℝ) := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hθn' : θ * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right hθ2 hn0
  have hrn : r < n := by
    have : (r : ℝ) < n := by linarith
    exact_mod_cast this
  have hn1 : 1 ≤ n := by omega
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hr0 : (0 : ℝ) < r := by linarith
  -- the scales
  set q : ℝ := Qs β A n with hq
  set q' : ℝ := Qs β A r with hq'
  have hq1 : 1 ≤ q := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1' hβ0.le
    exact le_trans hA1' (le_mul_of_one_le_right (by linarith) h1)
  have hq'1 : 1 ≤ q' := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) ^ β := Real.one_le_rpow hr1' hβ0.le
    exact le_trans hA1' (le_mul_of_one_le_right (by linarith) h1)
  have hq0 : 0 < q := by linarith
  have hq'0 : 0 < q' := by linarith
  have hq'q : q' ≤ θ ^ β * q := by
    have h1 : (r : ℝ) ^ β ≤ (θ * n) ^ β := Real.rpow_le_rpow (by positivity) hrle hβ0.le
    rw [Real.mul_rpow hθ.le hn0] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ A by linarith)
    calc q' = A * (r : ℝ) ^ β := rfl
      _ ≤ A * (θ ^ β * (n : ℝ) ^ β) := h2
      _ = θ ^ β * q := by rw [hq]; unfold Qs; ring
  have hqq' : q ≤ 2 / θ * q' := by
    have hx : 1 ≤ (n : ℝ) / r := by
      rw [one_le_div hr0]
      exact_mod_cast hrn.le
    have h1 : ((n : ℝ) / r) ^ β ≤ (n : ℝ) / r := by
      have := Real.rpow_le_rpow_of_exponent_le hx hβ1.le
      rwa [Real.rpow_one] at this
    have h2 : (n : ℝ) / r ≤ 2 / θ := by
      rw [div_le_div_iff₀ hr0 hθ]
      linarith
    have h3 : (n : ℝ) ^ β = ((n : ℝ) / r) ^ β * (r : ℝ) ^ β := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        div_mul_cancel₀ _ hr0.ne']
    have h4 := mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg (Nat.cast_nonneg r) β)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ A by linarith)
    calc q = A * (n : ℝ) ^ β := rfl
      _ = A * (((n : ℝ) / r) ^ β * (r : ℝ) ^ β) := by rw [h3]
      _ ≤ A * (2 / θ * (r : ℝ) ^ β) := h5
      _ = 2 / θ * q' := by rw [hq']; unfold Qs; ring
  set D : ℝ := bigD (Qs β A) n with hD
  set D' : ℝ := bigD (Qs β A) r with hD'
  have hDq : D = ((n : ℝ) + 1) * q := rfl
  have hD'q : D' = ((r : ℝ) + 1) * q' := rfl
  have hD2 : 2 ≤ D := by
    have h1 := mul_le_mul (show (2 : ℝ) ≤ n + 1 by linarith) hq1 zero_le_one (by positivity)
    rw [hDq]; linarith
  have htD : 2 ≤ t * D := by
    have h1 := mul_le_mul ht hD2 (by norm_num) ht0.le
    linarith
  have hD'0 : 0 < D' := by rw [hD'q]; positivity
  have hDD' : D ≤ 4 / θ ^ 2 * D' := by
    have h1 : (n : ℝ) + 1 ≤ 2 / θ * ((r : ℝ) + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
      nlinarith only [hrlt, hθ1]
    have h2 := mul_le_mul h1 hqq' hq0.le (by positivity)
    have e : 2 / θ * ((r : ℝ) + 1) * (2 / θ * q') = 4 / θ ^ 2 * D' := by
      rw [hD'q]; ring
    rw [hDq, ← e]; exact h2
  have hB0 : (0 : ℝ) < B := by linarith
  have hBθ : θ ^ 10 * B = 1 := mul_inv_cancel₀ hθ10.ne'
  have hBD : 10 * D ≤ B * D' := by
    have h1 : 40 / θ ^ 2 ≤ B := by
      have h2 : θ ^ 8 ≤ (1 / 2) ^ 8 := pow_le_pow_left₀ hθ.le hθ2 8
      have e : 40 / θ ^ 2 = (40 * θ ^ 8) * B := by
        rw [div_eq_iff (by positivity)]
        linear_combination (-40 : ℝ) * hBθ
      rw [e]
      exact mul_le_of_le_one_left (by positivity) (by
        have : ((1 : ℝ) / 2) ^ 8 = 1 / 256 := by norm_num
        linarith)
    have e : 10 * (4 / θ ^ 2 * D') = 40 / θ ^ 2 * D' := by ring
    calc 10 * D ≤ 10 * (4 / θ ^ 2 * D') := by linarith
      _ = 40 / θ ^ 2 * D' := e
      _ ≤ B * D' := mul_le_mul_of_nonneg_right h1 hD'0.le
  -- the constants of the two errors
  set ℓ : ℝ := Real.log (2 / θ) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [one_le_div hθ]; linarith)
  set L : ℝ := Real.log (2 + B) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLle : L ≤ Real.log 3 - 10 * Real.log θ := by
    have h1 : L ≤ Real.log (3 * B) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul three_ne_zero hB0.ne', hB, Real.log_inv, Real.log_pow] at h1
    push_cast at h1
    linarith
  set E1 : ℝ := Ca * (t + ℓ) * q with hE1
  set E2 : ℝ := Cm * C0 * (t + 2 + L) * q' with hE2
  have hC00 : 0 < C0 := by linarith
  have hE10 : 0 ≤ E1 :=
    mul_nonneg (mul_nonneg hCa.le (by linarith)) hq0.le
  have hE20 : 0 ≤ E2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hCm.le hC00.le) (by linarith)) hq'0.le
  have hsum : E1 + 2 * E2 + 12 * θ * t * q ≤ C0 * t * q := by
    have htq : 0 ≤ t * q := mul_nonneg ht0.le hq0.le
    have h1 : E1 ≤ Ca * (1 + ℓ) * (t * q) := by
      have h2 : t + ℓ ≤ (1 + ℓ) * t := by
        have := mul_le_mul_of_nonneg_left ht hℓ0
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hCa.le
      have h4 := mul_le_mul_of_nonneg_right h3 hq0.le
      calc E1 = Ca * (t + ℓ) * q := rfl
        _ ≤ Ca * ((1 + ℓ) * t) * q := h4
        _ = Ca * (1 + ℓ) * (t * q) := by ring
    have h5 : E2 ≤ Cm * C0 * (3 + (Real.log 3 - 10 * Real.log θ)) * θ ^ β * (t * q) := by
      have h2 : t + 2 + L ≤ (3 + (Real.log 3 - 10 * Real.log θ)) * t := by
        have h6 : 0 ≤ 2 + (Real.log 3 - 10 * Real.log θ) := by linarith
        have := mul_le_mul_of_nonneg_left ht h6
        linarith
      have hCC : 0 ≤ Cm * C0 := mul_nonneg hCm.le hC00.le
      have h3 := mul_le_mul_of_nonneg_left h2 hCC
      have h4 := mul_le_mul h3 hq'q hq'0.le (by
        have : 0 ≤ (3 + (Real.log 3 - 10 * Real.log θ)) * t := by
          have : 0 ≤ t + 2 + L := by linarith
          linarith
        exact mul_nonneg hCC this)
      calc E2 = Cm * C0 * (t + 2 + L) * q' := rfl
        _ ≤ Cm * C0 * ((3 + (Real.log 3 - 10 * Real.log θ)) * t) * (θ ^ β * q) := h4
        _ = _ := by ring
    have hC0θ : C0 * θ ^ (1 / 4 : ℝ) = 1 := by
      rw [hC0, ← Real.rpow_add hθ]
      norm_num
    have h6 := mul_le_mul_of_nonneg_left hsmall hC00.le
    have e : C0 * (Ca * (1 + ℓ) * θ ^ (1 / 4 : ℝ)
          + 2 * Cm * (3 + (Real.log 3 - 10 * Real.log θ)) * θ ^ β + 12 * θ)
        = Ca * (1 + ℓ) * (C0 * θ ^ (1 / 4 : ℝ))
          + 2 * (Cm * C0 * (3 + (Real.log 3 - 10 * Real.log θ)) * θ ^ β) + 12 * θ * C0 := by
      ring
    rw [e, hC0θ, mul_one, mul_one] at h6
    have h7 : 12 * θ ≤ 12 * θ * C0 := le_mul_of_one_le_right (by positivity) hC01
    have h8 : Ca * (1 + ℓ) + 2 * (Cm * C0 * (3 + (Real.log 3 - 10 * Real.log θ)) * θ ^ β)
        + 12 * θ ≤ C0 := by linarith
    have h9 := mul_le_mul_of_nonneg_right h8 htq
    calc E1 + 2 * E2 + 12 * θ * t * q
        ≤ Ca * (1 + ℓ) * (t * q)
          + 2 * (Cm * C0 * (3 + (Real.log 3 - 10 * Real.log θ)) * θ ^ β * (t * q))
          + 12 * θ * t * q := by linarith
      _ = (Ca * (1 + ℓ) + 2 * (Cm * C0 * (3 + (Real.log 3 - 10 * Real.log θ)) * θ ^ β)
          + 12 * θ) * (t * q) := by ring
      _ ≤ C0 * (t * q) := h9
      _ = C0 * t * q := by ring
  -- the window is wide enough for `DetStep`
  have hwin : E1 + E2 < (10 * (t * D) - 3 * (2 * (t * D)) - 1) / (r + 1) := by
    have h1 : E1 + E2 ≤ C0 * t * q := by
      have : 0 ≤ 12 * θ * t * q := by positivity
      linarith
    have h2 : C0 ≤ θ⁻¹ := by
      rw [hC0, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hθ hθ1.le (by norm_num)
    have h3 : C0 * t * q ≤ θ⁻¹ * (t * q) := by
      have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ t * q by positivity)
      linarith
    have h4 : θ⁻¹ * (t * q) < 3 * (t * D) / (r + 1) := by
      rw [lt_div_iff₀ (by positivity), inv_mul_eq_div, div_mul_eq_mul_div, div_lt_iff₀ hθ]
      have h5 : (r : ℝ) + 1 < 3 * θ * ((n : ℝ) + 1) := by nlinarith only [hrle, hθn, hθ]
      have h6 := mul_lt_mul_of_pos_left h5 (show 0 < t * q by positivity)
      rw [hDq]
      linarith
    have h7 : 3 * (t * D) / (r + 1) ≤ (10 * (t * D) - 3 * (2 * (t * D)) - 1) / (r + 1) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  -- the three bad events
  have htail : 1 ≤ t + 2 := by linarith
  set p2 : ℝ := (r + 1) * (fmean lam r - fmean lam n) with hp2
  set p3 : ℝ := (r + 1) * (gmean lam r - gmean lam n) with hp3
  have hmr := P1_OriginStep_means 𝓜 hSol hZero lam hlam r
  have hmn := P1_OriginStep_means 𝓜 hSol hZero lam hlam n
  have hrnR : (r : ℝ) ≤ n := by exact_mod_cast hrn.le
  have hBr : ((r : ℝ) + 1) * n ≤ B * ((r : ℝ) ^ 2 + (t + 2) * D') := by
    have h1 : (n : ℝ) ≤ ((r : ℝ) + 1) / θ := by
      rw [le_div_iff₀ hθ]; linarith
    have h2 : ((r : ℝ) + 1) * n ≤ 4 / θ * (r : ℝ) ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ r + 1 by positivity)
      have h4 : ((r : ℝ) + 1) * (((r : ℝ) + 1) / θ) ≤ 4 / θ * (r : ℝ) ^ 2 := by
        rw [mul_div_assoc', div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by
          nlinarith only [hr1', mul_nonneg (sub_nonneg.2 hr1')
            (show (0 : ℝ) ≤ 3 * r + 1 by linarith)]) hθ.le
      exact h3.trans h4
    have h5 : 4 / θ ≤ B := by
      have h6 : θ ^ 9 ≤ (1 / 2) ^ 9 := pow_le_pow_left₀ hθ.le hθ2 9
      have e : 4 / θ = (4 * θ ^ 9) * B := by
        rw [div_eq_iff hθ.ne']
        linear_combination (-4 : ℝ) * hBθ
      rw [e]
      exact mul_le_of_le_one_left (by positivity) (by
        have : ((1 : ℝ) / 2) ^ 9 = 1 / 512 := by norm_num
        linarith)
    refine h2.trans ((mul_le_mul_of_nonneg_right h5 (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hB0.le))
    exact mul_nonneg (by linarith) hD'0.le
  have hcentre : ∀ x y : ℝ, 0 ≤ x → x ≤ r → 0 ≤ y → y ≤ n →
      |((r : ℝ) + 1) * (x - y)| ≤ B * ((r : ℝ) ^ 2 + (t + 2) * bigD (Qs β A) r) := by
    intro x y hx0 hx hy0 hy
    have h1 : |x - y| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ r + 1 by positivity), ← hD']
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hBr
  have hzero : |(0 : ℝ)| ≤ B * ((r : ℝ) ^ 2 + (t + 2) * bigD (Qs β A) r) := by
    rw [abs_zero, ← hD']
    exact mul_nonneg hB0.le (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hD'0.le))
  have hOr := hIH r hr1 hrn
  have hF := hMove A hAA2 r hr1 hOr (t + 2) (0, p2) htail hzero
    (hcentre _ _ hmr.1.1 hmr.1.2 hmn.1.1 hmn.1.2)
  have hG := hMove A hAA2 r hr1 hOr (t + 2) (p3, 0) htail
    (hcentre _ _ hmr.2.1 hmr.2.2 hmn.2.1 hmn.2.2) hzero
  rw [← hD', ← hq', ← hE2] at hF hG
  have hAn := hAnch A hAA1 N n hInd hn1 hnN t ht
  rw [← hD, ← hq, ← hE1] at hAn
  have hmp := hTr.1 lam hlam ((n - r : ℕ) : ℤ)
  set SG := boxBad lam 0 r (p3, 0) (B * (t + 2) * D') E2 with hSG
  have hG' : lawLeft lam (moveSites ((n - r : ℕ) : ℤ) ⁻¹' SG)
      ≤ ENNReal.ofReal (Real.exp (-(t + 2))) := by
    refine le_trans (Measure.le_map_apply hmp.measurable.aemeasurable _) ?_
    rw [hmp.map_eq]
    exact hG
  have hsub : ∀ᵐ ω ∂lawLeft lam,
      ω ∈ boxBad lam 0 n 0 (t * D) (C0 * t * q) →
      ω ∈ ({ω | ¬ ∀ a c : ℤ, |(a : ℝ)| ≤ t * D → |(c : ℝ)| ≤ t * D →
            (∃ a0 c0 : ℤ, a0 ≤ a ∧ c0 ≤ c ∧
              (a : ℝ) - a0 ≤ 2 * θ ^ 2 * t * D ∧ (c : ℝ) - c0 ≤ 2 * θ ^ 2 * t * D ∧
              errS lam ω 0 n a0 c0 ≤ E1) ∧
            (∃ a1 c1 : ℤ, a ≤ a1 ∧ c ≤ c1 ∧
              (a1 : ℝ) - a ≤ 2 * θ ^ 2 * t * D ∧ (c1 : ℝ) - c ≤ 2 * θ ^ 2 * t * D ∧
              errS lam ω 0 n a1 c1 ≤ E1)}
          ∪ boxBad lam 0 r (0, p2) (B * (t + 2) * D') E2)
          ∪ moveSites ((n - r : ℕ) : ℤ) ⁻¹' SG := by
    filter_upwards [(hSol lam hlam).1] with ω hω hbad
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨hanch, hboxF⟩, hboxG⟩ := hcon
    have hanch' := not_not.1 hanch
    obtain ⟨a, c, ha, hc, herr⟩ := hbad
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at ha hc
    obtain ⟨⟨a0, c0, ha0, hc0, da0, dc0, e0⟩, a1, c1, ha1, hc1, da1, dc1, e1⟩ :=
      hanch' a c ha hc
    have hbig : 10 * (t * D) ≤ B * (t + 2) * D' := by
      have h1 := mul_le_mul_of_nonneg_left hBD ht0.le
      have h2 : t * (B * D') ≤ (t + 2) * (B * D') :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hB0.le hD'0.le)
      calc 10 * (t * D) = t * (10 * D) := by ring
        _ ≤ t * (B * D') := h1
        _ ≤ (t + 2) * (B * D') := h2
        _ = B * (t + 2) * D' := by ring
    have htD0 : 0 ≤ t * D := by linarith
    have hsmallR : 2 * (t * D) ≤ B * (t + 2) * D' := by linarith
    have boxF : ∀ x v : ℤ, |(x : ℝ)| ≤ 2 * (t * D) → |(v : ℝ) - p2| ≤ 10 * (t * D) →
        errS lam ω 0 r x v ≤ E2 := by
      intro x v hx hv
      by_contra h
      refine hboxF ⟨x, v, ?_, le_trans hv hbig, not_le.1 h⟩
      show |(x : ℝ) - 0| ≤ B * (t + 2) * D'
      rw [sub_zero]
      exact le_trans hx hsmallR
    have boxG : ∀ v y : ℤ, |(v : ℝ) - p3| ≤ 10 * (t * D) → |(y : ℝ)| ≤ 2 * (t * D) →
        errS lam ω ((n - r : ℕ) : ℤ) r v y ≤ E2 := by
      intro v y hv hy
      have e : errS lam ω ((n - r : ℕ) : ℤ) r v y
          = errS lam (moveSites ((n - r : ℕ) : ℤ) ω) 0 r v y := by
        have h0 := hTr.2 0 ω ((n - r : ℕ) : ℤ) r v y
        have hz : (fun s => (0 : ℤ → ℤ) (s + ((n - r : ℕ) : ℤ))) = (0 : ℤ → ℤ) := rfl
        rw [hz] at h0
        simp only [errS, residS, respS, h0]
      rw [e]
      by_contra h
      refine hboxG ⟨v, y, le_trans hv hbig, ?_, not_le.1 h⟩
      show |(y : ℝ) - 0| ≤ B * (t + 2) * D'
      rw [sub_zero]
      exact le_trans hy hsmallR
    have hθsq : θ ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ hθ.le hθ2 2
      norm_num at this ⊢
      linarith
    have hδ : 2 * θ ^ 2 * t * D ≤ t * D := by
      have h1 := mul_le_mul_of_nonneg_right hθsq htD0
      linarith
    have r0 : (a0 : ℝ) ≤ a := by exact_mod_cast ha0
    have r1 : (a : ℝ) ≤ a1 := by exact_mod_cast ha1
    have s0 : (c0 : ℝ) ≤ c := by exact_mod_cast hc0
    have s1 : (c : ℝ) ≤ c1 := by exact_mod_cast hc1
    have haa := abs_le.1 ha
    have hcc := abs_le.1 hc
    have ba0 : |(a0 : ℝ)| ≤ 2 * (t * D) := abs_le.2 ⟨by linarith, by linarith⟩
    have bc0 : |(c0 : ℝ)| ≤ 2 * (t * D) := abs_le.2 ⟨by linarith, by linarith⟩
    have ba1 : |(a1 : ℝ)| ≤ 2 * (t * D) := abs_le.2 ⟨by linarith, by linarith⟩
    have bc1 : |(c1 : ℝ)| ≤ 2 * (t * D) := abs_le.2 ⟨by linarith, by linarith⟩
    have key := hDet ω hω lam n r hr1 hrn.le (2 * (t * D)) (10 * (t * D))
      (2 * θ ^ 2 * t * D) E1 E2 (by positivity) hE10 hE20 hwin boxF boxG
      a c a0 c0 a1 c1 ha0 ha1 hc0 hc1 da0 da1 dc0 dc1 ba0 bc0 ba1 bc1 e0 e1
    have hlast : 3 * (2 * θ ^ 2 * t * D) / (r + 1) ≤ 12 * θ * t * q := by
      rw [div_le_iff₀ (by positivity), hDq]
      have h1 : θ * ((n : ℝ) + 1) ≤ 2 * ((r : ℝ) + 1) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6 * θ * t * q by positivity)
      linarith
    exact absurd herr (not_lt.2 (le_trans key (le_trans (by linarith) hsum)))
  refine le_trans (measure_mono_ae hsub) (le_trans (measure_union_le _ _) ?_)
  refine le_trans (add_le_add (le_trans (measure_union_le _ _) (add_le_add hAn hF)) hG') ?_
  have h3 : Real.exp (-(t + 2)) ≤ Real.exp (-t) / 3 := by
    have h1 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    have e : Real.exp (-(t + 2)) = Real.exp (-t) / Real.exp 2 := by
      rw [← Real.exp_sub]; ring_nf
    rw [e]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h1
  have h0 : 0 ≤ Real.exp (-(t + 2)) := (Real.exp_pos _).le
  have h4 : 0 ≤ Real.exp (-t) / 3 := by positivity
  rw [← ENNReal.ofReal_add h4 h0, ← ENNReal.ofReal_add (add_nonneg h4 h0) h0]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end ArwHyper
