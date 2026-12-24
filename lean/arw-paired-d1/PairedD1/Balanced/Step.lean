/-
Activated random walk in dimension one: the comparison with the anchors, lines 796-805.

The increase of a response between two ordered inputs is at most the increase on an end interval
of `⌊γ n⌋` sites (`scale:eq:oneside`). The inside input of the end interval at an anchor is
bracketed by testing the two inputs `±⌊10 t D_n⌋`, so the moved box estimate applies there. An
input between two anchors is then compared with the lower and with the upper one.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements
import PairedD1.LimitFamily.IncreaseBound

open MeasureTheory ArwStacks ArwDensity
open scoped ENNReal

namespace ArwHyper

open L3Aux

/-- The choice of `γ`, lines 801-805. -/
lemma StepStmt_gamma (b C1 CA : ℝ) (hb : 0 < b) (hb1 : b < 1) (hC1 : 0 < C1) (hCA : 0 < CA) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 8 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      2 * CA * Real.log (2 / γ) + 12 * γ + 26 * C1 * γ ^ (b / 2) * Real.log (2 / γ)
        ≤ γ ^ (-(b / 2)) := by
  set K : ℝ := 16 * CA / b + 12 + 208 * C1 / b with hK
  have h1 : 0 ≤ 16 * CA / b := by positivity
  have h2 : 0 ≤ 208 * C1 / b := by positivity
  have hK0 : 0 < K := by rw [hK]; linarith only [h1, h2]
  refine ⟨min (1 / 8) ((1 / K) ^ (4 / b)), lt_min (by norm_num) (Real.rpow_pos_of_pos
    (by positivity) _), min_le_left _ _, fun γ hγ hle => ?_⟩
  have hγ8 : γ ≤ 1 / 8 := hle.trans (min_le_left _ _)
  have hγ1 : γ ≤ 1 := by linarith only [hγ8]
  set g : ℝ := γ ^ (b / 4) with hg
  have hg0 : 0 < g := Real.rpow_pos_of_pos hγ _
  have hg1 : g ≤ 1 := Real.rpow_le_one hγ.le hγ1 (by positivity)
  have hKg : K * g ≤ 1 := by
    have h : g ≤ 1 / K := by
      have h' := Real.rpow_le_rpow hγ.le (hle.trans (min_le_right _ _))
        (show 0 ≤ b / 4 by positivity)
      rw [← Real.rpow_mul (by positivity)] at h'
      have e : 4 / b * (b / 4) = 1 := by field_simp
      rwa [e, Real.rpow_one] at h'
    rw [le_div_iff₀ hK0] at h
    linarith only [h]
  have hγg : γ ≤ g := by
    have h := Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (show b / 4 ≤ (1 : ℝ) by linarith only [hb1])
    rwa [Real.rpow_one] at h
  set L : ℝ := Real.log (2 / γ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hγ]; linarith only [hγ1])
  have hLg : L * g ≤ 8 / b := by
    have h := Real.log_le_rpow_div (x := 2 / γ) (by positivity) (show 0 < b / 4 by positivity)
    rw [Real.div_rpow (by norm_num) hγ.le, ← hg, ← hL] at h
    have h2' : (2 : ℝ) ^ (b / 4) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
        (show b / 4 ≤ (1 : ℝ) by linarith only [hb1])
      rwa [Real.rpow_one] at this
    have h3 : (2 : ℝ) ^ (b / 4) / g / (b / 4) ≤ 2 / g / (b / 4) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h2' hg0.le) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right (h.trans h3) hg0.le
    have e : 2 / g / (b / 4) * g = 8 / b := by
      field_simp
      ring
    rwa [e] at h4
  have e2 : γ ^ (b / 2) = g ^ 2 := by
    rw [hg, ← Real.rpow_natCast, ← Real.rpow_mul hγ.le]; congr 1; push_cast; ring
  have e3 : γ ^ (-(b / 2)) = (g ^ 2)⁻¹ := by rw [Real.rpow_neg hγ.le, e2]
  rw [e2, e3, inv_eq_one_div, le_div_iff₀ (by positivity)]
  have t1 : 2 * CA * L * g ^ 2 ≤ 16 * CA / b * g := by
    have h := mul_le_mul_of_nonneg_left hLg (show 0 ≤ 2 * CA * g by positivity)
    have e : 2 * CA * g * (L * g) = 2 * CA * L * g ^ 2 := by ring
    have e' : 2 * CA * g * (8 / b) = 16 * CA / b * g := by ring
    linarith only [h, e, e']
  have t2 : 12 * γ * g ^ 2 ≤ 12 * g := by
    have h : γ * g ^ 2 ≤ g * 1 := mul_le_mul hγg (pow_le_one₀ hg0.le hg1) (by positivity) hg0.le
    linarith only [h]
  have t3 : 26 * C1 * g ^ 2 * L * g ^ 2 ≤ 208 * C1 / b * g := by
    have h := mul_le_mul_of_nonneg_left hLg (show 0 ≤ 26 * C1 * g ^ 3 by positivity)
    have e : 26 * C1 * g ^ 3 * (L * g) = 26 * C1 * g ^ 2 * L * g ^ 2 := by ring
    have e' : 26 * C1 * g ^ 3 * (8 / b) = 208 * C1 / b * g ^ 3 := by ring
    have h' : 208 * C1 / b * g ^ 3 ≤ 208 * C1 / b * g := by
      refine mul_le_mul_of_nonneg_left ?_ h2
      have := pow_le_pow_of_le_one hg0.le hg1 (show 1 ≤ 3 by norm_num)
      rwa [pow_one] at this
    linarith only [h, h', e, e']
  have e : (2 * CA * L + 12 * γ + 26 * C1 * g ^ 2 * L) * g ^ 2
      = 2 * CA * L * g ^ 2 + 12 * γ * g ^ 2 + 26 * C1 * g ^ 2 * L * g ^ 2 := by ring
  have eK : K * g = 16 * CA / b * g + 12 * g + 208 * C1 / b * g := by rw [hK]; ring
  linarith only [e, eK, t1, t2, t3, hKg]

/-- One response at an input between two anchors. `p` is the input on the side of the response,
`q` the other one, `F0` and `F1` the responses at the lower and the upper anchor. -/
lemma StepStmt_between {F F0 F1 p p0 p1 q q0 q1 m k E A W : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hlo : F - F0 ≤ (p - p0) / k + 2 * E) (hhi : F1 - F ≤ (p1 - p) / k + 2 * E)
    (h0 : |F0 - (p0 - q0) / m| ≤ A) (h1 : |F1 - (p1 - q1) / m| ≤ A)
    (hp0 : p0 ≤ p) (hp1 : p ≤ p1) (hq0 : q0 ≤ q) (hq1 : q ≤ q1) (hp : p1 - p0 ≤ W)
    (hq : q1 - q0 ≤ W) : |F - (p - q) / m| ≤ A + W / k + W / m + 2 * E := by
  have a1 : (p - p0) / k ≤ W / k := div_le_div_of_nonneg_right (by linarith only [hp1, hp]) hk.le
  have a2 : (p1 - p) / k ≤ W / k := div_le_div_of_nonneg_right (by linarith only [hp0, hp]) hk.le
  have a3 : (p0 - q0) / m - (p - q) / m ≤ W / m := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [hp0, hq0, hq1, hq]) hm.le
  have a4 : (p - q) / m - (p1 - q1) / m ≤ W / m := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [hp1, hq0, hq1, hq]) hm.le
  have b0 := (abs_le.1 h0).2
  have b1 := (abs_le.1 h1).1
  rw [abs_le]
  constructor
  · linarith only [a2, a4, b1, hhi]
  · linarith only [a1, a3, b0, hlo]

set_option maxHeartbeats 1000000 in
-- one long estimate
theorem StepStmt_holds (𝓜 : Set Model) : StepStmt 𝓜 := by
  intro hsolve hshift hcut hone lam b B hc C1 CA hC1 hCA
  obtain ⟨hlam, hb, hbB, hB⟩ := hc
  obtain ⟨γ0, hγ0, hγ08, hsm⟩ := StepStmt_gamma b C1 CA hb (hbB.trans_lt hB) hC1 hCA
  refine ⟨γ0, hγ0, hγ08, fun γ hγ hγle => ⟨1, fun n Q hn hsc hQ1 hbox θ t ht => ?_⟩⟩
  have hγ8 : γ ≤ 1 / 8 := hγle.trans hγ08
  have hγ1 : γ ≤ 1 := by linarith only [hγ8]
  have hsmall := hsm γ hγ hγle
  -- the lengths
  have hγn : 2 ≤ γ * n := by
    rw [div_le_iff₀ hγ] at hn
    linarith only [hn]
  set r := ⌊γ * n⌋₊ with hrdef
  have hrle : (r : ℝ) ≤ γ * n := Nat.floor_le (by positivity)
  have hrlt : γ * n < r + 1 := Nat.lt_floor_add_one _
  have hr1 : 1 ≤ r := Nat.le_floor (by push_cast; linarith only [hγn])
  have hnR : (16 : ℝ) ≤ n := by
    have : γ * n ≤ 1 / 8 * n := mul_le_mul_of_nonneg_right hγ8 (by positivity)
    linarith only [this, hγn]
  have hn1 : 1 ≤ n := by exact_mod_cast le_trans (show (1 : ℝ) ≤ 16 by norm_num) hnR
  have hrn : r < n := by
    have : (r : ℝ) < n := by
      have : γ * n ≤ 1 / 8 * n := mul_le_mul_of_nonneg_right hγ8 (by positivity)
      linarith only [this, hrle, hnR]
    exact_mod_cast this
  have hQn := hsc.pos n hn1 le_rfl
  have hQr := hsc.pos r hr1 hrn.le
  have hQn1 : 1 ≤ Q n := one_le_Q hsc hb hQ1 hn1 le_rfl
  -- the confidence
  set L : ℝ := Real.log (2 / γ) with hLdef
  have h16 : (16 : ℝ) ≤ 2 / γ := by rw [le_div_iff₀ hγ]; linarith only [hγ8]
  have hlog3 : Real.log 3 ≤ L :=
    Real.log_le_log (by norm_num) ((show (3 : ℝ) ≤ 16 by norm_num).trans h16)
  have hL1 : 1 ≤ L := by
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_three.le
    exact h3.trans hlog3
  set t' : ℝ := t + L with ht'
  have ht'1 : 1 ≤ t' := by rw [ht']; linarith only [ht, hL1]
  have ht0 : 0 < t := by linarith only [ht]
  set H : ℝ := γ ^ (-10 : ℝ) with hHdef
  have hHinv : H = (γ ^ 10)⁻¹ := by
    rw [hHdef, Real.rpow_neg hγ.le, ← Real.rpow_natCast γ 10]; norm_num
  have hH1 : 1 ≤ H := by
    rw [hHinv]
    exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hγ.le hγ1)
  have hH0 : 0 ≤ H := by linarith only [hH1]
  set D : ℝ := ((n : ℝ) + 1) * Q n with hD
  set d : ℝ := ((r : ℝ) + 1) * Q r with hd
  have hD0 : 0 < D := by positivity
  have hd0 : 0 < d := by positivity
  set u : ℤ := ((n - r : ℕ) : ℤ) with hu
  set θ' : ℝ := θ + u * lam.rho with hθ'
  set Cr : ℝ := C1 * γ ^ (-(b / 2)) * (t' + Real.log (2 + H)) * Q r with hCr
  set S1 := bad lam θ r (H * t' * d) Cr with hS1
  set S2 := bad lam θ' r (H * t' * d) Cr with hS2
  have hzero : |(0 : ℝ)| ≤ H * t' * d := by
    rw [abs_zero]
    have : 0 ≤ t' := by linarith only [ht'1]
    positivity
  have p1 : lawLeft lam S1 ≤ ENNReal.ofReal (Real.exp (-t')) := hbox θ t' 0 0 ht'1 hzero hzero
  have p2 : lawLeft lam (trans u ⁻¹' S2) ≤ ENNReal.ofReal (Real.exp (-t')) := by
    have hm : MeasurableSet S2 :=
      measurableSet_bad fun a c => (hshift lam hlam).1 θ' 0 r a c
    rw [((hshift lam hlam).2.1 u).measure_preimage hm.nullMeasurableSet]
    exact hbox θ' t' 0 0 ht'1 hzero hzero
  have hexp : Real.exp (-t') ≤ Real.exp (-t) / 3 := by
    have e : Real.exp (-t') = Real.exp (-t) / (2 / γ) := by
      rw [ht', neg_add, Real.exp_add, Real.exp_neg L, hLdef,
        Real.exp_log (by positivity), div_eq_mul_inv (Real.exp (-t))]
    rw [e]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num)
      ((show (3 : ℝ) ≤ 16 by norm_num).trans h16)
  refine le_trans (measure_mono_ae
    (t := anchorBad lam Q n γ CA θ t ∪ (S1 ∪ trans u ⁻¹' S2)) ?_) ?_
  swap
  · refine le_trans (measure_union_le _ _) (add_le_add le_rfl ?_)
    refine le_trans (measure_union_le _ _) (le_trans (add_le_add p1 p2) ?_)
    have he : 0 ≤ Real.exp (-t') := (Real.exp_pos _).le
    rw [← ENNReal.ofReal_add he he]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hexp])
  filter_upwards [hsolve lam hlam, hcut lam hlam, hone lam hlam] with ω hs hcutω honeω
  intro (hE : ∃ a c : ℤ, _)
  show ω ∈ anchorBad lam Q n γ CA θ t ∪ (S1 ∪ trans u ⁻¹' S2)
  by_contra hcon
  simp only [Set.mem_union, not_or, Set.mem_preimage] at hcon
  obtain ⟨nA, n1, n2⟩ := hcon
  unfold anchorBad at nA
  simp only [Set.mem_ofPred_eq, not_not, bigD] at nA
  obtain ⟨a, c, ha, hcc, hlt⟩ := hE
  simp only [bigD] at ha hcc
  rw [← hD] at ha hcc nA
  refine absurd hlt (not_lt.2 ?_)
  obtain ⟨a0, c0, a1, c1, haa0, haa1, hcc0, hcc1, hwa, hwc, ha0, hc0, ha1, hc1, hres0, hres1⟩ :=
    nA a c ha hcc
  -- the scales of the end interval
  have hratio := hsc.ratio r n hr1 hrn.le le_rfl
  have hrnγ : (r : ℝ) / n ≤ γ := by
    rw [div_le_iff₀ (by linarith only [hnR])]; exact hrle
  have hQrγ : Q r ≤ γ ^ b * Q n := by
    have h := hratio.2.trans (Real.rpow_le_rpow (by positivity) hrnγ hb.le)
    rwa [div_le_iff₀ hQn] at h
  have hQrlow : γ / 2 * Q n ≤ Q r := by
    have h2 : γ / 2 ≤ (r : ℝ) / n := by
      rw [le_div_iff₀ (by linarith only [hnR])]
      linarith only [hrlt, hγn]
    have h3 : γ / 2 ≤ ((r : ℝ) / n) ^ B := by
      have h4 : ((r : ℝ) / n) ^ (1 : ℝ) ≤ ((r : ℝ) / n) ^ B :=
        Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le (by linarith only [hγ]) h2)
          (hrnγ.trans hγ1) hB.le
      rw [Real.rpow_one] at h4
      exact h2.trans h4
    have h5 := h3.trans hratio.1
    rwa [le_div_iff₀ hQn] at h5
  have hdlow : γ ^ 2 / 4 * D ≤ d := by
    have h1 : γ / 2 * ((n : ℝ) + 1) ≤ (r : ℝ) + 1 := by
      have : γ * 1 ≤ γ * n := mul_le_mul_of_nonneg_left (by linarith only [hnR]) hγ.le
      linarith only [this, hrlt]
    have h := mul_le_mul h1 hQrlow (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) h
    rw [hD]; ring
  have hHd : 10 * D ≤ H * d := by
    have h := mul_le_mul_of_nonneg_left hdlow hH0
    refine le_trans ?_ h
    have e : H * (γ ^ 2 / 4 * D) = (γ ^ 8)⁻¹ / 4 * D := by
      rw [hHinv]; field_simp
    rw [e]
    have h8 : (40 : ℝ) ≤ (γ ^ 8)⁻¹ := by
      rw [← inv_pow]
      have h' : (8 : ℝ) ≤ γ⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hγ]; rwa [inv_eq_one_div]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h' 8)
    exact mul_le_mul_of_nonneg_right (by linarith only [h8]) hD0.le
  have hHtd : 10 * t * D ≤ H * t' * d := by
    have h1 := mul_le_mul_of_nonneg_left hHd ht0.le
    have h2 : t * (H * d) ≤ t' * (H * d) :=
      mul_le_mul_of_nonneg_right (by rw [ht']; linarith only [hL1]) (by positivity)
    have e1 : t * (10 * D) = 10 * t * D := by ring
    have e2 : t' * (H * d) = H * t' * d := by ring
    linarith only [h1, h2, e1, e2]
  -- the thresholds
  set EA : ℝ := CA * (t + L) * Q n with hEA
  have hlogH : Real.log (2 + H) ≤ 11 * L := by
    have h1 : 2 + H ≤ 3 * H := by linarith only [hH1]
    have h2 := Real.log_le_log (by linarith only [hH0]) h1
    have h3 : Real.log (3 * H) = Real.log 3 + 10 * Real.log (1 / γ) := by
      rw [Real.log_mul (by norm_num) (by linarith only [hH1]), hHinv, Real.log_inv, Real.log_pow,
        one_div, Real.log_inv]
      push_cast; ring
    have h4 : Real.log (1 / γ) ≤ L :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right one_le_two hγ.le)
    linarith only [h2, h3, h4, hlog3]
  have hlogH0 : 0 ≤ Real.log (2 + H) := Real.log_nonneg (by linarith only [hH0])
  have htL : t + L ≤ 2 * (t * L) := by
    have h1 : t * 1 ≤ t * L := mul_le_mul_of_nonneg_left hL1 ht0.le
    have h2 : 1 * L ≤ t * L := mul_le_mul_of_nonneg_right ht (by linarith only [hL1])
    linarith only [h1, h2]
  have hγb : γ ^ (-(b / 2)) * γ ^ b = γ ^ (b / 2) := by
    rw [← Real.rpow_add hγ]; congr 1; ring
  have hCrle : Cr ≤ 13 * C1 * γ ^ (b / 2) * (t * L) * Q n := by
    have h1 : t' + Real.log (2 + H) ≤ 13 * (t * L) := by
      have h1 : t * 1 ≤ t * L := mul_le_mul_of_nonneg_left hL1 ht0.le
      have h2 : 1 * L ≤ t * L := mul_le_mul_of_nonneg_right ht (by linarith only [hL1])
      rw [ht']; linarith only [hlogH, h1, h2]
    have h0 : 0 ≤ C1 * γ ^ (-(b / 2)) :=
      mul_nonneg hC1.le (Real.rpow_nonneg hγ.le _)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 h0) hQrγ hQr.le
      (mul_nonneg h0 (by
        have : 0 ≤ t * L := mul_nonneg ht0.le (by linarith only [hL1])
        linarith only [this]))
    refine h2.trans (le_of_eq ?_)
    rw [← hγb]; ring
  have hCr0 : 0 ≤ Cr :=
    mul_nonneg (mul_nonneg (mul_nonneg hC1.le (Real.rpow_nonneg hγ.le _))
      (by linarith only [ht'1, hlogH0])) hQr.le
  have hmain : EA + 12 * γ * t * Q n + 2 * Cr ≤ γ ^ (-(b / 2)) * t * Q n := by
    have h1 : EA ≤ CA * (2 * (t * L)) * Q n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htL hCA.le) hQn.le
    have h3 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ t * Q n by positivity)
    have e : (2 * CA * L + 12 * γ + 26 * C1 * γ ^ (b / 2) * L) * (t * Q n)
        = CA * (2 * (t * L)) * Q n + 12 * γ * t * Q n
          + 2 * (13 * C1 * γ ^ (b / 2) * (t * L) * Q n) := by ring
    have e' : γ ^ (-(b / 2)) * (t * Q n) = γ ^ (-(b / 2)) * t * Q n := by ring
    linarith only [h1, hCrle, h3, e, e']
  -- the test inputs
  have htQ : 1 ≤ t * Q n := by
    have := mul_le_mul ht hQn1 zero_le_one ht0.le
    rwa [one_mul] at this
  set N : ℤ := ⌊10 * t * D⌋ with hN
  have hNle : (N : ℝ) ≤ 10 * t * D := Int.floor_le _
  have hNgt : 10 * t * D - 1 < N := Int.sub_one_lt_floor _
  have hN0 : (0 : ℝ) ≤ N := by exact_mod_cast Int.floor_nonneg.2 (by positivity)
  have hNbox : |(N : ℝ)| ≤ H * t' * d := by
    rw [abs_of_nonneg hN0]; exact hNle.trans hHtd
  have hNbox' : |((-N : ℤ) : ℝ)| ≤ H * t' * d := by
    push_cast; rwa [abs_neg]
  have h3box : ∀ x : ℤ, |(x : ℝ)| ≤ 3 * t * D → |(x : ℝ)| ≤ H * t' * d := fun x hx => by
    have h0 : 0 ≤ t * D := by positivity
    have e3 : 3 * t * D = 3 * (t * D) := by ring
    have e10 : 10 * t * D = 10 * (t * D) := by ring
    linarith only [hx, hHtd, h0, e3, e10]
  have hU1 := of_not_bad n1 (le_refl Cr)
  have hU2 := of_not_bad n2 (le_refl Cr)
  have hU3 : ∀ x y : ℤ, |(x : ℝ)| ≤ H * t' * d → |(y : ℝ)| ≤ H * t' * d →
      |(resp lam θ ω (0 + u) r x y).1 - ((x : ℝ) - y) / (r + 1)| ≤ Cr ∧
        |(resp lam θ ω (0 + u) r x y).2 - ((y : ℝ) - x) / (r + 1)| ≤ Cr := by
    intro x y hx hy
    rw [zero_add, (hshift lam hlam).2.2 θ ω u r x y]
    exact hU2 x y hx hy
  have hr0 : (0 : ℝ) < r + 1 := by positivity
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hkey : 6 * t * Q n + EA + Cr < ((N : ℝ) - 3 * t * D) / (r + 1) := by
    rw [lt_div_iff₀ hr0]
    have hγinv : γ ^ (-(b / 2)) ≤ γ⁻¹ := by
      have h := Real.rpow_le_rpow_of_exponent_ge hγ hγ1
        (show (-1 : ℝ) ≤ -(b / 2) by linarith only [hbB, hB])
      rwa [Real.rpow_neg_one] at h
    have htQ0 : 0 ≤ t * Q n := by positivity
    have h1 : 6 * t * Q n + EA + Cr ≤ (6 + γ⁻¹) * (t * Q n) := by
      have h2 := mul_le_mul_of_nonneg_right hγinv htQ0
      have h3 : 0 ≤ 12 * γ * t * Q n := by positivity
      have e : (6 + γ⁻¹) * (t * Q n) = 6 * t * Q n + γ⁻¹ * (t * Q n) := by ring
      have e' : γ ^ (-(b / 2)) * (t * Q n) = γ ^ (-(b / 2)) * t * Q n := by ring
      linarith only [hmain, hCr0, h2, h3, e, e']
    have h4 : (r : ℝ) + 1 ≤ 2 * γ * (n + 1) := by
      have : γ * n ≤ γ * (n + 1) := mul_le_mul_of_nonneg_left (by linarith only []) hγ.le
      linarith only [this, hrle, hγn]
    have h5 := mul_le_mul h1 h4 hr0.le
      (mul_nonneg (add_nonneg (by norm_num) (inv_nonneg.2 hγ.le)) htQ0)
    have e : (6 + γ⁻¹) * (t * Q n) * (2 * γ * (n + 1)) = (12 * γ + 2) * (t * D) := by
      rw [hD]; field_simp; ring
    have h6 : (12 * γ + 2) * (t * D) ≤ 7 / 2 * (t * D) :=
      mul_le_mul_of_nonneg_right (by linarith only [hγ8]) (by positivity)
    have h7 : 1 ≤ t * D := by
      have h8 : 1 * (t * Q n) ≤ ((n : ℝ) + 1) * (t * Q n) :=
        mul_le_mul_of_nonneg_right (by linarith only [hnR]) htQ0
      have e8 : ((n : ℝ) + 1) * (t * Q n) = t * D := by rw [hD]; ring
      linarith only [h8, e8, htQ]
    have e10 : 10 * t * D = 10 * (t * D) := by ring
    have e3 : 3 * t * D = 3 * (t * D) := by ring
    linarith only [h5, e, h6, h7, hNgt, e10, e3]
  -- the response of the whole interval at an anchor
  have hwhole : ∀ x y : ℤ, |(x : ℝ)| ≤ 3 * t * D → |(y : ℝ)| ≤ 3 * t * D →
      resAt lam θ ω 0 n x y ≤ CA * (t + Real.log (2 / γ)) * Q n →
      (|(resp lam θ ω 0 n x y).1 - ((x : ℝ) - y) / (n + 1)| ≤ EA ∧
        |(resp lam θ ω 0 n x y).2 - ((y : ℝ) - x) / (n + 1)| ≤ EA) ∧
      |(resp lam θ ω 0 n x y).1| ≤ 6 * t * Q n + EA ∧
        |(resp lam θ ω 0 n x y).2| ≤ 6 * t * Q n + EA := by
    intro x y hx hy hres
    rw [← hLdef, ← hEA] at hres
    have h12 := max_le_iff.1 hres
    have haux : ∀ v w : ℝ, |v| ≤ 3 * t * D → |w| ≤ 3 * t * D →
        |(v - w) / (n + 1)| ≤ 6 * t * Q n := by
      intro v w hv hw
      rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
      refine (abs_sub _ _).trans ((add_le_add hv hw).trans (le_of_eq ?_))
      rw [hD]; ring
    have tri : ∀ w z : ℝ, |w - z| ≤ EA → |z| ≤ 6 * t * Q n → |w| ≤ 6 * t * Q n + EA := by
      intro w z h h'
      have := abs_sub_abs_le_abs_sub w z
      linarith only [this, h, h']
    exact ⟨h12, tri _ _ h12.1 (haux _ _ hx hy), tri _ _ h12.2 (haux _ _ hy hx)⟩
  -- the inside inputs at an anchor lie in the box of the end interval
  have hsin : ∀ x y : ℤ, |(x : ℝ)| ≤ 3 * t * D → |(y : ℝ)| ≤ 3 * t * D →
      resAt lam θ ω 0 n x y ≤ CA * (t + Real.log (2 / γ)) * Q n →
      |((cutInt lam θ ω 0 r n x y).1 : ℝ)| ≤ H * t' * d := by
    intro x y hx hy hres
    have hw := (hwhole x y hx hy hres).2.1
    obtain ⟨_, _, _, hresp⟩ := hcutω θ 0 r n hr1 hrn x y
    have hsN : |((cutInt lam θ ω 0 r n x y).1 : ℝ)| ≤ N := by
      refine inside (f := fun v => (resp lam θ ω 0 r x v).1) ((hs θ 0 r).2.1 x)
        (a := (x : ℝ)) (LD := 3 * t * D) (E := Cr) (w := (resp lam θ ω 0 n x y).1) hr0 ?_ hx
        (hU1 x N (h3box x hx) hNbox).1 (hU1 x (-N) (h3box x hx) hNbox').1 ?_
      · rw [hresp]
      · linarith only [hw, hkey]
    exact hsN.trans (hNle.trans hHtd)
  have hwin : ∀ x y : ℤ, |(x : ℝ)| ≤ 3 * t * D → |(y : ℝ)| ≤ 3 * t * D →
      resAt lam θ ω 0 n x y ≤ CA * (t + Real.log (2 / γ)) * Q n →
      |(((cutInt lam θ ω 0 (n - r) n x y).1 - (cutInt lam θ ω 0 (n - r) n x y).2 : ℤ) : ℝ)|
        ≤ H * t' * d := by
    intro x y hx hy hres
    have hw := (hwhole x y hx hy hres).2.2
    set w := (cutInt lam θ ω 0 (n - r) n x y).1 - (cutInt lam θ ω 0 (n - r) n x y).2 with hwdef
    have h1m : 0 < n - r := by omega
    have h2m : n - r < n := by omega
    have hmk : n - (n - r) = r := Nat.sub_sub_self hrn.le
    obtain ⟨_, _, _, hresp⟩ := hcutω θ 0 (n - r) n h1m h2m x y
    have hwN : |(w : ℝ)| ≤ N := by
      have hval : (resp lam θ ω (0 + u) r w y).2 = (resp lam θ ω 0 n x y).2 := by
        rw [hresp, hwdef, hu]
        simp only [hmk]
      have hanti : Antitone fun v : ℤ => (resp lam θ ω (0 + u) r v y).2 :=
        (hs θ (0 + u) r).2.2.1 y
      refine inside (f := fun v => (resp lam θ ω (0 + u) r v y).2) hanti
        (a := (y : ℝ)) (LD := 3 * t * D) (E := Cr) (w := (resp lam θ ω 0 n x y).2) hr0 hval hy
        (hU3 N y hNbox (h3box y hy)).2 (hU3 (-N) y hNbox' (h3box y hy)).2 ?_
      linarith only [hw, hkey]
    exact hwN.trans (hNle.trans hHtd)
  -- the inputs `a`, `c` and the anchors
  have hzW : ∀ x : ℤ, |(x : ℝ)| ≤ t * D → |(x : ℝ)| ≤ H * t' * d := fun x hx => by
    refine h3box x (hx.trans ?_)
    have h0 : 0 ≤ t * D := by positivity
    have e3 : 3 * t * D = 3 * (t * D) := by ring
    linarith only [h0, e3]
  set W : ℝ := 4 * γ ^ 2 * t * D with hW
  have hW0 : 0 ≤ W := by positivity
  have hWr : W / (r + 1) ≤ 8 * γ * t * Q n := by
    rw [div_le_iff₀ hr0]
    have h1 : γ * ((n : ℝ) + 1) ≤ 2 * ((r : ℝ) + 1) := by
      have : γ * ((n : ℝ) + 1) ≤ γ * (2 * n) :=
        mul_le_mul_of_nonneg_left (by linarith only [hnR]) hγ.le
      linarith only [this, hrlt]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * γ * t * Q n by positivity)
    have e1 : 4 * γ * t * Q n * (γ * ((n : ℝ) + 1)) = W := by rw [hW, hD]; ring
    have e2 : 4 * γ * t * Q n * (2 * ((r : ℝ) + 1)) = 8 * γ * t * Q n * ((r : ℝ) + 1) := by ring
    linarith only [h2, e1, e2]
  have hWn : W / (n + 1) ≤ 4 * γ * t * Q n := by
    have e : W / (n + 1) = 4 * γ ^ 2 * t * Q n := by
      rw [hW, hD]; field_simp
    rw [e]
    have h1 : γ ^ 2 ≤ γ := by
      have := mul_le_mul_of_nonneg_left hγ1 hγ.le
      rwa [mul_one, ← sq] at this
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by norm_num)) ht0.le) hQn.le
  have haR0 : (a0 : ℝ) ≤ a := by exact_mod_cast haa0
  have haR1 : (a : ℝ) ≤ a1 := by exact_mod_cast haa1
  have hcR0 : (c0 : ℝ) ≤ c := by exact_mod_cast hcc0
  have hcR1 : (c : ℝ) ≤ c1 := by exact_mod_cast hcc1
  have hw0 := (hwhole a0 c0 ha0 hc0 hres0).1
  have hw1 := (hwhole a1 c1 ha1 hc1 hres1).1
  have hfin : EA + W / (r + 1) + W / (n + 1) + 2 * Cr ≤ γ ^ (-(b / 2)) * t * Q n := by
    have e : 12 * γ * t * Q n = 8 * γ * t * Q n + 4 * γ * t * Q n := by ring
    linarith only [hmain, hWr, hWn, e]
  -- the left response
  have hF : |(resp lam θ ω 0 n a c).1 - ((a : ℝ) - c) / (n + 1)|
      ≤ EA + W / (r + 1) + W / (n + 1) + 2 * Cr := by
    refine StepStmt_between hn0 hr0 ?_ ?_ hw0.1 hw1.1 haR0 haR1 hcR0 hcR1 hwa hwc
    · set s := (cutInt lam θ ω 0 r n a0 c0).1 with hsdef
      have hsbox : |(s : ℝ)| ≤ H * t' * d := hsin a0 c0 ha0 hc0 hres0
      have h := (honeω θ 0 r n hr1 hrn a0 c0 a c haa0 hcc0).2.1 s (by simp [hsdef])
      have h1 := (abs_le.1 (hU1 a s (hzW a ha) hsbox).1).2
      have h2 := (abs_le.1 (hU1 a0 s (h3box a0 ha0) hsbox).1).1
      have e : ((a : ℝ) - s) / (r + 1) - ((a0 : ℝ) - s) / (r + 1) = ((a : ℝ) - a0) / (r + 1) := by
        ring
      linarith only [h, h1, h2, e]
    · set s := (cutInt lam θ ω 0 r n a1 c1).1 with hsdef
      have hsbox : |(s : ℝ)| ≤ H * t' * d := hsin a1 c1 ha1 hc1 hres1
      have h := (honeω θ 0 r n hr1 hrn a c a1 c1 haa1 hcc1).2.1 s (by simp [hsdef])
      have h1 := (abs_le.1 (hU1 a1 s (h3box a1 ha1) hsbox).1).2
      have h2 := (abs_le.1 (hU1 a s (hzW a ha) hsbox).1).1
      have e : ((a1 : ℝ) - s) / (r + 1) - ((a : ℝ) - s) / (r + 1) = ((a1 : ℝ) - a) / (r + 1) := by
        ring
      linarith only [h, h1, h2, e]
  -- the right response
  have hG : |(resp lam θ ω 0 n a c).2 - ((c : ℝ) - a) / (n + 1)|
      ≤ EA + W / (r + 1) + W / (n + 1) + 2 * Cr := by
    refine StepStmt_between hn0 hr0 ?_ ?_ hw0.2 hw1.2 hcR0 hcR1 haR0 haR1 hwc hwa
    · set w := (cutInt lam θ ω 0 (n - r) n a0 c0).1 - (cutInt lam θ ω 0 (n - r) n a0 c0).2
        with hwdef
      have hwbox : |(w : ℝ)| ≤ H * t' * d := hwin a0 c0 ha0 hc0 hres0
      have h := (honeω θ 0 r n hr1 hrn a0 c0 a c haa0 hcc0).2.2 w (by simp [hwdef])
      rw [← hu] at h
      have h1 := (abs_le.1 (hU3 w c hwbox (hzW c hcc)).2).2
      have h2 := (abs_le.1 (hU3 w c0 hwbox (h3box c0 hc0)).2).1
      have e : ((c : ℝ) - w) / (r + 1) - ((c0 : ℝ) - w) / (r + 1) = ((c : ℝ) - c0) / (r + 1) := by
        ring
      linarith only [h, h1, h2, e]
    · set w := (cutInt lam θ ω 0 (n - r) n a1 c1).1 - (cutInt lam θ ω 0 (n - r) n a1 c1).2
        with hwdef
      have hwbox : |(w : ℝ)| ≤ H * t' * d := hwin a1 c1 ha1 hc1 hres1
      have h := (honeω θ 0 r n hr1 hrn a c a1 c1 haa1 hcc1).2.2 w (by simp [hwdef])
      rw [← hu] at h
      have h1 := (abs_le.1 (hU3 w c1 hwbox (h3box c1 hc1)).2).2
      have h2 := (abs_le.1 (hU3 w c hwbox (hzW c hcc)).2).1
      have e : ((c1 : ℝ) - w) / (r + 1) - ((c : ℝ) - w) / (r + 1) = ((c1 : ℝ) - c) / (r + 1) := by
        ring
      linarith only [h, h1, h2, e]
  exact max_le (hF.trans hfin) (hG.trans hfin)

end ArwHyper

#print axioms ArwHyper.StepStmt_holds
