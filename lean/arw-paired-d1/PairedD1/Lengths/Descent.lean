/-
`lengths:le:descent`, lines 1264 to 1265: a rational length near the contact, the splitting
inequality at it, and the two ratio bounds.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Lengths.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Lengths

/-- A base in `(0, 1]` is at most its `11/20` power. -/
theorem DescentPiece_self_le_rpow {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    x ≤ x ^ (11 / 20 : ℝ) := by
  have h := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show (11 / 20 : ℝ) ≤ 1 by norm_num)
  rwa [Real.rpow_one] at h

/-- The analytic part: from a unit function, a length with a fluctuating response near every
contact length and the splitting inequality. -/
theorem DescentPiece_analytic {dz q : ℝ → ℝ} (hU : UnitFn dz q)
    (hdz : ContinuousOn dz (Ioi 0)) (V : ℚ → Prop) {C cs : ℝ} (hC : 1 ≤ C) (hcs : 0 < cs)
    (hN : ∀ s : ℚ, 0 < s → q s / 2 ≤ dz s →
      ∃ r : ℚ, (s : ℝ) / C ≤ r ∧ (r : ℝ) ≤ C * s ∧ V r)
    (hS : ∀ l : ℚ, 0 < l → V l → ∀ K : ℕ, 2 ≤ K →
      cs * q l / (Real.sqrt K * Real.log (2 + K)) ≤ q (l / K : ℚ)) :
    Descent dz q := by
  have hC0 : (0 : ℝ) < C := lt_of_lt_of_le one_pos hC
  have h2C : (1 : ℝ) ≤ 2 * C := by linarith
  have hlog2C : 0 ≤ Real.log (2 * C) := Real.log_nonneg h2C
  set c₁ : ℝ := cs / (4 * C * Real.sqrt (2 * C) * (Real.log (2 * C) + 1)) with hc₁
  set c₂ : ℝ := 1 / (4 * C) with hc₂
  have hsq : 0 < Real.sqrt (2 * C) := Real.sqrt_pos.2 (by linarith)
  have hc₁0 : 0 < c₁ := by
    rw [hc₁]
    exact div_pos hcs (mul_pos (mul_pos (by linarith) hsq) (by linarith))
  have hc₂0 : 0 < c₂ := by rw [hc₂]; exact div_pos one_pos (by linarith)
  refine ⟨min c₁ c₂, lt_min hc₁0 hc₂0, fun s hs hcont r hr hrs => ?_⟩
  -- a rational length near the contact
  have hqs : 0 < q s := hU.pos s hs
  have hev : ∀ᶠ x in 𝓝 s, q x / 2 < dz x ∧ x ∈ Ioo (s / 2) (2 * s) := by
    have h1 : ContinuousAt dz s := hdz.continuousAt (Ioi_mem_nhds hs)
    have h2 : ContinuousAt q s := hU.cont.continuousAt (Ioi_mem_nhds hs)
    have h3 : ContinuousAt (fun x => dz x - q x / 2) s := h1.sub (h2.div_const 2)
    have h4 : (0 : ℝ) < dz s - q s / 2 := by rw [hcont]; linarith
    have h5 := h3.eventually (lt_mem_nhds h4)
    have h6 : Ioo (s / 2) (2 * s) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [h5, h6] with x hx hx'
    exact ⟨by linarith, hx'⟩
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  obtain ⟨s', has', hs'b⟩ := exists_rat_btwn (hab.1.trans hab.2)
  obtain ⟨hs'c, hs'1, hs'2⟩ := hsub ⟨has', hs'b⟩
  have hs'0 : (0 : ℝ) < s' := by linarith
  obtain ⟨l, hl1, hl2, hV⟩ := hN s' (by exact_mod_cast hs'0) hs'c.le
  have hlo : s / (2 * C) ≤ l := by
    refine le_trans ?_ hl1
    rw [div_le_div_iff₀ (by linarith) hC0]
    have := mul_le_mul_of_nonneg_right hs'1.le hC0.le
    linarith
  have hhi : (l : ℝ) ≤ 2 * C * s := by
    refine hl2.trans ?_
    have := mul_le_mul_of_nonneg_left hs'2.le hC0.le
    linarith
  have hl0 : (0 : ℝ) < l := lt_of_lt_of_le (div_pos hs (by linarith)) hlo
  have hlQ : 0 < l := by exact_mod_cast hl0
  have hx1 : (1 : ℝ) ≤ s / r := (one_le_div hr).2 hrs
  have hlog3 : 1 ≤ Real.log (2 + s / r) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hrs1 : r / s ≤ 1 := (div_le_one hs).2 hrs
  have hrs0 : 0 < r / s := div_pos hr hs
  have hsqr : Real.sqrt (r / s) ≤ 1 := Real.sqrt_le_one.2 hrs1
  by_cases hcase : r ≤ l / 2
  · -- split into `K` parts
    set K : ℕ := ⌊(l : ℝ) / r⌋₊ with hK
    have hlr : (2 : ℝ) ≤ l / r := by
      rw [le_div_iff₀ hr]
      linarith
    have hK2 : 2 ≤ K := Nat.le_floor (by exact_mod_cast hlr)
    have hKle : (K : ℝ) ≤ l / r := Nat.floor_le (div_nonneg hl0.le hr.le)
    have hKlt : (l : ℝ) / r < K + 1 := Nat.lt_floor_add_one _
    have hK0 : (0 : ℝ) < K := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
      linarith
    have hcast : (((l / K : ℚ)) : ℝ) = l / K := by push_cast; ring
    have hrK : r ≤ (l : ℝ) / K := by
      rw [le_div_iff₀ hK0]
      have := (le_div_iff₀ hr).1 hKle
      linarith
    have hK2r : (l : ℝ) / K ≤ 2 * r := by
      rw [div_le_iff₀ hK0]
      have h1 := (div_lt_iff₀ hr).1 hKlt
      have h2 : (1 : ℝ) * r ≤ (K / 2) * r := by
        refine mul_le_mul_of_nonneg_right ?_ hr.le
        have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
        linarith
      nlinarith
    have hsplit := hS l hlQ hV K hK2
    rw [hcast] at hsplit
    have hlK0 : (0 : ℝ) < l / K := div_pos hl0 hK0
    have hqlK : 0 < q (l / K) := hU.pos _ hlK0
    have hqr : q (l / K) / 2 ≤ q r := by
      have h1 := (hU.ratio r (l / K) hr hrK).1
      have h2 : (1 / 2 : ℝ) ≤ (r / (l / K)) ^ (11 / 20 : ℝ) := by
        have h3 : (1 / 2 : ℝ) ≤ r / (l / K) := by
          rw [le_div_iff₀ hlK0]
          linarith
        have h4 : r / (l / K) ≤ 1 := (div_le_one hlK0).2 hrK
        exact h3.trans (DescentPiece_self_le_rpow (lt_of_lt_of_le (by norm_num) h3) h4)
      have h5 := (le_div_iff₀ hqlK).1 (h2.trans h1)
      linarith
    have hql : q s / (2 * C) ≤ q l := by
      have hql0 : 0 < q l := hU.pos _ hl0
      rcases le_total (l : ℝ) s with h | h
      · have h1 := (hU.ratio l s hl0 h).1
        have h2 : 1 / (2 * C) ≤ (l : ℝ) / s := by
          rw [div_le_div_iff₀ (by linarith) hs]
          have := (div_le_iff₀ (show (0 : ℝ) < 2 * C by linarith)).1 hlo
          linarith
        have h3 := h2.trans (DescentPiece_self_le_rpow (div_pos hl0 hs) ((div_le_one hs).2 h))
        have h4 := (le_div_iff₀ hqs).1 (h3.trans h1)
        calc q s / (2 * C) = 1 / (2 * C) * q s := by ring
          _ ≤ q l := h4
      · have h1 := (hU.ratio s l hs h).2
        have h2 : (s / l) ^ (9 / 20 : ℝ) ≤ 1 :=
          Real.rpow_le_one (div_nonneg hs.le hl0.le) ((div_le_one hl0).2 h) (by norm_num)
        have h3 := (div_le_one hql0).1 (h1.trans h2)
        exact (div_le_self hqs.le h2C).trans h3
    have hKC : (K : ℝ) ≤ 2 * C * (s / r) := by
      refine hKle.trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hhi hr.le
    have hsqK : Real.sqrt K ≤ Real.sqrt (2 * C) * Real.sqrt (s / r) := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt hKC
    have hlogK : Real.log (2 + K) ≤ (Real.log (2 * C) + 1) * Real.log (2 + s / r) := by
      have h1 : (2 : ℝ) + K ≤ 2 * C * (2 + s / r) := by
        have : 2 * C * (2 + s / r) = 4 * C + 2 * C * (s / r) := by ring
        linarith
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_mul (by linarith) (by linarith)] at h2
      have h3 := mul_le_mul_of_nonneg_left hlog3 hlog2C
      rw [mul_one] at h3
      linarith
    have hlogK0 : 0 < Real.log (2 + K) := Real.log_pos (by linarith)
    have hsqK0 : 0 < Real.sqrt K := Real.sqrt_pos.2 hK0
    have hsqx : 0 < Real.sqrt (s / r) := Real.sqrt_pos.2 (by linarith)
    have hinv : Real.sqrt (r / s) = (Real.sqrt (s / r))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    set X : ℝ := Real.sqrt (s / r) with hX
    set Y : ℝ := Real.log (2 + s / r) with hY
    set Z : ℝ := Real.log (2 * C) + 1 with hZ
    set W : ℝ := Real.sqrt (2 * C) with hW
    have hZ0 : 0 < Z := by linarith
    have hY0 : 0 < Y := lt_of_lt_of_le one_pos hlog3
    have hden : Real.sqrt K * Real.log (2 + K) ≤ (W * X) * (Z * Y) :=
      mul_le_mul hsqK hlogK hlogK0.le (mul_nonneg hsq.le hsqx.le)
    have hmain : cs * (q s / (2 * C)) / ((W * X) * (Z * Y))
        ≤ cs * q l / (Real.sqrt K * Real.log (2 + K)) :=
      div_le_div₀ (mul_nonneg hcs.le (hU.pos _ hl0).le)
        (mul_le_mul_of_nonneg_left hql hcs.le) (mul_pos hsqK0 hlogK0) hden
    have heq : c₁ * q s * Real.sqrt (r / s) / Y
        = (cs * (q s / (2 * C)) / ((W * X) * (Z * Y))) / 2 := by
      rw [hinv, hc₁]
      field_simp
      ring
    have hle : min c₁ c₂ * q s * Real.sqrt (r / s) / Y ≤ c₁ * q s * Real.sqrt (r / s) / Y :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hqs.le) (Real.sqrt_nonneg _)) hY0.le
    refine hle.trans ?_
    rw [heq]
    linarith
  · -- the ratio bounds alone
    have hcase' : (l : ℝ) / 2 < r := not_le.1 hcase
    have h4C : 1 / (4 * C) ≤ r / s := by
      rw [div_le_div_iff₀ (by linarith) hs]
      have h1 := (div_le_iff₀ (show (0 : ℝ) < 2 * C by linarith)).1 hlo
      have h2 := mul_lt_mul_of_pos_right hcase' (show (0 : ℝ) < 4 * C by linarith)
      nlinarith
    have h1 := (hU.ratio r s hr hrs).1
    have h2 := h4C.trans (DescentPiece_self_le_rpow hrs0 hrs1)
    have h3 := (le_div_iff₀ hqs).1 (h2.trans h1)
    have h5 : min c₁ c₂ * q s * Real.sqrt (r / s) ≤ c₂ * q s := by
      have h6 := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hqs.le
      calc min c₁ c₂ * q s * Real.sqrt (r / s) ≤ c₂ * q s * 1 :=
            mul_le_mul h6 hsqr (Real.sqrt_nonneg _) (mul_nonneg hc₂0.le hqs.le)
        _ = c₂ * q s := mul_one _
    have h7 : min c₁ c₂ * q s * Real.sqrt (r / s) / Real.log (2 + s / r)
        ≤ min c₁ c₂ * q s * Real.sqrt (r / s) :=
      div_le_self (mul_nonneg (mul_nonneg (le_min hc₁0.le hc₂0.le) hqs.le)
        (Real.sqrt_nonneg _)) hlog3
    exact h7.trans (h5.trans h3)

theorem DescentPiece_holds (𝓜 : Set Model) : DescentPiece 𝓜 := by
  intro hU hN hS lam ε S hrec φ hφ Ω _ P _ F G R hlim dz hdz
  have hq := hU dz hdz.cont hdz.nonneg hdz.one hdz.le_sqrt
  obtain ⟨C, c, hC, hc, hN'⟩ := hN lam ε S hrec φ hφ Ω P F G R hlim dz hdz
  obtain ⟨cs, hcs, hS'⟩ := hS lam ε S hrec φ hφ Ω P F G R hlim dz hdz c hc
  exact DescentPiece_analytic hq hdz.cont (fun r => VarAt P F G (qOf dz) c r) hC hcs
    (fun s hs h => (hN' s hs h).2) hS'

end ArwHyper.Lengths
