/-
`S1f`: the numbers. With `L = log (2 N)` and `N` at most a multiple of `r^(d+2)` one has
`L = o(r)`, so every error is small for large `r`.
-/
import ArwStacks.S1

open Filter
open scoped Topology

open ArwMonotonicity ArwDensity

namespace ArwStacks

/-- `S1f`. -/
theorem S1f_holds : S1f := by
  intro d K0 C C0 c2 ε τ hd hK0 hC hC0 hε hτ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK1 : (1 : ℝ) ≤ K0 := by exact_mod_cast hK0
  set a : ℝ := (C0 + 1) * (2 * d + 5) with ha
  set c : ℝ := max c2 0 with hc
  set b : ℝ := Real.sqrt (c * a) with hb
  set e : ℝ := min ε 1 with he
  set q : ℝ := (C0 + 1) * (d + |Real.log τ|) with hq
  have ha0 : 0 < a := by positivity
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have he0 : 0 < e := lt_min hε one_pos
  have hq0 : 0 < q := by
    have := abs_nonneg (Real.log τ)
    exact mul_pos (by linarith) (by linarith)
  set η : ℝ := min 1 (min (e / (C * (b + a) + 1)) (ε / (q + 1))) with hη
  have hη0 : 0 < η := by
    refine lt_min one_pos (lt_min (div_pos he0 ?_) (div_pos hε (by linarith)))
    have : 0 ≤ C * (b + a) := mul_nonneg hC.le (by linarith)
    linarith
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηe : η * (C * (b + a) + 1) ≤ e := by
    have h1 : 0 < C * (b + a) + 1 := by
      have : 0 ≤ C * (b + a) := mul_nonneg hC.le (by linarith)
      linarith
    exact (le_div_iff₀ h1).1 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hηε : η * (q + 1) ≤ ε :=
    (le_div_iff₀ (by linarith)).1 (le_trans (min_le_right _ _) (min_le_right _ _))
  -- the logarithm is small against `r`
  have hlim : Tendsto (fun r : ℕ => (Real.log (2 * K0) + (d + 2) * Real.log r) / r) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun r : ℕ => Real.log r / r) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun r : ℕ => Real.log (2 * K0) / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h3 := h2.add (h1.const_mul ((d : ℝ) + 2))
    rw [mul_zero, add_zero] at h3
    refine h3.congr fun r => ?_
    ring
  have hev : ∀ᶠ r : ℕ in atTop,
      2 ≤ r ∧ C * (2 * d + 1) / τ ≤ r ∧
      Real.log (2 * K0) + (d + 2) * Real.log r ≤ η * r := by
    filter_upwards [eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (C * (2 * d + 1) / τ),
      hlim.eventually (eventually_le_nhds hη0)] with r h1 h2 h3
    refine ⟨h1, h2, ?_⟩
    have hr0 : (0 : ℝ) < r := by exact_mod_cast lt_of_lt_of_le two_pos h1
    exact (div_le_iff₀ hr0).1 h3
  obtain ⟨r0, hr0⟩ := eventually_atTop.1 hev
  refine ⟨max r0 1, le_max_right _ _, ?_⟩
  intro r N hr hrN hN B hB1 hB2 g v Λ
  obtain ⟨h2r, hrτ, hlog⟩ := hr0 r (le_trans (le_max_left _ _) hr)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast h2r
  have hr0' : (0 : ℝ) < r := by linarith
  have hrN' : (r : ℝ) ≤ N := by exact_mod_cast hrN
  have hN0 : (0 : ℝ) < N := by linarith
  set L : ℝ := Real.log (2 * N) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hLη : L ≤ η * r := by
    refine le_trans ?_ hlog
    have hNK : (N : ℝ) ≤ K0 * (r : ℝ) ^ (d + 2) := by exact_mod_cast hN
    have h1 : L ≤ Real.log (2 * K0 * (r : ℝ) ^ (d + 2)) := by
      refine Real.log_le_log (by linarith) ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hNK two_pos.le
    have hK0' : (0 : ℝ) < 2 * K0 := by linarith
    rw [Real.log_mul hK0'.ne' (pow_pos hr0' _).ne', Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hg1 : 1 ≤ g := le_max_left _ _
  have hg0 : 0 < g := lt_of_lt_of_le one_pos hg1
  have hgL : g ≤ (C0 + 1) * L := by
    refine max_le ?_ ?_
    · exact le_trans hL1 (le_mul_of_one_le_left hL0 (by linarith))
    · exact mul_le_mul_of_nonneg_right (by linarith) hL0
  have hvL : v = (2 * d + 5) * L := rfl
  have hv1 : 1 ≤ v := by
    rw [hvL]
    exact le_trans hL1 (le_mul_of_one_le_left hL0 (by linarith))
  have hv0 : 0 ≤ v := by linarith
  have hgv : g * v ≤ a * L ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right hgL hv0) (le_of_eq ?_)
    rw [hvL, ha]
    ring
  have hB0 : 0 ≤ B := le_trans (by positivity) hB1
  have hBc : B ≤ c * (r : ℝ) ^ 2 :=
    le_trans hB2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hsq : Real.sqrt (B * g * v) ≤ b * r * L := by
    have hc0 : 0 ≤ c := le_max_right _ _
    have h1 : B * g * v ≤ c * a * ((r : ℝ) * L) ^ 2 := by
      rw [mul_assoc]
      refine le_trans (mul_le_mul hBc hgv (mul_nonneg hg0.le hv0) (by positivity)) (le_of_eq ?_)
      ring
    refine le_trans (Real.sqrt_le_sqrt h1) (le_of_eq ?_)
    rw [Real.sqrt_mul (mul_nonneg hc0 ha0.le), Real.sqrt_sq (mul_nonneg hr0'.le hL0), ← hb,
      mul_assoc]
  have hΛ : Λ ≤ e * (r : ℝ) ^ 2 := by
    have h1 : Λ ≤ C * (b * r * L + a * L ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hsq hgv) hC.le
    have h2 : b * r * L ≤ b * η * (r : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hLη (mul_nonneg hb0 hr0'.le)
      refine le_trans this (le_of_eq ?_)
      ring
    have h3 : a * L ^ 2 ≤ a * η * (r : ℝ) ^ 2 := by
      have h4 : L ^ 2 ≤ (η * r) ^ 2 := pow_le_pow_left₀ hL0 hLη 2
      have h5 : (η * r) ^ 2 ≤ η * (r : ℝ) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (by rw [sq]; exact mul_le_of_le_one_left hη0.le hη1) (sq_nonneg _)
      refine le_trans (mul_le_mul_of_nonneg_left (le_trans h4 h5) ha0.le) (le_of_eq ?_)
      ring
    have h6 : C * (b * r * L + a * L ^ 2) ≤ (η * (C * (b + a))) * (r : ℝ) ^ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add h2 h3) hC.le) (le_of_eq ?_)
      ring
    refine le_trans h1 (le_trans h6 (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
    linarith
  refine ⟨hv1, le_trans hΛ (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)), ?_, ?_, ?_⟩
  · have h1 : e * (r : ℝ) ^ 2 ≤ 1 * (r : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith
  · have hexp : Real.exp (-v) = ((2 * N : ℝ) ^ (2 * d + 5))⁻¹ := by
      have h2N : (0 : ℝ) < 2 * N := by linarith
      rw [Real.exp_neg, hvL, hL]
      congr 1
      rw [← Real.exp_log (pow_pos h2N (2 * d + 5)), Real.log_pow]
      push_cast
      rfl
    have h1 : (N : ℝ) ^ d * Real.exp (-v) ≤ (N : ℝ)⁻¹ := by
      rw [hexp, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hN0,
        ← pow_succ]
      have hN1 : (1 : ℝ) ≤ N := by linarith
      refine le_trans (pow_le_pow_right₀ hN1 (by omega : d + 1 ≤ 2 * d + 5)) ?_
      exact pow_le_pow_left₀ hN0.le (by linarith) _
    have h2 : C * (2 * d + 1) * (N : ℝ)⁻¹ ≤ τ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hN0]
      have := (div_le_iff₀ hτ).1 (le_trans hrτ hrN')
      linarith
    calc C * ((2 * d + 1) * (N : ℝ) ^ d) * Real.exp (-v)
        = C * (2 * d + 1) * ((N : ℝ) ^ d * Real.exp (-v)) := by ring
      _ ≤ C * (2 * d + 1) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hC.le (by positivity))
      _ ≤ τ := h2
  · set m : ℕ := ⌊ε * (r : ℝ) ^ 2⌋₊ + 1 with hm
    have hmr : ε * (r : ℝ) ^ 2 ≤ m := by
      rw [hm]
      push_cast
      exact (Nat.lt_floor_add_one _).le
    have h01 : (0 : ℝ) ≤ 1 - 1 / g := by
      rw [sub_nonneg, div_le_one hg0]
      exact hg1
    have h1 : (1 - 1 / g) ^ m ≤ Real.exp (-((m : ℝ) / g)) := by
      have h2 : 1 - 1 / g ≤ Real.exp (-(1 / g)) := by
        have := Real.add_one_le_exp (-(1 / g))
        linarith
      refine le_trans (pow_le_pow_left₀ h01 h2 m) (le_of_eq ?_)
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hkey : (d : ℝ) * L + |Real.log τ| ≤ (m : ℝ) / g := by
      rw [le_div_iff₀ hg0]
      refine le_trans ?_ hmr
      have h3 : (d : ℝ) * L + |Real.log τ| ≤ (d + |Real.log τ|) * L := by
        have := le_mul_of_one_le_right (abs_nonneg (Real.log τ)) hL1
        rw [add_mul]
        linarith
      have h4 : ((d : ℝ) * L + |Real.log τ|) * g ≤ q * L ^ 2 := by
        have h5 := mul_le_mul h3 hgL hg0.le (mul_nonneg (by positivity) hL0)
        refine le_trans h5 (le_of_eq ?_)
        rw [hq]
        ring
      have h6 : L ^ 2 ≤ η * (r : ℝ) ^ 2 := by
        refine le_trans (pow_le_pow_left₀ hL0 hLη 2) ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (by rw [sq]; exact mul_le_of_le_one_left hη0.le hη1) (sq_nonneg _)
      have h7 : q * L ^ 2 ≤ (η * q) * (r : ℝ) ^ 2 := by
        refine le_trans (mul_le_mul_of_nonneg_left h6 hq0.le) (le_of_eq ?_)
        ring
      refine le_trans h4 (le_trans h7 (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
      linarith
    have hNd : (N : ℝ) ^ d ≤ Real.exp ((d : ℝ) * L) := by
      rw [Real.exp_nat_mul, hL, Real.exp_log (by linarith)]
      exact pow_le_pow_left₀ hN0.le (by linarith) _
    calc (N : ℝ) ^ d * (1 - 1 / g) ^ m
        ≤ Real.exp ((d : ℝ) * L) * Real.exp (-((m : ℝ) / g)) :=
          mul_le_mul hNd h1 (pow_nonneg h01 _) (Real.exp_pos _).le
      _ = Real.exp ((d : ℝ) * L - (m : ℝ) / g) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (Real.log τ) := by
          rw [Real.exp_le_exp]
          have := neg_abs_le (Real.log τ)
          linarith
      _ = τ := Real.exp_log hτ

end ArwStacks
