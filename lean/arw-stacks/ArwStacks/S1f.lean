/-
`S1f`: the numbers. With `L = log (2 N)` and `N` at most a multiple of `bigSide d r`, the product
of `L` and the bound `g` for the Green function is `o(r ^ 2)`, so every error is small for large
`r`. In dimension one `g` is of order `N`, at most `r ^ (3 / 2)`; in higher dimensions `g` is
logarithmic.
-/
import ArwStacks.S1

open Filter
open scoped Topology

open ArwMonotonicity ArwDensity

namespace ArwStacks

/-- The logarithm is small against the square root. -/
private lemma eventually_log_le (A k η : ℝ) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, A + k * Real.log r ≤ η * Real.sqrt r := by
  have hs : Tendsto (fun r : ℕ => Real.sqrt r) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun r : ℕ => Real.log r / Real.sqrt r) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    refine h.congr fun r => ?_
    rw [Function.comp_apply, Real.sqrt_eq_rpow]
  have h2 : Tendsto (fun r : ℕ => A / Real.sqrt r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have h3 := h2.add (h1.const_mul k)
  rw [mul_zero, add_zero] at h3
  filter_upwards [h3.eventually (eventually_le_nhds hη), hs.eventually_gt_atTop 0] with r h4 h5
  rw [← div_le_iff₀ h5, add_div, mul_div_assoc]
  exact h4

/-- The one estimate behind `S1f`: the bound for the Green function times the logarithm is small
against `r ^ 2`. -/
private lemma eventually_green_log (d K0 : ℕ) (C0 η : ℝ) (hd : 1 ≤ d) (hK0 : 1 ≤ K0) (hC0 : 0 < C0)
    (hη : 0 < η) : ∀ᶠ r : ℕ in atTop, ∀ N : ℕ, r ≤ N → N ≤ K0 * bigSide d r →
      max 1 (C0 * gBound d N) * Real.log (2 * N) ≤ η * (r : ℝ) ^ 2 := by
  have hK1 : (1 : ℝ) ≤ K0 := by exact_mod_cast hK0
  set M : ℝ := (C0 + 1) * K0 with hM
  have hM0 : 0 < M := mul_pos (by linarith) (by linarith)
  set η' : ℝ := min 1 (η / M) with hη'
  have hη'0 : 0 < η' := lt_min one_pos (div_pos hη hM0)
  have hη'1 : η' ≤ 1 := min_le_left _ _
  have hMη : M * η' ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ hM0).1 (min_le_right _ _)
  filter_upwards [eventually_ge_atTop 2,
    eventually_log_le (Real.log (2 * K0)) (d + 2) η' hη'0] with r h2r hlog N hrN hN
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast h2r
  have hr0 : (0 : ℝ) < r := by linarith
  have hrN' : (r : ℝ) ≤ N := by exact_mod_cast hrN
  have hN0 : (0 : ℝ) < N := by linarith
  set L : ℝ := Real.log (2 * N) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hLη : L ≤ η' * Real.sqrt r := by
    refine le_trans ?_ hlog
    have hNK : (N : ℝ) ≤ K0 * (r : ℝ) ^ (d + 2) := by
      exact_mod_cast hN.trans (Nat.mul_le_mul_left K0 (bigSide_le d (by omega)))
    have h1 : L ≤ Real.log (2 * K0 * (r : ℝ) ^ (d + 2)) := by
      refine Real.log_le_log (by linarith) ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hNK two_pos.le
    have hK0' : (0 : ℝ) < 2 * K0 := by linarith
    rw [Real.log_mul hK0'.ne' (pow_pos hr0 _).ne', Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hs0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
  have hss : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hMη (sq_nonneg _))
  rcases eq_or_lt_of_le hd with h1 | h2
  · subst h1
    have hNr : (N : ℝ) ≤ K0 * (r * Real.sqrt r) := by
      have h : (N : ℝ) ≤ K0 * (r * (Nat.sqrt r : ℝ)) := by
        rw [bigSide_one] at hN
        exact_mod_cast hN
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt hr0.le
    have hg : max 1 (C0 * gBound 1 N) ≤ (C0 + 1) * N := by
      have hN1 : (1 : ℝ) ≤ N := by linarith
      rw [gBound_one]
      refine max_le (hN1.trans (le_mul_of_one_le_left hN0.le (by linarith))) ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hN0.le
    calc max 1 (C0 * gBound 1 N) * L
        ≤ ((C0 + 1) * (K0 * (r * Real.sqrt r))) * (η' * Real.sqrt r) :=
          mul_le_mul (hg.trans (mul_le_mul_of_nonneg_left hNr (by linarith))) hLη hL0
            (mul_nonneg (by linarith) (by positivity))
      _ = M * η' * (r * (Real.sqrt r * Real.sqrt r)) := by rw [hM]; ring
      _ = M * η' * (r : ℝ) ^ 2 := by rw [hss, sq]
  · have hg : max 1 (C0 * gBound d N) ≤ (C0 + 1) * L := by
      rw [gBound_of_two_le h2, ← hL]
      refine max_le (hL1.trans (le_mul_of_one_le_left hL0 (by linarith))) ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hL0
    have hL2 : L * L ≤ η' * (r : ℝ) ^ 2 := by
      calc L * L ≤ (η' * Real.sqrt r) * (η' * Real.sqrt r) :=
            mul_le_mul hLη hLη hL0 (mul_nonneg hη'0.le hs0)
        _ = η' * (η' * (Real.sqrt r * Real.sqrt r)) := by ring
        _ ≤ η' * (r : ℝ) ^ 2 := by
          rw [hss]
          refine mul_le_mul_of_nonneg_left ?_ hη'0.le
          calc η' * r ≤ 1 * r := mul_le_mul_of_nonneg_right hη'1 hr0.le
            _ ≤ (r : ℝ) ^ 2 := by nlinarith
    have hCM : C0 + 1 ≤ M := le_mul_of_one_le_right (by linarith) hK1
    calc max 1 (C0 * gBound d N) * L ≤ (C0 + 1) * L * L := mul_le_mul_of_nonneg_right hg hL0
      _ = (C0 + 1) * (L * L) := mul_assoc _ _ _
      _ ≤ M * (η' * (r : ℝ) ^ 2) := mul_le_mul hCM hL2 (mul_nonneg hL0 hL0) hM0.le
      _ = M * η' * (r : ℝ) ^ 2 := (mul_assoc _ _ _).symm

/-- `S1f`. -/
theorem S1f_holds : S1f := by
  intro d K0 C C0 c2 ε τ hd hK0 hC hC0 hε hτ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set c : ℝ := max c2 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  set e : ℝ := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  set k : ℝ := 2 * d + 5 with hk
  have hk0 : 0 < k := by positivity
  set q : ℝ := d + |Real.log τ| with hq
  have hq0 : 0 < q := by
    have := abs_nonneg (Real.log τ)
    linarith
  set f : ℝ := e / (2 * C) with hf
  have hf0 : 0 < f := div_pos he0 (by linarith)
  set η : ℝ := min (f / k) (min (f ^ 2 / ((c + 1) * k)) (ε / q)) with hη
  have hη0 : 0 < η :=
    lt_min (div_pos hf0 hk0) (lt_min (div_pos (by positivity) (by positivity)) (div_pos hε hq0))
  have hηf : η * k ≤ f := (le_div_iff₀ hk0).1 (min_le_left _ _)
  have hηc : η * ((c + 1) * k) ≤ f ^ 2 :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hηε : η * q ≤ ε := (le_div_iff₀ hq0).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hev : ∀ᶠ r : ℕ in atTop, 2 ≤ r ∧ C * (2 * d + 1) / τ ≤ r ∧
      ∀ N : ℕ, r ≤ N → N ≤ K0 * bigSide d r →
        max 1 (C0 * gBound d N) * Real.log (2 * N) ≤ η * (r : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (C * (2 * d + 1) / τ),
      eventually_green_log d K0 C0 η hd hK0 hC0 hη0] with r h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r0, hr0⟩ := eventually_atTop.1 hev
  refine ⟨max r0 1, le_max_right _ _, ?_⟩
  intro r N hr hrN hN B hB1 hB2 g v Λ
  obtain ⟨h2r, hrτ, hmain⟩ := hr0 r (le_trans (le_max_left _ _) hr)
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
  have hgL : g * L ≤ η * (r : ℝ) ^ 2 := hmain N hrN hN
  have hg1 : 1 ≤ g := le_max_left _ _
  have hg0 : 0 < g := lt_of_lt_of_le one_pos hg1
  have hvL : v = k * L := rfl
  have hv1 : 1 ≤ v := by
    rw [hvL]
    exact le_trans hL1 (le_mul_of_one_le_left hL0 (by rw [hk]; linarith))
  have hv0 : 0 ≤ v := by linarith
  have hgv : g * v ≤ η * k * (r : ℝ) ^ 2 := by
    calc g * v = k * (g * L) := by rw [hvL]; ring
      _ ≤ k * (η * (r : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hgL hk0.le
      _ = η * k * (r : ℝ) ^ 2 := by ring
  have hB0 : 0 ≤ B := le_trans (by positivity) hB1
  have hBc : B ≤ c * (r : ℝ) ^ 2 :=
    le_trans hB2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hsq : Real.sqrt (B * g * v) ≤ f * (r : ℝ) ^ 2 := by
    have h1 : B * g * v ≤ (f * (r : ℝ) ^ 2) ^ 2 := by
      calc B * g * v = B * (g * v) := mul_assoc _ _ _
        _ ≤ (c * (r : ℝ) ^ 2) * (η * k * (r : ℝ) ^ 2) :=
          mul_le_mul hBc hgv (mul_nonneg hg0.le hv0) (by positivity)
        _ = (c * (η * k)) * ((r : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ f ^ 2 * ((r : ℝ) ^ 2) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hηc) (sq_nonneg _)
          have : 0 ≤ η * k := mul_nonneg hη0.le hk0.le
          nlinarith
        _ = (f * (r : ℝ) ^ 2) ^ 2 := by ring
    refine le_trans (Real.sqrt_le_sqrt h1) (le_of_eq (Real.sqrt_sq ?_))
    exact mul_nonneg hf0.le (sq_nonneg _)
  have hΛ : Λ ≤ e * (r : ℝ) ^ 2 := by
    have h1 : Λ ≤ C * (f * (r : ℝ) ^ 2 + f * (r : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hsq
        (hgv.trans (mul_le_mul_of_nonneg_right hηf (sq_nonneg _)))) hC.le
    refine h1.trans (le_of_eq ?_)
    rw [hf]
    field_simp
    ring
  refine ⟨hv1, le_trans hΛ (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)), ?_, ?_, ?_⟩
  · have h1 : e * (r : ℝ) ^ 2 ≤ 1 * (r : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith
  · have hexp : Real.exp (-v) = ((2 * N : ℝ) ^ (2 * d + 5))⁻¹ := by
      have h2N : (0 : ℝ) < 2 * N := by linarith
      rw [Real.exp_neg, hvL, hk, hL]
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
      have h3 : (d : ℝ) * L + |Real.log τ| ≤ q * L := by
        have := le_mul_of_one_le_right (abs_nonneg (Real.log τ)) hL1
        rw [hq, add_mul]
        linarith
      calc ((d : ℝ) * L + |Real.log τ|) * g ≤ q * L * g := mul_le_mul_of_nonneg_right h3 hg0.le
        _ = q * (g * L) := by ring
        _ ≤ q * (η * (r : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hgL hq0.le
        _ = (η * q) * (r : ℝ) ^ 2 := by ring
        _ ≤ ε * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hηε (sq_nonneg _)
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
