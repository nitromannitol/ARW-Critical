/-
Activated random walk in dimension one: an anchor for `critical:eq:osc`, lines 786-797 and 917.

The flux `j` is the integer nearest to `(γ - α) Q m` and the added count on the left is the integer
nearest to `α D`. The shift of the two stacks with `d = A + j` then turns the zero input into the
input `(A, Δ)`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps

open MeasureTheory ArwStacks ArwDensity
open scoped ENNReal

namespace ArwHyper

theorem L4a_holds (𝓜 : Set Model) : L4a 𝓜 := by
  intro horig lam b B hc R δ η hδ hη
  obtain ⟨hlam, hb, hbB, hB⟩ := hc
  obtain ⟨C, hC, horigH⟩ := horig lam hlam
  set t : ℝ := max 1 (Real.log (2 / η)) with ht
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  have htail : 2 * Real.exp (-t) ≤ η := by
    have h1 : Real.log (2 / η) ≤ t := le_max_right _ _
    have h2 : Real.exp (-t) ≤ Real.exp (-Real.log (2 / η)) :=
      Real.exp_le_exp.mpr (neg_le_neg h1)
    rw [Real.exp_neg (Real.log (2 / η)), Real.exp_log (by positivity), inv_div] at h2
    linarith only [h2]
  set K : ℝ := 3 * |R| + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨max (max 1 (4 / δ)) (max (16 * C ^ 2 * t * K / δ ^ 2) (4 * C * t / δ)), 0, ?_⟩
  intro n Q hQ hQ0 m _ hm hmn θ α γ hα hγ
  have hQ1 : (1 : ℝ) ≤ Q 1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ0
  have hQm0 : 0 < Q m := hQ.pos m hm hmn
  -- the scales increase with the length
  have hmono : Q 1 ≤ Q m := by
    have hr := (hQ.ratio 1 m le_rfl hm hmn).2
    have hle : (((1 : ℕ) : ℝ) / m) ^ b ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hb.le
      rw [div_le_one (by exact_mod_cast hm)]
      exact_mod_cast hm
    have h1 := hr.trans hle
    rwa [div_le_one hQm0] at h1
  have hQge := hQ0.trans hmono
  set q : ℝ := Q m with hq
  have hq1 : 1 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQge
  have hq2 : 4 / δ ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQge
  have hq3 : 16 * C ^ 2 * t * K / δ ^ 2 ≤ q :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQge
  have hq4 : 4 * C * t / δ ≤ q :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQge
  have hδq : 4 ≤ q * δ := (div_le_iff₀ hδ).mp hq2
  set D : ℝ := bigD Q m with hD
  have hDq : D = ((m : ℝ) + 1) * q := rfl
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD0 : 0 < D := by rw [hDq]; positivity
  have hqD : q ≤ D := by
    rw [hDq]; exact le_mul_of_one_le_left hQm0.le (by linarith only [hm1])
  have hmD : (m : ℝ) + 1 ≤ D := by
    rw [hDq]; exact le_mul_of_one_le_right (by positivity) hq1
  set j : ℤ := round ((γ - α) * q) with hj
  set A : ℤ := round (α * D) with hA
  have hjr : |(j : ℝ) - (γ - α) * q| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round _
  have hAr : |(A : ℝ) - α * D| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round _
  obtain ⟨T, Δ, hT, hΔ, hid, htl⟩ := horigH m hm θ (A + j) j
  refine ⟨T, Δ, A, j, hT, hΔ, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hid] with ω h
    have h0 := h 0 0
    rwa [show (0 : ℤ) + (A + j) - j = A by ring, zero_add] at h0
  · have h1 : δ * q ≤ δ * D := mul_le_mul_of_nonneg_left hqD hδ.le
    linarith only [hAr, h1, hδq]
  · linarith only [hjr, hδq]
  · refine (measure_mono ?_).trans ((htl t ht1).trans (ENNReal.ofReal_le_ofReal htail))
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    have hαR : |α| ≤ |R| := hα.trans (le_abs_self R)
    have hγR : |γ| ≤ |R| := hγ.trans (le_abs_self R)
    have hAabs : |(A : ℝ)| ≤ |R| * D + 1 / 2 := by
      have h1 : |α * D| ≤ |R| * D := by
        rw [abs_mul, abs_of_pos hD0]; exact mul_le_mul_of_nonneg_right hαR hD0.le
      have h2 := abs_sub_abs_le_abs_sub (A : ℝ) (α * D)
      linarith only [h1, h2, hAr]
    have hjabs : |(j : ℝ)| ≤ 2 * |R| * q + 1 / 2 := by
      have h1 : |(γ - α) * q| ≤ 2 * |R| * q := by
        rw [abs_mul, abs_of_pos hQm0]
        refine mul_le_mul_of_nonneg_right ?_ hQm0.le
        linarith only [abs_sub γ α, hαR, hγR]
      have h2 := abs_sub_abs_le_abs_sub (j : ℝ) ((γ - α) * q)
      linarith only [h1, h2, hjr]
    have hcast : ((A + j : ℤ) : ℝ) = (A : ℝ) + j := Int.cast_add _ _
    have hsize : |((A + j : ℤ) : ℝ)| + (m : ℝ) * |(j : ℝ)| ≤ K * D := by
      rw [hcast]
      have h1 := abs_add_le (A : ℝ) j
      have h2 : ((m : ℝ) + 1) * |(j : ℝ)| ≤ ((m : ℝ) + 1) * (2 * |R| * q + 1 / 2) :=
        mul_le_mul_of_nonneg_left hjabs (by positivity)
      have e : ((m : ℝ) + 1) * (2 * |R| * q + 1 / 2)
          = 2 * |R| * D + ((m : ℝ) + 1) / 2 := by rw [hDq]; ring
      have e' : K * D = 3 * (|R| * D) + D := by rw [hK]; ring
      have h3 : 0 ≤ |R| * D := mul_nonneg (abs_nonneg _) hD0.le
      linarith only [h1, h2, e, e', h3, hAabs, hmD]
    -- the error of the shift is at most half of the window
    have hroot : C * Real.sqrt (q * t * K) ≤ q * δ / 4 := by
      have h1 : 16 * C ^ 2 * t * K ≤ q * δ ^ 2 := (div_le_iff₀ (by positivity)).mp hq3
      have h2 : q * t * K ≤ (q * δ / (4 * C)) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        have h3 := mul_le_mul_of_nonneg_left h1 hQm0.le
        have e1 : q * t * K * (4 * C) ^ 2 = q * (16 * C ^ 2 * t * K) := by ring
        have e2 : (q * δ) ^ 2 = q * (q * δ ^ 2) := by ring
        rw [e1, e2]; exact h3
      have h4 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq (by positivity)] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 hC.le
      have e : C * (q * δ / (4 * C)) = q * δ / 4 := by field_simp
      rwa [e] at h5
    have hlin : C * t ≤ q * δ / 4 := by
      have h1 : 4 * C * t ≤ q * δ := (div_le_iff₀ hδ).mp hq4
      linarith only [h1]
    have herr : C * (Real.sqrt ((m : ℝ) * t * (|((A + j : ℤ) : ℝ)| + m * |(j : ℝ)|)) + m * t)
        ≤ δ * D / 2 := by
      have h1 : (m : ℝ) * t * (|((A + j : ℤ) : ℝ)| + m * |(j : ℝ)|)
          ≤ ((m : ℝ) + 1) ^ 2 * (q * t * K) := by
        have h2 := mul_le_mul (show (m : ℝ) ≤ m + 1 by linarith only) hsize
          (by positivity) (by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2 ht0.le
        have e1 : (m : ℝ) * t * (|((A + j : ℤ) : ℝ)| + m * |(j : ℝ)|)
            = t * ((m : ℝ) * (|((A + j : ℤ) : ℝ)| + m * |(j : ℝ)|)) := by ring
        have e2 : ((m : ℝ) + 1) ^ 2 * (q * t * K) = t * (((m : ℝ) + 1) * (K * D)) := by
          rw [hDq]; ring
        rw [e1, e2]; exact h3
      have h4 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (sq_nonneg ((m : ℝ) + 1)), Real.sqrt_sq (by positivity)] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 hC.le
      have h6 := mul_le_mul_of_nonneg_left hroot (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
      have h7 := mul_le_mul (show (m : ℝ) ≤ m + 1 by linarith only) hlin
        (by positivity) (by positivity)
      have e : δ * D / 2 = ((m : ℝ) + 1) * (q * δ / 4) + ((m : ℝ) + 1) * (q * δ / 4) := by
        rw [hDq]; ring
      have e5 : C * (((m : ℝ) + 1) * Real.sqrt (q * t * K))
          = ((m : ℝ) + 1) * (C * Real.sqrt (q * t * K)) := by ring
      have e7 : C * ((m : ℝ) * t) = (m : ℝ) * (C * t) := by ring
      rw [mul_add, e, e7]
      linarith only [h5, h6, h7, e5]
    -- the rounding error is at most the other half
    have hround : |((A + j : ℤ) : ℝ) + m * j - γ * D| ≤ δ * D / 2 := by
      have e : ((A + j : ℤ) : ℝ) + m * j - γ * D
          = ((A : ℝ) - α * D) + ((m : ℝ) + 1) * ((j : ℝ) - (γ - α) * q) := by
        rw [hcast, hDq]; ring
      rw [e]
      have h1 := abs_add_le ((A : ℝ) - α * D) (((m : ℝ) + 1) * ((j : ℝ) - (γ - α) * q))
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < (m : ℝ) + 1 by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_left hjr (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
      have h3 : ((m : ℝ) + 1) * 4 ≤ ((m : ℝ) + 1) * (q * δ) :=
        mul_le_mul_of_nonneg_left hδq (by positivity)
      have e' : δ * D / 2 = ((m : ℝ) + 1) * (q * δ) / 2 := by rw [hDq]; ring
      linarith only [h1, h2, h3, e', hAr, hm1]
    have h1 := abs_sub_le (Δ ω : ℝ) (((A + j : ℤ) : ℝ) + m * j) (γ * D)
    have e : (Δ ω : ℝ) - (((A + j : ℤ) : ℝ) + m * j) = (Δ ω : ℝ) - ((A + j : ℤ) : ℝ) - m * j := by
      ring
    rw [e] at h1
    linarith only [h1, hround, herr, hω]

end ArwHyper
