import StoredChipsThreshold.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The estimates for the side `m = ⌊L^(1/(2d))⌋` of the small cubes that `SmallCubeAverages` uses:
the condition of the estimate (high) holds for `k = δ L^2`, and the bound that it gives, times
the number
of the cubes and of the additional inputs, is at most `1 / L^N`. Everything is written in `m`, since
`m^(2d) ≤ L ≤ (2m)^(2d)`.
-/

open Filter
open scoped Topology
open ArwStacks

namespace HeightStacks.Threshold.SmallCubes

variable {d : ℕ}

lemma side_bounds [NeZero d] {L : ℕ} (hL : 1 ≤ L) : 1 ≤ side d L ∧
    (side d L : ℝ) ^ (2 * d) ≤ L ∧ (L : ℝ) ≤ (2 * (side d L : ℝ)) ^ (2 * d) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  set u : ℝ := (L : ℝ) ^ (1 / (2 * (d : ℝ))) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hL1 (by positivity)
  have hpow : u ^ (2 * d) = L := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    push_cast
    rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  have h1 : 1 ≤ side d L := (Nat.one_le_floor_iff u).2 hu1
  have h1' : (1 : ℝ) ≤ side d L := by exact_mod_cast h1
  have h2 : (side d L : ℝ) ≤ u := Nat.floor_le (by linarith)
  have h3 : u < side d L + 1 := Nat.lt_floor_add_one u
  refine ⟨h1, ?_, ?_⟩
  · rw [← hpow]
    gcongr
  · conv_lhs => rw [← hpow]
    have : u ≤ 2 * side d L := by linarith
    gcongr

lemma tendsto_side [NeZero d] : Tendsto (fun L : ℕ => (side d L : ℝ)) atTop atTop := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  exact tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (y := 1 / (2 * (d : ℝ))) (by positivity)).comp
      tendsto_natCast_atTop_atTop))

lemma gBound_le {m : ℕ} (hm : 1 ≤ m) : gBound d m ≤ 2 * m := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold gBound
  split_ifs
  · linarith
  · exact Real.log_le_self (by linarith)

lemma gBound_pos {m : ℕ} (hm : 1 ≤ m) : 0 < gBound d m := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold gBound
  split_ifs
  · linarith
  · exact Real.log_pos (by linarith)

/-- The condition of the estimate (high) holds for `k = δ L^2`. -/
lemma side_condition (d : ℕ) [NeZero d] {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop,
      C * ((side d L : ℝ) ^ 2 + gBound d (side d L) * (side d L : ℝ) ^ d) ≤ δ * (L : ℝ) ^ 2 := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_side (d := d)).eventually_ge_atTop (3 * C / δ)] with L hL hm
  obtain ⟨h1, h2, -⟩ := side_bounds (d := d) hL
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hg := gBound_le (d := d) h1
  set m : ℝ := (side d L : ℝ) with hm'
  have hm1 : 1 ≤ m := by rw [hm']; exact_mod_cast h1
  obtain ⟨k, hk⟩ : ∃ k, 4 * d = k + 1 := ⟨4 * d - 1, by omega⟩
  have e1 : m ^ 2 ≤ m ^ k := pow_le_pow_right₀ hm1 (by omega)
  have e2 : gBound d (side d L) * m ^ d ≤ 2 * m ^ k := by
    calc gBound d (side d L) * m ^ d ≤ 2 * m * m ^ d := by gcongr
      _ = 2 * m ^ (d + 1) := by ring
      _ ≤ 2 * m ^ k := by
          have := pow_le_pow_right₀ hm1 (show d + 1 ≤ k by omega)
          linarith
  have e3 : m ^ (k + 1) ≤ (L : ℝ) ^ 2 := by
    calc m ^ (k + 1) = (m ^ (2 * d)) ^ 2 := by rw [← hk, ← pow_mul]; congr 1; ring
      _ ≤ (L : ℝ) ^ 2 := by gcongr
  have e4 : 3 * C ≤ δ * m := by rw [div_le_iff₀ hδ] at hm; linarith
  calc C * (m ^ 2 + gBound d (side d L) * m ^ d) ≤ C * (m ^ k + 2 * m ^ k) := by gcongr
    _ = 3 * C * m ^ k := by ring
    _ ≤ δ * m * m ^ k := by gcongr
    _ = δ * m ^ (k + 1) := by ring
    _ ≤ δ * (L : ℝ) ^ 2 := by gcongr

/-- `a log (2m)` is small against `c m`. -/
lemma decay_side (d : ℕ) [NeZero d] {a c K : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hK : 0 ≤ K) :
    ∀ᶠ L : ℕ in atTop, K * Real.exp ((side d L : ℝ) ^ (d - 1) *
      (a * Real.log (2 * (side d L : ℝ)) - c * (side d L : ℝ))) ≤ 1 := by
  have hε : 0 < c / (4 * (a + 1)) := by positivity
  have h1 := (tendsto_side (d := d)).const_mul_atTop (two_pos : (0 : ℝ) < 2)
  have h2 := h1.eventually (Real.isLittleO_log_id_atTop.bound hε)
  have h3 : ∀ᶠ x : ℝ in atTop, K * Real.exp (-x) ≤ 1 := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K
    rw [mul_zero] at this
    exact this.eventually_le_const one_pos
  have h4 := ((tendsto_side (d := d)).const_mul_atTop (half_pos hc)).eventually h3
  filter_upwards [eventually_ge_atTop 1, h2, h4] with L hL h2 h4
  have hm1 : (1 : ℝ) ≤ side d L := by exact_mod_cast (side_bounds (d := d) hL).1
  set m : ℝ := (side d L : ℝ)
  have e1 : Real.log (2 * m) ≤ c / (4 * (a + 1)) * (2 * m) := by
    refine (le_abs_self _).trans ?_
    simpa [Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < m by linarith)] using h2
  have e2 : a * Real.log (2 * m) ≤ c / 2 * m := by
    calc a * Real.log (2 * m) ≤ (a + 1) * (c / (4 * (a + 1)) * (2 * m)) := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * m by linarith)
          exact mul_le_mul (by linarith) e1 this (by linarith)
      _ = c / 2 * m := by field_simp; ring
  have e3 : 1 ≤ m ^ (d - 1) := one_le_pow₀ hm1
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK) h4
  have e4 : 0 ≤ c / 2 * m := by positivity
  have e5 := mul_le_mul_of_nonneg_left e2 (zero_le_one.trans e3)
  have e6 := mul_le_mul_of_nonneg_right e3 e4
  linarith

/-- The number of the small cubes times the number of the additional inputs times the bound of the
estimate (high) is at most `1 / L^N`. -/
lemma side_decay (d : ℕ) [NeZero d] (A N : ℕ) {δ c₁ c₂ C₁ K₁ K₂ : ℝ} (hδ : 0 < δ) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hC₁ : 0 ≤ C₁) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    ∀ᶠ L : ℕ in atTop,
      (2 * (A : ℝ) * (L : ℝ)) ^ d * (Real.exp (C₁ * (side d L : ℝ) ^ (d - 1) * Real.log L) *
          (K₁ * Real.exp (-c₁ * (side d L : ℝ) ^ d) + K₂ * (side d L : ℝ) ^ d *
            Real.exp (-(c₂ * (δ * (L : ℝ) ^ 2) / gBound d (side d L)))))
        ≤ 1 / (L : ℝ) ^ N := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  set c := min c₁ (c₂ * δ / 2) with hc
  have hc0 : 0 < c := lt_min hc₁ (by positivity)
  set p := 2 * d * d + 2 * d * N + d with hp
  filter_upwards [eventually_ge_atTop 1, decay_side d (a := p + C₁ * (2 * d)) (c := c)
    (K := (2 * (A : ℝ)) ^ d * (K₁ + K₂)) (by positivity) hc0 (by positivity)] with L hL hdec
  obtain ⟨h1, h2, h3⟩ := side_bounds (d := d) hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hg := gBound_le (d := d) h1
  have hg0 := gBound_pos (d := d) h1
  set g := gBound d (side d L)
  set m : ℝ := (side d L : ℝ) with hm'
  have hm1 : 1 ≤ m := by rw [hm']; exact_mod_cast h1
  set T := Real.log (2 * m) with hT
  have hy : Real.exp T = 2 * m := Real.exp_log (by linarith)
  have hT0 : 0 ≤ T := Real.log_nonneg (by linarith)
  have hq : 1 ≤ m ^ (d - 1) := one_le_pow₀ hm1
  have hlog : Real.log L ≤ 2 * d * T := by
    calc Real.log L ≤ Real.log ((2 * m) ^ (2 * d)) := Real.log_le_log (by linarith) h3
      _ = 2 * d * T := by rw [Real.log_pow]; push_cast; ring
  have hmd : m ^ (d - 1) * m = m ^ d := pow_sub_one_mul (by omega) m
  -- the exponentials
  have e1 : Real.exp (C₁ * m ^ (d - 1) * Real.log L)
      ≤ Real.exp (m ^ (d - 1) * (C₁ * (2 * d) * T)) := by
    refine Real.exp_le_exp.2 ?_
    calc C₁ * m ^ (d - 1) * Real.log L ≤ C₁ * m ^ (d - 1) * (2 * d * T) := by gcongr
      _ = _ := by ring
  have e2 : Real.exp (-c₁ * m ^ d) ≤ Real.exp (-(c * m ^ d)) := by
    refine Real.exp_le_exp.2 ?_
    have : c * m ^ d ≤ c₁ * m ^ d := by gcongr; exact min_le_left _ _
    linarith
  have e3 : Real.exp (-(c₂ * (δ * (L : ℝ) ^ 2) / g)) ≤ Real.exp (-(c * m ^ d)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [le_div_iff₀ hg0]
    have hL2 : m ^ (d + 1) ≤ (L : ℝ) ^ 2 := by
      calc m ^ (d + 1) ≤ m ^ (2 * d) := pow_le_pow_right₀ hm1 (by omega)
        _ ≤ L := h2
        _ ≤ (L : ℝ) ^ 2 := le_self_pow₀ hL1 two_ne_zero
    calc c * m ^ d * g ≤ c₂ * δ / 2 * m ^ d * (2 * m) := by gcongr; exact min_le_right _ _
      _ = c₂ * (δ * m ^ (d + 1)) := by ring
      _ ≤ c₂ * (δ * (L : ℝ) ^ 2) := by gcongr
  have hy1 : (1 : ℝ) ≤ (2 * m) ^ d := one_le_pow₀ (by linarith)
  have hmy : m ^ d ≤ (2 * m) ^ d := by gcongr; linarith
  have e4 : K₁ * Real.exp (-c₁ * m ^ d) + K₂ * m ^ d * Real.exp (-(c₂ * (δ * (L : ℝ) ^ 2) / g))
      ≤ (K₁ + K₂) * (2 * m) ^ d * Real.exp (-(c * m ^ d)) := by
    calc _ ≤ K₁ * (2 * m) ^ d * Real.exp (-(c * m ^ d))
          + K₂ * (2 * m) ^ d * Real.exp (-(c * m ^ d)) :=
          add_le_add (mul_le_mul (le_mul_of_one_le_right hK₁ hy1) e2 (Real.exp_pos _).le
            (by positivity))
            (mul_le_mul (by gcongr) e3 (Real.exp_pos _).le (by positivity))
      _ = _ := by ring
  have e5 : (2 * (A : ℝ) * (L : ℝ)) ^ d * (L : ℝ) ^ N
      ≤ (2 * (A : ℝ)) ^ d * (2 * m) ^ (2 * d * d + 2 * d * N) := by
    calc (2 * (A : ℝ) * (L : ℝ)) ^ d * (L : ℝ) ^ N
        = (2 * (A : ℝ)) ^ d * ((L : ℝ) ^ d * (L : ℝ) ^ N) := by rw [mul_pow]; ring
      _ ≤ (2 * (A : ℝ)) ^ d * (((2 * m) ^ (2 * d)) ^ d * ((2 * m) ^ (2 * d)) ^ N) := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have e6 : (2 * m) ^ p ≤ Real.exp (m ^ (d - 1) * (p * T)) := by
    rw [← hy, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) hT0) hq)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hdec
  calc _ = (2 * (A : ℝ) * (L : ℝ)) ^ d * (L : ℝ) ^ N *
        (Real.exp (C₁ * m ^ (d - 1) * Real.log L) * (K₁ * Real.exp (-c₁ * m ^ d) +
          K₂ * m ^ d * Real.exp (-(c₂ * (δ * (L : ℝ) ^ 2) / g)))) := by ring
    _ ≤ (2 * (A : ℝ)) ^ d * (2 * m) ^ (2 * d * d + 2 * d * N) *
        (Real.exp (m ^ (d - 1) * (C₁ * (2 * d) * T)) *
          ((K₁ + K₂) * (2 * m) ^ d * Real.exp (-(c * m ^ d)))) :=
          mul_le_mul e5 (mul_le_mul e1 e4 (by positivity) (by positivity)) (by positivity)
            (by positivity)
    _ = (2 * (A : ℝ)) ^ d * (K₁ + K₂) * ((2 * m) ^ p *
        (Real.exp (m ^ (d - 1) * (C₁ * (2 * d) * T)) * Real.exp (-(c * m ^ d)))) := by
          rw [hp, pow_add (2 * m) (2 * d * d + 2 * d * N) d]; ring
    _ ≤ (2 * (A : ℝ)) ^ d * (K₁ + K₂) * (Real.exp (m ^ (d - 1) * (p * T)) *
        (Real.exp (m ^ (d - 1) * (C₁ * (2 * d) * T)) * Real.exp (-(c * m ^ d)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e6 (by positivity))
            (by positivity)
    _ = _ := by
          rw [← Real.exp_add, ← Real.exp_add, ← hmd]
          congr 2
          ring

end HeightStacks.Threshold.SmallCubes
