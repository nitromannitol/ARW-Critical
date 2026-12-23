/-
The numerical estimate at the end of the thermodynamic argument: for `d ≥ 2` and `δ ∈ (0,1)`,
once the side `r` of the small boxes is large, the number of deleted sites is at most `δ/4 · n^d`,
and the combinatorial factor times the energy penalty is at most `exp (-c n^d)`.
-/
import ArwStacks.ThermoCut

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Th

/-- With `m = n / (r^(d+2)+1) ≥ r^(d+2)`, the count `2 d B + 2 m^d` of the positive terms is at most
`L · r^((d+2)(d-1)) · m^d` with `L = 4 d² 4^(d-1) + 2`. -/
private lemma rate_core_nat (d r n : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (hm : r ^ (d + 2) ≤ n / (r ^ (d + 2) + 1)) :
    2 * d * (d * (n / (r ^ (d + 2) + 1) + r ^ (d + 2)) * n ^ (d - 1))
        + 2 * (n / (r ^ (d + 2) + 1)) ^ d
      ≤ (4 * d ^ 2 * 4 ^ (d - 1) + 2) * r ^ ((d + 2) * (d - 1))
        * (n / (r ^ (d + 2) + 1)) ^ d := by
  have hR1 : 1 ≤ r ^ (d + 2) := Nat.one_le_pow _ _ hr
  have hn : n ≤ 4 * r ^ (d + 2) * (n / (r ^ (d + 2) + 1)) := by
    have h1 := Nat.div_add_mod n (r ^ (d + 2) + 1)
    have h2 := Nat.mod_lt n (show 0 < r ^ (d + 2) + 1 by omega)
    have h3 : 1 ≤ n / (r ^ (d + 2) + 1) := le_trans hR1 hm
    have h4 := Nat.mul_le_mul (le_refl (r ^ (d + 2))) h3
    have h5 := Nat.mul_le_mul (le_refl (n / (r ^ (d + 2) + 1))) hR1
    nlinarith
  rw [pow_mul]
  generalize n / (r ^ (d + 2) + 1) = m at hm hn ⊢
  generalize r ^ (d + 2) = R at hR1 hm hn ⊢
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hpow : n ^ e ≤ 4 ^ e * R ^ e * m ^ e := by
    rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left hn e
  have hT : 1 ≤ R ^ e := Nat.one_le_pow _ _ hR1
  have hT' : m ^ (e + 1) ≤ R ^ e * m ^ (e + 1) := by
    calc m ^ (e + 1) = 1 * m ^ (e + 1) := (one_mul _).symm
      _ ≤ R ^ e * m ^ (e + 1) := Nat.mul_le_mul hT le_rfl
  calc 2 * (e + 1) * ((e + 1) * (m + R) * n ^ e) + 2 * m ^ (e + 1)
      ≤ 2 * (e + 1) * ((e + 1) * (2 * m) * (4 ^ e * R ^ e * m ^ e))
          + 2 * (R ^ e * m ^ (e + 1)) := by
        apply Nat.add_le_add
        · exact Nat.mul_le_mul le_rfl
            (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) hpow)
        · exact Nat.mul_le_mul le_rfl hT'
    _ = (4 * (e + 1) ^ 2 * 4 ^ e + 2) * R ^ e * m ^ (e + 1) := by ring

/-- The number of deleted sites is at most `δ/4 · n^d`. -/
private lemma rate_claim1 (d r n : ℕ) (δ : ℝ) (hd : 2 ≤ d) (hr : 1 ≤ r) (hδ : 0 < δ)
    (hrδ : 8 * (d : ℝ) ≤ δ * (r : ℝ) ^ 2)
    (hn : 8 * (d : ℝ) * ((r ^ (d + 2) : ℕ) : ℝ) ≤ δ * n) :
    ((d * (n / (r ^ (d + 2) + 1) + r ^ (d + 2)) * n ^ (d - 1) : ℕ) : ℝ)
      ≤ δ / 4 * (n : ℝ) ^ d := by
  have hmK : n / (r ^ (d + 2) + 1) * r ^ 2 ≤ n := by
    have h1 : r ^ 2 ≤ r ^ (d + 2) + 1 :=
      le_trans (Nat.pow_le_pow_right hr (by omega)) (Nat.le_succ _)
    exact le_trans (Nat.mul_le_mul le_rfl h1) (Nat.div_mul_le_self n _)
  generalize n / (r ^ (d + 2) + 1) = m at hmK ⊢
  generalize r ^ (d + 2) = R at hn ⊢
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hmK' : (m : ℝ) * (r : ℝ) ^ 2 ≤ n := by exact_mod_cast hmK
  push_cast at hrδ hn ⊢
  have h1 : 8 * ((e : ℝ) + 1) * m ≤ δ * n := by
    nlinarith [mul_le_mul_of_nonneg_right hrδ (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_left hmK' hδ.le]
  have hsum : ((e : ℝ) + 1) * ((m : ℝ) + R) ≤ δ / 4 * n := by nlinarith
  have hfin := mul_le_mul_of_nonneg_right hsum (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) e)
  calc ((e : ℝ) + 1) * ((m : ℝ) + R) * (n : ℝ) ^ e ≤ δ / 4 * n * (n : ℝ) ^ e := hfin
    _ = δ / 4 * (n : ℝ) ^ (e + 1) := by ring

/-- Each factor is bounded by an exponential: `2d ≤ e^(2d)` and `2 ≤ e`. -/
private lemma rate_ennreal_step (d B M A k : ℕ) :
    (2 * (d : ℝ≥0∞)) ^ B * 2 ^ M * ENNReal.ofReal (Real.exp (-(A : ℝ))) ^ k
      ≤ ENNReal.ofReal (Real.exp (2 * (d : ℝ) * B + M - A * k)) := by
  have h2d : (2 * (d : ℝ≥0∞)) ≤ ENNReal.ofReal (Real.exp (2 * d)) := by
    have : (2 * (d : ℝ≥0∞)) = ENNReal.ofReal (2 * (d : ℝ)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    rw [this]
    apply ENNReal.ofReal_le_ofReal
    linarith [Real.add_one_le_exp (2 * (d : ℝ))]
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1) := by
    have : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [this]
    apply ENNReal.ofReal_le_ofReal
    linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 * (d : ℝ≥0∞)) ^ B * 2 ^ M * ENNReal.ofReal (Real.exp (-(A : ℝ))) ^ k
      ≤ ENNReal.ofReal (Real.exp (2 * d)) ^ B * ENNReal.ofReal (Real.exp 1) ^ M
          * ENNReal.ofReal (Real.exp (-(A : ℝ))) ^ k := by gcongr
    _ = ENNReal.ofReal (Real.exp (2 * d) ^ B * Real.exp 1 ^ M * Real.exp (-(A : ℝ)) ^ k) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by positivity)]
    _ = ENNReal.ofReal (Real.exp (2 * (d : ℝ) * B + M - A * k)) := by
      congr 1
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
        ← Real.exp_add]
      congr 1
      ring

/-- The exponent is at most `-M` once the energy term dominates. -/
private lemma rate_real_step (d B M A k T L r δ : ℝ)
    (hcore : 2 * d * B + 2 * M ≤ L * T * M) (hA : A = T * r ^ 2)
    (hrδ : 4 * L ≤ δ * r ^ 2) (hk : δ / 4 * M ≤ k) (hT : 0 ≤ T) (hM : 0 ≤ M) :
    2 * d * B + M - A * k ≤ -M := by
  subst hA
  have h1 : T * r ^ 2 * (δ / 4 * M) ≤ T * r ^ 2 * k :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  have h2 : 4 * L * (T * M) ≤ δ * r ^ 2 * (T * M) :=
    mul_le_mul_of_nonneg_right hrδ (mul_nonneg hT hM)
  nlinarith

/-- The rate estimate: the exponent is of order `-n ^ d`. -/
theorem Rate_of : Rate := by
  intro d hd δ hδ0 _hδ1
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = 4 * d ^ 2 * 4 ^ (d - 1) + 2 := ⟨_, rfl⟩
  refine ⟨⌈4 * (L : ℝ) / δ⌉₊ + 1, by omega, ?_⟩
  intro r hr
  have hr1 : 1 ≤ r := le_trans (by omega) hr
  have hrδ : 4 * (L : ℝ) ≤ δ * (r : ℝ) ^ 2 := by
    have h1 : 4 * (L : ℝ) / δ ≤ r := by
      have h0 := Nat.le_ceil (4 * (L : ℝ) / δ)
      have h2 : ((⌈4 * (L : ℝ) / δ⌉₊ : ℕ) : ℝ) ≤ r := by
        exact_mod_cast le_trans (Nat.le_succ _) hr
      linarith
    have h3 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      nlinarith
    rw [div_le_iff₀ hδ0] at h1
    nlinarith [mul_le_mul_of_nonneg_left h3 hδ0.le]
  have hLd : 8 * (d : ℝ) ≤ 4 * (L : ℝ) := by
    have h : 2 * d ≤ L := by
      have h1 : 1 ≤ 4 ^ (d - 1) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : d ≤ d ^ 2 := by nlinarith
      have h3 : 4 * d ^ 2 * 1 ≤ 4 * d ^ 2 * 4 ^ (d - 1) := Nat.mul_le_mul le_rfl h1
      rw [hL]; nlinarith
    have : ((2 * d : ℕ) : ℝ) ≤ L := by exact_mod_cast h
    push_cast at this
    linarith
  refine ⟨1 / (2 * ((r ^ (d + 2) + 1 : ℕ) : ℝ)) ^ d, by positivity,
    max (r ^ (d + 2) * (r ^ (d + 2) + 1)) ⌈8 * (d : ℝ) * ((r ^ (d + 2) : ℕ) : ℝ) / δ⌉₊, ?_⟩
  intro n hn
  have hn1 : r ^ (d + 2) * (r ^ (d + 2) + 1) ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : ⌈8 * (d : ℝ) * ((r ^ (d + 2) : ℕ) : ℝ) / δ⌉₊ ≤ n := le_trans (le_max_right _ _) hn
  have hm : r ^ (d + 2) ≤ n / (r ^ (d + 2) + 1) :=
    (Nat.le_div_iff_mul_le (by positivity)).2 hn1
  have hn3 : n ≤ 2 * (r ^ (d + 2) + 1) * (n / (r ^ (d + 2) + 1)) := by
    have h1 := Nat.div_add_mod n (r ^ (d + 2) + 1)
    have h2 := Nat.mod_lt n (show 0 < r ^ (d + 2) + 1 by omega)
    have h3 : 1 ≤ n / (r ^ (d + 2) + 1) := le_trans (Nat.one_le_pow _ _ hr1) hm
    have h4 := Nat.mul_le_mul (le_refl (r ^ (d + 2) + 1)) h3
    nlinarith
  have hcore := rate_core_nat d r n hd hr1 hm
  rw [← hL] at hcore
  have hexp : d * (d + 1) = (d + 2) * (d - 1) + 2 := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  dsimp only
  constructor
  · apply rate_claim1 d r n δ hd hr1 hδ0 (by linarith)
    have h0 := Nat.le_ceil (8 * (d : ℝ) * ((r ^ (d + 2) : ℕ) : ℝ) / δ)
    have h' : ((⌈8 * (d : ℝ) * ((r ^ (d + 2) : ℕ) : ℝ) / δ⌉₊ : ℕ) : ℝ) ≤ n := by
      exact_mod_cast hn2
    rw [div_le_iff₀ hδ0] at h0
    nlinarith [mul_le_mul_of_nonneg_right h' hδ0.le]
  · refine le_trans (rate_ennreal_step _ _ _ _ _) ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    generalize n / (r ^ (d + 2) + 1) = m at hcore hn3 ⊢
    have hcoreR : 2 * (d : ℝ) * ((d * (m + r ^ (d + 2)) * n ^ (d - 1) : ℕ) : ℝ)
        + 2 * ((m ^ d : ℕ) : ℝ)
        ≤ (L : ℝ) * ((r ^ ((d + 2) * (d - 1)) : ℕ) : ℝ) * ((m ^ d : ℕ) : ℝ) := by
      exact_mod_cast hcore
    have hA : ((r ^ (d * (d + 1)) : ℕ) : ℝ)
        = ((r ^ ((d + 2) * (d - 1)) : ℕ) : ℝ) * (r : ℝ) ^ 2 := by
      rw [hexp, pow_add]; push_cast; ring
    have hk : δ / 4 * ((m ^ d : ℕ) : ℝ) ≤ (⌈δ / 4 * (m : ℝ) ^ d⌉₊ : ℝ) := by
      push_cast; exact Nat.le_ceil _
    have hstep := rate_real_step _ _ _ _ _ _ _ _ _ hcoreR hA hrδ hk (by positivity)
      (by positivity)
    have hc : 1 / (2 * ((r ^ (d + 2) + 1 : ℕ) : ℝ)) ^ d * (n : ℝ) ^ d ≤ ((m ^ d : ℕ) : ℝ) := by
      have h1 : (n : ℝ) ≤ 2 * ((r ^ (d + 2) + 1 : ℕ) : ℝ) * m := by exact_mod_cast hn3
      have h2 : (0 : ℝ) < 2 * ((r ^ (d + 2) + 1 : ℕ) : ℝ) := by positivity
      have h3 : (n : ℝ) / (2 * ((r ^ (d + 2) + 1 : ℕ) : ℝ)) ≤ m := by
        rw [div_le_iff₀ h2]; linarith
      calc 1 / (2 * ((r ^ (d + 2) + 1 : ℕ) : ℝ)) ^ d * (n : ℝ) ^ d
          = ((n : ℝ) / (2 * ((r ^ (d + 2) + 1 : ℕ) : ℝ))) ^ d := by rw [div_pow]; ring
        _ ≤ (m : ℝ) ^ d := pow_le_pow_left₀ (by positivity) h3 d
        _ = ((m ^ d : ℕ) : ℝ) := by push_cast; ring
    linarith

end Th

end ArwStacks
