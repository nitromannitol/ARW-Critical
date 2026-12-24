import PairedD1.Common.ModelMeasure
import PairedD1.Variance.CutPosition

/-!
Comparison of the current interval with an independent sample whose right input is moved left by
`3 m E`, where `E = C sqrt m Log` (step 2 in the proof of `hyperuniformity:le:rough`, used again
at line 1704 as `H_0 (z - 3 m E) >= H (z) - 5 E`).
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

/-- Inputs of size a power of `Log` have logarithm at most a multiple of `Log`. -/
theorem compare_log {M Λ x y : ℝ} {A : ℕ} (hM : 1 ≤ M) (hΛ : 1 ≤ Λ) (hx : |x| ≤ M * Λ ^ A)
    (hy : |y| ≤ M * Λ ^ A) :
    Real.log (2 + |x| + |y|) ≤ (Real.log (2 + 2 * M) + A) * Λ := by
  have hΛA : 1 ≤ Λ ^ A := one_le_pow₀ hΛ
  have h1 : 2 + |x| + |y| ≤ (2 + 2 * M) * Λ ^ A := by nlinarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h2
  have h3 : Real.log Λ ≤ Λ := by
    have := Real.log_le_sub_one_of_pos (show 0 < Λ by linarith)
    linarith
  have h4 : 0 ≤ Real.log (2 + 2 * M) := Real.log_nonneg (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) A)
  nlinarith [le_mul_of_one_le_right h4 hΛ]

/-- On the good event the residuals at inputs of size a power of `Log` are at most `E`. -/
theorem compare_res (K : ℝ) (hK : 0 < K) (M : ℝ) (hM : 1 ≤ M) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∀ m : ℚ, ∀ B : MapData, GoodAt K k m B →
      ∀ x y : ℝ, |x| ≤ M * Lg k ^ A → |y| ≤ M * Lg k ^ A →
      bigger (residD m B x y) ≤ C * Real.sqrt m * Lg k := by
  have h0 : 0 ≤ Real.log (2 + 2 * M) := Real.log_nonneg (by linarith)
  refine ⟨K * (1 + (Real.log (2 + 2 * M) + A)), by positivity, fun k hk m B hB x y hx hy => ?_⟩
  have hΛ := goodEvent_one_le_Lg hk
  have hl := compare_log hM hΛ hx hy
  refine (hB x y).trans ?_
  have h1 : 0 ≤ K * Real.sqrt m := mul_nonneg hK.le (Real.sqrt_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left
    (show Lg k + Real.log (2 + |x| + |y|) ≤ (1 + (Real.log (2 + 2 * M) + A)) * Lg k by
      linarith) h1
  linarith

/-- `E` is small for large `k`. -/
theorem compare_small (T : ℚ) (hT : 0 < T) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop, 9 * (T : ℝ) * (C * Real.sqrt (stepLen T k) * Lg k) ≤ 1 := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨N, hN⟩ := exists_nat_ge (36 * (T : ℝ) * C * Real.sqrt T)
  filter_upwards [eventually_ge_atTop (max N 2)] with k hk
  have hk2 : 2 ≤ k := le_of_max_le_right hk
  have hkN : (36 * (T : ℝ) * C * Real.sqrt T) ≤ k :=
    hN.trans (by exact_mod_cast le_of_max_le_left hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs : Real.sqrt (stepLen T k) = Real.sqrt T / (k : ℝ) ^ 2 := by
    have e : ((stepLen T k : ℚ) : ℝ) = (T : ℝ) / ((k : ℝ) ^ 2) ^ 2 := by
      unfold stepLen
      push_cast
      ring
    rw [e, Real.sqrt_div hTr.le, Real.sqrt_sq (by positivity)]
  have hL : Lg k ≤ 4 * k := by
    unfold Lg
    rw [Real.log_pow]
    push_cast
    have := Real.log_le_sub_one_of_pos hk0
    linarith
  have hL0 : 0 ≤ Lg k := le_trans zero_le_one (goodEvent_one_le_Lg hk2)
  rw [hs]
  have h1 : 9 * (T : ℝ) * (C * (Real.sqrt T / (k : ℝ) ^ 2) * Lg k)
      ≤ 9 * (T : ℝ) * (C * (Real.sqrt T / (k : ℝ) ^ 2) * (4 * k)) := by
    have : 0 ≤ C * (Real.sqrt T / (k : ℝ) ^ 2) := by positivity
    gcongr
  refine h1.trans ?_
  have h2 : 9 * (T : ℝ) * (C * (Real.sqrt T / (k : ℝ) ^ 2) * (4 * k))
      = (36 * (T : ℝ) * C * Real.sqrt T) / k := by
    field_simp
    ring
  rw [h2, div_le_one hk0]
  exact hkN

/-- The two inequalities on the short interval: with residuals at most `E` in both samples, moving
the right input left by `3 m E` raises the right response by `E` and lowers the left one by at
most `5 E`. -/
theorem compare_short {m : ℚ} (hm : 0 < m) {E x y : ℝ} {B B' : MapData}
    (h : bigger (residD m B x y) ≤ E) (h' : bigger (residD m B' x (y - 3 * m * E)) ≤ E) :
    (B.ev x y).1 + E ≤ (B'.ev x (y - 3 * m * E)).1 ∧
      (B.ev x y).2 - 5 * E ≤ (B'.ev x (y - 3 * m * E)).2 := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  unfold bigger residD at h h'
  obtain ⟨h1, h2⟩ := max_le_iff.mp h
  obtain ⟨h3, h4⟩ := max_le_iff.mp h'
  have e1 : (x - (y - 3 * m * E)) / m = (x - y) / m + 3 * E := by
    field_simp
    ring
  have e2 : (y - 3 * m * E - x) / m = (y - x) / m - 3 * E := by
    field_simp
    ring
  simp only [e1, e2] at h3 h4
  have a1 := (abs_le.mp h1).2
  have a2 := (abs_le.mp h2).2
  have a3 := (abs_le.mp h3).1
  have a4 := (abs_le.mp h4).1
  constructor <;> linarith

/-- `H_0 (z - 3 m E) >= H (z) - 5 E` when the preceding part `P` is present. The constant in `E` can
be taken arbitrarily large. -/
theorem compare_glued (T : ℚ) (hT : 0 < T) (K : ℝ) (hK : 0 < K) (A : ℕ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C₂ : ℝ, C₁ ≤ C₂ →
      ∀ᶠ k : ℕ in atTop, ∀ t : ℚ, stepLen T k ≤ t → t + stepLen T k ≤ T →
      ∀ P B B' : MapData, GoodAt K k t P → GoodAt K k (stepLen T k) B →
      GoodAt K k (stepLen T k) B' → GoodAt K k (t + stepLen T k) (glue P B) →
      cutPosition_path2 P B → cutPosition_glue2 P B' → ∀ a z : ℝ, |a| ≤ Lg k ^ A → |z| ≤ Lg k ^ A →
      ((glue P B).ev a z).2 - 5 * (C₂ * Real.sqrt (stepLen T k) * Lg k)
        ≤ ((glue P B').ev a
          (z - 3 * (stepLen T k) * (C₂ * Real.sqrt (stepLen T k) * Lg k))).2 := by
  obtain ⟨C3, hC3, hcut⟩ := cutPosition_left T hT K hK.le
  set M : ℝ := 3 * C3 + 2 with hMdef
  have hM : 1 ≤ M := by linarith
  obtain ⟨C1, hC1, hres⟩ := compare_res K hK M hM (max A 1)
  refine ⟨C1, hC1, fun C2 h12 => ?_⟩
  have hC2 : 0 < C2 := hC1.trans_le h12
  filter_upwards [eventually_ge_atTop 2, compare_small T hT C2 hC2] with k hk hsm t hmt htm
    P B B' hP hB hB' hW hpath hglue a z ha hz
  have hΛ := goodEvent_one_le_Lg hk
  have hm : 0 < stepLen T k := by
    unfold stepLen
    have : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    positivity
  have hmr : (0 : ℝ) < stepLen T k := by exact_mod_cast hm
  set m := stepLen T k with hmdef
  set E := C2 * Real.sqrt m * Lg k with hEdef
  have hE : 0 < E := by
    have : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmr
    have : 0 < Lg k := by linarith
    positivity
  obtain ⟨r, s, p1, p2, p3, _, p5, _, p7, _⟩ := hpath a z
  have hpowA : Lg k ^ A ≤ Lg k ^ (max A 1) := pow_le_pow_right₀ hΛ (le_max_left _ _)
  have hpow1 : Lg k ≤ Lg k ^ (max A 1) := le_self_pow₀ hΛ (by omega)
  have hpow0 : 1 ≤ Lg k ^ (max A 1) := one_le_pow₀ hΛ
  have hr : |r| ≤ M * Lg k ^ (max A 1) := by
    have h := hcut k hk t (t + m) (hm.trans_le hmt) (by linarith) htm P (glue P B) hP hW
      a z r p1 p2
    have h2 : C3 * (Lg k + |a| + |z|) ≤ C3 * (3 * Lg k ^ (max A 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC3.le
    nlinarith
  have hmT : (m : ℝ) ≤ T := by
    have h : m ≤ T := by linarith [hm.trans_le hmt]
    exact_mod_cast h
  have h3mE : 3 * (m : ℝ) * E ≤ 1 := by
    have h1 : 3 * (m : ℝ) * E ≤ 9 * (T : ℝ) * E := by
      have : (0 : ℝ) ≤ T := by exact_mod_cast hT.le
      exact mul_le_mul_of_nonneg_right (by linarith) hE.le
    exact h1.trans hsm
  have h3mE0 : 0 ≤ 3 * (m : ℝ) * E := by positivity
  have hz1 : |z| ≤ M * Lg k ^ (max A 1) := by nlinarith
  have hz2 : |z - 3 * m * E| ≤ M * Lg k ^ (max A 1) := by
    have h := abs_sub z (3 * m * E)
    rw [abs_of_nonneg h3mE0] at h
    nlinarith
  have hEE : C1 * Real.sqrt m * Lg k ≤ E := by
    have : 0 ≤ Lg k := by linarith
    rw [hEdef]
    gcongr
  obtain ⟨s1, s2⟩ := compare_short hm ((hres k hk m B hB r z hr hz1).trans hEE)
    ((hres k hk m B' hB' r (z - 3 * m * E) hr hz2).trans hEE)
  have hpos : 0 < (P.ev a r).2 + (B'.ev r (z - 3 * m * E)).1 := by linarith
  have hg := (hglue a (z - 3 * m * E) r hpos).2
  linarith

/-- `H_0 (z - 3 m E) >= H (z) - 5 E` when the preceding part is empty. -/
theorem compare_first (T : ℚ) (hT : 0 < T) (K : ℝ) (hK : 0 < K) (A : ℕ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C₂ : ℝ, C₁ ≤ C₂ → ∀ᶠ k : ℕ in atTop, stepLen T k ≤ T →
      ∀ B B' : MapData, GoodAt K k (stepLen T k) B → GoodAt K k (stepLen T k) B' →
      ∀ a z : ℝ, |a| ≤ Lg k ^ A → |z| ≤ Lg k ^ A →
      (B.ev a z).2 - 5 * (C₂ * Real.sqrt (stepLen T k) * Lg k)
        ≤ (B'.ev a (z - 3 * (stepLen T k) * (C₂ * Real.sqrt (stepLen T k) * Lg k))).2 := by
  obtain ⟨C1, hC1, hres⟩ := compare_res K hK 2 (by norm_num) A
  refine ⟨C1, hC1, fun C2 h12 => ?_⟩
  have hC2 : 0 < C2 := hC1.trans_le h12
  filter_upwards [eventually_ge_atTop 2, compare_small T hT C2 hC2] with k hk hsm hmT
    B B' hB hB' a z ha hz
  have hΛ := goodEvent_one_le_Lg hk
  have hm : 0 < stepLen T k := by
    unfold stepLen
    have : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    positivity
  have hmr : (0 : ℝ) < stepLen T k := by exact_mod_cast hm
  set m := stepLen T k with hmdef
  set E := C2 * Real.sqrt m * Lg k with hEdef
  have hE : 0 ≤ E := by
    have : 0 ≤ Lg k := by linarith
    positivity
  have hmTr : (m : ℝ) ≤ T := by exact_mod_cast hmT
  have h3mE : 3 * (m : ℝ) * E ≤ 1 := by
    have h1 : 3 * (m : ℝ) * E ≤ 9 * (T : ℝ) * E := by
      have : (0 : ℝ) ≤ T := by exact_mod_cast hT.le
      exact mul_le_mul_of_nonneg_right (by linarith) hE
    exact h1.trans hsm
  have h3mE0 : 0 ≤ 3 * (m : ℝ) * E := by positivity
  have hpow0 : 1 ≤ Lg k ^ A := one_le_pow₀ hΛ
  have ha1 : |a| ≤ 2 * Lg k ^ A := by linarith
  have hz1 : |z| ≤ 2 * Lg k ^ A := by linarith
  have hz2 : |z - 3 * m * E| ≤ 2 * Lg k ^ A := by
    have h := abs_sub z (3 * m * E)
    rw [abs_of_nonneg h3mE0] at h
    linarith
  have hEE : C1 * Real.sqrt m * Lg k ≤ E := by
    have : 0 ≤ Lg k := by linarith
    rw [hEdef]
    gcongr
  exact (compare_short hm ((hres k hk m B hB a z ha1 hz1).trans hEE)
    ((hres k hk m B' hB' a (z - 3 * m * E) ha1 hz2).trans hEE)).2

end ArwHyper.Variance
