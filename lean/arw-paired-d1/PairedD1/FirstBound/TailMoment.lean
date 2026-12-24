/-
A variable with an exponential tail beyond `a` on the scale `b` has fourth moment at most a
numerical multiple of `(a + b) ^ 4`.
-/
import PairedD1.Common.ModelMeasure
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace ArwHyper

/-- No measurability of `X` is used. -/
theorem Lib_Tail_fourth : ∃ c : ℝ, 1 ≤ c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ), (∀ ω, 0 ≤ X ω) → ∀ a b : ℝ, 0 ≤ a → 0 < b →
    (∀ t : ℝ, 1 ≤ t → μ {ω | a + b * t < X ω} ≤ ENNReal.ofReal (Real.exp (-t))) →
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂μ ≤ ENNReal.ofReal ((c * (a + b)) ^ 4) := by
  set w : ℕ → ℝ := fun k => ((k : ℝ) + 2) ^ 4 * Real.exp (-((k : ℝ) + 1)) with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => by positivity
  have hsum : Summable w := by
    have h0 : Summable fun n : ℕ => (n : ℝ) ^ 4 * Real.exp (-1 * n) :=
      Real.summable_pow_mul_exp_neg_nat_mul 4 one_pos
    have h1 := ((summable_nat_add_iff 2).2 h0).mul_left (Real.exp 1)
    refine h1.congr fun k => ?_
    rw [hw]
    push_cast
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hS0 : 0 ≤ ∑' k, w k := tsum_nonneg hw0
  refine ⟨1 + ∑' k, w k, by linarith, ?_⟩
  intro Ω _ μ _ X hX a b ha hb htail
  have hab : 0 < a + b := by linarith
  set T : ℕ → Set Ω := fun k => toMeasurable μ {ω | a + b * ((k : ℝ) + 1) < X ω} with hT
  set v : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((a + b * ((k : ℝ) + 2)) ^ 4) with hv
  have hpt : ∀ ω, ENNReal.ofReal (X ω ^ 4)
      ≤ ENNReal.ofReal ((a + b) ^ 4) + ∑' k, (T k).indicator (fun _ => v k) ω := by
    intro ω
    by_cases h : X ω ≤ a + b
    · exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hX ω) h 4)).trans le_self_add
    · replace h := not_le.1 h
      set y : ℝ := (X ω - a) / b with hy
      have hyb : b * y = X ω - a := mul_div_cancel₀ _ hb.ne'
      have hy1 : 1 < y := by rw [hy, lt_div_iff₀ hb]; linarith
      have hj : 2 ≤ ⌈y⌉₊ := by
        have : 1 < ⌈y⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hy1)
        omega
      set k : ℕ := ⌈y⌉₊ - 2 with hk
      have hk2 : (k : ℝ) + 2 = ⌈y⌉₊ := by
        have : k + 2 = ⌈y⌉₊ := by omega
        exact_mod_cast this
      have h1 : y ≤ (k : ℝ) + 2 := hk2 ▸ Nat.le_ceil y
      have h2 : (k : ℝ) + 1 < y := by
        have h3 := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
        linarith
      have hmem : ω ∈ T k := by
        refine subset_toMeasurable μ _ ?_
        change a + b * ((k : ℝ) + 1) < X ω
        have := mul_lt_mul_of_pos_left h2 hb
        linarith
      have h3 : ENNReal.ofReal (X ω ^ 4) ≤ (T k).indicator (fun _ => v k) ω := by
        rw [Set.indicator_of_mem hmem]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hX ω) ?_ 4)
        have := mul_le_mul_of_nonneg_left h1 hb.le
        linarith
      exact (h3.trans (ENNReal.le_tsum (f := fun k => (T k).indicator (fun _ => v k) ω) k)).trans
        le_add_self
  have hTm : ∀ k, MeasurableSet (T k) := fun k => measurableSet_toMeasurable _ _
  have hterm : ∀ k, ∫⁻ ω, (T k).indicator (fun _ => v k) ω ∂μ
      ≤ ENNReal.ofReal ((a + b) ^ 4 * w k) := by
    intro k
    rw [lintegral_indicator_const (hTm k), hT]
    dsimp only
    rw [measure_toMeasurable]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    refine (mul_le_mul' le_rfl (htail _ hk1)).trans ?_
    rw [hv]
    dsimp only
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : a + b * ((k : ℝ) + 2) ≤ (a + b) * ((k : ℝ) + 2) := by
      have h2 : a * 1 ≤ a * ((k : ℝ) + 2) := mul_le_mul_of_nonneg_left (by linarith) ha
      linarith
    have h3 := pow_le_pow_left₀ (show 0 ≤ a + b * ((k : ℝ) + 2) by positivity) h1 4
    refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans_eq ?_
    rw [hw, mul_pow, mul_assoc]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun k => (measurable_const.indicator (hTm k)).aemeasurable]
  refine (add_le_add le_rfl (ENNReal.tsum_le_tsum hterm)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by positivity) (hw0 k))
    (hsum.mul_left _), tsum_mul_left, ← ENNReal.ofReal_add (by positivity)
    (mul_nonneg (by positivity) hS0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 + ∑' k, w k ≤ (1 + ∑' k, w k) ^ 4 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (a + b) ^ 4 by positivity)
  rw [mul_pow, mul_comm ((1 + ∑' k, w k) ^ 4)]
  linarith

end ArwHyper
