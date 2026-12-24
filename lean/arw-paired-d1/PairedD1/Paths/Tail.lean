/-
The bound at all inputs at once around one affine function. The plane of inputs is covered by the
boxes of radius `h = (y - x) q (y - x)` at the points of a square lattice; the box with index
`(i, j)` is taken at the confidence `t + 2 log (1 + |i|) + 2 log (1 + |j|)`, and the
probabilities are summed over the lattice.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

/-- The weight of one coordinate of the lattice. -/
private noncomputable def TailPiece_weight (i : ℤ) : ℝ := 1 / (1 + |(i : ℝ)|) ^ 2

private lemma TailPiece_weight_nonneg (i : ℤ) : 0 ≤ TailPiece_weight i := by
  unfold TailPiece_weight
  positivity

private lemma TailPiece_weight_summable : Summable TailPiece_weight := by
  have h : Summable fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine summable_int_iff_summable_nat_and_neg.2 ⟨h.congr fun n => ?_, h.congr fun n => ?_⟩
  · simp [TailPiece_weight, add_comm]
  · simp [TailPiece_weight, add_comm]

/-- The index of the box that contains a point at distance `d` from the centre. -/
private lemma TailPiece_index (d h : ℝ) (hh : 0 < h) :
    |d - h * ⌊d / h⌋| ≤ h ∧ 1 + |((⌊d / h⌋ : ℤ) : ℝ)| ≤ 2 + |d| / h := by
  have h1 := Int.floor_le (d / h)
  have h2 := Int.lt_floor_add_one (d / h)
  have e : h * (d / h) = d := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 hh.le
  have h4 := mul_lt_mul_of_pos_left h2 hh
  rw [e] at h3
  rw [e, mul_add, mul_one] at h4
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · have h5 : |d / h| = |d| / h := by rw [abs_div, abs_of_pos hh]
    have h6 := le_abs_self (d / h)
    have h7 := neg_abs_le (d / h)
    have h8 : |((⌊d / h⌋ : ℤ) : ℝ)| ≤ |d / h| + 1 := by
      rw [abs_le]
      constructor <;> linarith
    linarith

theorem TailPiece_holds : TailPiece := by
  intro Ω _ P _ F G q κ hB
  obtain ⟨C₀, hC₀, hbox⟩ := hB.boxTail
  set W : ℝ := ∑' i, TailPiece_weight i with hW
  have hW0 : 0 ≤ W := tsum_nonneg TailPiece_weight_nonneg
  refine ⟨max (4 * C₀) (W * W), lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro x y hxy α γ t ht
  set C : ℝ := max (4 * C₀) (W * W) with hC
  have hlen : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (by exact_mod_cast hxy)
  have hq : 0 < q ((y : ℝ) - x) := hB.q_pos _ hlen
  set h : ℝ := ((y : ℝ) - x) * q ((y : ℝ) - x) with hh
  have hh0 : 0 < h := mul_pos hlen hq
  set τ : ℤ × ℤ → ℝ := fun p =>
    t + 2 * Real.log (1 + |(p.1 : ℝ)|) + 2 * Real.log (1 + |(p.2 : ℝ)|) with hτ
  set E : ℤ × ℤ → Set Ω := fun p => {ω | ∃ a c : ℝ, |a - (α + h * p.1)| ≤ h ∧
    |c - (γ + h * p.2)| ≤ h ∧ C₀ * τ p * q ((y : ℝ) - x) < bigger (resid F G x y a c ω)} with hE
  have hlog : ∀ i : ℤ, 0 ≤ Real.log (1 + |(i : ℝ)|) := fun i =>
    Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg _))
  have hτ1 : ∀ p, 1 ≤ τ p := fun p => by
    have h1 := hlog p.1
    have h2 := hlog p.2
    simp only [hτ]
    linarith
  have hcover : {ω | ∃ a c : ℝ, C * q ((y : ℝ) - x) *
      (t + Real.log (2 + (|a - α| + |c - γ|) / h)) < bigger (resid F G x y a c ω)}
      ⊆ ⋃ p, E p := by
    rintro ω ⟨a, c, hac⟩
    obtain ⟨ha1, ha2⟩ := TailPiece_index (a - α) h hh0
    obtain ⟨hc1, hc2⟩ := TailPiece_index (c - γ) h hh0
    refine mem_iUnion.2 ⟨(⌊(a - α) / h⌋, ⌊(c - γ) / h⌋), a, c, ?_, ?_, lt_of_le_of_lt ?_ hac⟩
    · rwa [← sub_sub]
    · rwa [← sub_sub]
    set L : ℝ := 2 + (|a - α| + |c - γ|) / h with hL
    have hbase : (2 : ℝ) ≤ L := le_add_of_nonneg_right (by positivity)
    have hLa : 2 + |a - α| / h ≤ L := by
      simp only [hL]
      gcongr
      exact le_add_of_nonneg_right (abs_nonneg _)
    have hLc : 2 + |c - γ| / h ≤ L := by
      simp only [hL]
      gcongr
      exact le_add_of_nonneg_left (abs_nonneg _)
    have hl1 := Real.log_le_log (by positivity) (ha2.trans hLa)
    have hl2 := Real.log_le_log (by positivity) (hc2.trans hLc)
    have hl0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have hτle : τ (⌊(a - α) / h⌋, ⌊(c - γ) / h⌋) ≤ 4 * (t + Real.log L) := by
      simp only [hτ]
      linarith
    have h0 : 0 ≤ t + Real.log L := by linarith
    calc C₀ * τ (⌊(a - α) / h⌋, ⌊(c - γ) / h⌋) * q ((y : ℝ) - x)
        ≤ C₀ * (4 * (t + Real.log L)) * q ((y : ℝ) - x) := by gcongr
      _ = 4 * C₀ * q ((y : ℝ) - x) * (t + Real.log L) := by ring
      _ ≤ C * q ((y : ℝ) - x) * (t + Real.log L) := by
        gcongr
        exact le_max_left _ _
  have hexp : ∀ p : ℤ × ℤ, Real.exp (-τ p)
      = Real.exp (-t) * (TailPiece_weight p.1 * TailPiece_weight p.2) := by
    intro p
    have hw : ∀ i : ℤ, Real.exp (-(2 * Real.log (1 + |(i : ℝ)|))) = TailPiece_weight i := by
      intro i
      have hi : (0 : ℝ) < 1 + |(i : ℝ)| := by positivity
      have h2 : (2 : ℝ) * Real.log (1 + |(i : ℝ)|) = Real.log ((1 + |(i : ℝ)|) ^ 2) := by
        rw [Real.log_pow]
        norm_num
      rw [h2, Real.exp_neg, Real.exp_log (pow_pos hi 2), TailPiece_weight, one_div]
    rw [← hw, ← hw, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [hτ]
    ring
  have hsum : Summable fun p : ℤ × ℤ => TailPiece_weight p.1 * TailPiece_weight p.2 :=
    TailPiece_weight_summable.mul_of_nonneg TailPiece_weight_summable
      TailPiece_weight_nonneg TailPiece_weight_nonneg
  have htsum : ∑' p : ℤ × ℤ, TailPiece_weight p.1 * TailPiece_weight p.2 = W * W :=
    (TailPiece_weight_summable.tsum_mul_tsum TailPiece_weight_summable hsum).symm
  calc P {ω | ∃ a c : ℝ, C * q ((y : ℝ) - x) *
        (t + Real.log (2 + (|a - α| + |c - γ|) / h)) < bigger (resid F G x y a c ω)}
      ≤ P (⋃ p, E p) := measure_mono hcover
    _ ≤ ∑' p, P (E p) := measure_iUnion_le _
    _ ≤ ∑' p : ℤ × ℤ,
        ENNReal.ofReal (Real.exp (-t) * (TailPiece_weight p.1 * TailPiece_weight p.2)) := by
      refine ENNReal.tsum_le_tsum fun p => ?_
      rw [← hexp]
      exact hbox x y hxy (α + h * p.1) (γ + h * p.2) (τ p) (hτ1 p)
    _ = ENNReal.ofReal (Real.exp (-t) * (W * W)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg (TailPiece_weight_nonneg _) (TailPiece_weight_nonneg _)))
        (hsum.mul_left _), tsum_mul_left, htsum]
    _ ≤ ENNReal.ofReal (C * Real.exp (-t)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_nonneg _)

end ArwHyper.Paths
