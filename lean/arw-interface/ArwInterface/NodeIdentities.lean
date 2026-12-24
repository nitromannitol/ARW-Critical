/-
The decomposition of the rescaled odometer. For every sample, the interpolated centred odometer
equals twice the pinned path of the partial sums of the signs, minus twice the pinned path of the
integrated additions, minus the interpolated signs, plus the interpolated remainder. Both sides
are interpolations, so it is enough to compare their values at the nodes, and there the identity
is the definition of the remainder.
-/
import ArwInterface.SpatialModel
import ArwInterface.SpatialPieces

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace ArwInterface

open Process

/-- The interpolation only depends on the values at the nodes `0, ..., n + 1`. -/
private lemma interp_congr (n : ℕ) {v w : ℕ → ℝ} (h : ∀ i ≤ n + 1, v i = w i) :
    interp n v = interp n w := by
  ext x
  simp only [interp, ContinuousMap.coe_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (by simp only [Finset.mem_range] at hi; omega)]

/-- A linear combination of interpolations is the interpolation of the combination. -/
private lemma interp_comb (n : ℕ) (p q r t : ℕ → ℝ) (x : I) :
    2 * interp n p x - 2 * interp n q x - interp n r x + interp n t x
      = interp n (fun i => 2 * p i - 2 * q i - r i + t i) x := by
  simp only [interp, ContinuousMap.coe_mk, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Pinning the end of an interpolation subtracts the linear function with the same value at
`1`, so the result is the interpolation of the pinned node values. -/
private lemma pinEnd_interp (hlin : InterpLinearity) (hint : InterpIsLinear) (n : ℕ)
    (v : ℕ → ℝ) (x : I) :
    pinEnd (interp n v) x
      = interp n (fun i => v i - (i : ℝ) / ((n : ℝ) + 1) * v (n + 1)) x := by
  have h1 : interp n v 1 = v (n + 1) := by
    rw [hint n v n le_rfl 1 (by simp) (by simp)]
    simp
  have h2 := (hlin n v (fun i => (i : ℝ) / ((n : ℝ) + 1) * v (n + 1)) (-1) x).1
  rw [(hlin n v v (v (n + 1)) x).2] at h2
  have e : (fun i : ℕ => v i - (i : ℝ) / ((n : ℝ) + 1) * v (n + 1))
      = fun i => v i + (-1) * ((i : ℝ) / ((n : ℝ) + 1) * v (n + 1)) := by
    funext i; ring
  show interp n v x - (x : ℝ) * interp n v 1 = _
  rw [h1, e, h2]
  ring

/-- A sum over `1, ..., min k n` as a sum over `1, ..., n` with an indicator. -/
private lemma sum_Icc_min (f : ℕ → ℝ) (k n : ℕ) :
    ∑ j ∈ Finset.Icc 1 (min k n), f j = ∑ j ∈ Finset.Icc 1 n, if j ≤ k then f j else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_Icc, Finset.mem_filter]
  omega

/-- Summing the partial sums of the first `i` sites weights the value at `j` with `(i - j)⁺`. -/
private lemma sum_partial (h : ℕ → ℝ) (n : ℕ) :
    ∀ i ≤ n + 1, ∑ k ∈ Finset.range i, ∑ j ∈ Finset.Icc 1 (min k n), h j
      = ∑ j ∈ Finset.Icc 1 n, ((i - j : ℕ) : ℝ) * h j := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [Finset.sum_range_succ, ih (by omega), sum_Icc_min, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases le_or_gt j i with hj | hj
    · rw [ite_eq_left hj, show i + 1 - j = i - j + 1 by omega]
      push_cast
      ring
    · rw [ite_eq_right (by omega), show i + 1 - j = 0 by omega, show i - j = 0 by omega]
      simp

/-- The Green function of the segment: `G_ij = 2 (i (L - j) / L - (i - j)⁺)`. -/
private lemma G_eq (n i j : ℕ) :
    G n i j = 2 * ((i : ℝ) * ((n : ℝ) + 1 - j) / ((n : ℝ) + 1) - ((i - j : ℕ) : ℝ)) := by
  unfold G
  have hL : (n : ℝ) + 1 ≠ 0 := by positivity
  rcases le_total j i with h | h
  · rw [min_eq_right (by exact_mod_cast h), max_eq_left (by exact_mod_cast h), Nat.cast_sub h]
    field_simp
    ring
  · rw [min_eq_left (by exact_mod_cast h), max_eq_right (by exact_mod_cast h),
      Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    ring

/-- The additions enter the node `i` through twice the pinned sum of their partial sums. -/
private lemma sum_G (n i : ℕ) (h : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 n, G n i j * h j
      = -2 * (∑ j ∈ Finset.Icc 1 n, ((i - j : ℕ) : ℝ) * h j
        - (i : ℝ) / ((n : ℝ) + 1) * ∑ j ∈ Finset.Icc 1 n, ((n + 1 - j : ℕ) : ℝ) * h j) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n + 1 := by simp only [Finset.mem_Icc] at hj; omega
  rw [G_eq, Nat.cast_sub hj']
  push_cast
  ring

/-- The signs enter the node `i` through twice their pinned partial sum, minus the sign at `i`. -/
private lemma sum_a (n i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 n, a n i j * f j
      = 2 * ∑ j ∈ Finset.Icc 1 i, f j - f i
        - 2 * (i : ℝ) / ((n : ℝ) + 1) * ∑ j ∈ Finset.Icc 1 n, f j := by
  have e1 : ∑ j ∈ Finset.Icc 1 i, f j = ∑ j ∈ Finset.Icc 1 n, if j ≤ i then f j else 0 := by
    rw [← sum_Icc_min, min_eq_left h2]
  have e2 : f i = ∑ j ∈ Finset.Icc 1 n, if j = i then f j else 0 := by
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.2 ⟨h1, h2⟩)]
  rw [e1, e2]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [a]
  split_ifs <;> first | omega | ring

/-- `n ^ (3/2) = √n · n`. -/
private lemma rpow_three_halves (n : ℕ) : (n : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt n * n := by
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
    Real.rpow_add' (Nat.cast_nonneg n) (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

/-- The decomposition of the rescaled odometer into the pinned sum of the signs, the pinned
integral of the additions, and two corrections. It holds for every sample. -/
theorem nodeIdentities_of_interp : InterpLinearity → InterpIsLinear → NodeIdentities := by
  intro hlin hint Φ n hn ω
  ext x
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul, sPath, iPath, pinEnd_interp hlin hint, mErr, rErr, interp_comb, Yproc]
  refine congrArg (fun f : C(I, ℝ) => f x) (interp_congr n fun i hi => ?_)
  have hL : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · simp [scaled, sNode]
  rcases (show i = n + 1 ∨ i ≤ n by omega) with rfl | h2
  · have e : ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) = 1 := by
      push_cast
      exact div_self hL.ne'
    rw [e]
    simp [scaled]
  have hmem : i ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨h1, h2⟩
  simp only [bNode, ← Finset.sum_div]
  rw [sum_partial _ n i hi, sum_partial _ n (n + 1) le_rfl, scaled,
    ite_eq_left (show 1 ≤ i ∧ i ≤ n from ⟨h1, h2⟩),
    ite_eq_left hmem, ite_eq_left hmem]
  simp only [sNode, Process.R, Process.Y, Process.uR, m]
  rw [min_eq_left h2, min_eq_right (by omega : n ≤ n + 1), sum_G n i, sum_a n i h1 h2,
    rpow_three_halves]
  ring

end ArwInterface
