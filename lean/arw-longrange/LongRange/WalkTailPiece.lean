/-
The mass of the power-law step law outside the ball of radius `ρ ≥ 1` is of order `ρ^(-α)`,
uniformly for `0 < α ≤ 1/4`.

The proof splits the lattice into the cosets of the sublattice `m ℤ^d`, where `m` is an integer
comparable to `ρ`: every point is `m q + r` with `r` in the box `[0, m)^d`. Points outside the ball
are compared with the point `q`, whose weight is comparable to `m^(d + α)` times the weight of the
original point; summing over the `m^d` residues gives `m^(-α)` times the full sum of the weights,
which is the inverse of the normalizing constant.
-/
import LongRange.ShortPieces
import LongRange.SplitBase
import LongRange.WalkShells
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short

open WalkShells

variable {d : ℕ}

/-! ## Cosets of the sublattice `n ℤ^d` -/

/-- The lattice point `n q + r`. -/
private def wtBlk (n : ℕ) (q : Site d) (r : Fin d → Fin n) : Site d :=
  fun i => q i * n + ((r i : ℕ) : ℤ)

/-- The residue `r` as a lattice point. -/
private def wtRem {n : ℕ} (r : Fin d → Fin n) : Site d := fun i => ((r i : ℕ) : ℤ)

/-- Twice a lattice point. -/
private def wtDbl (q : Site d) : Site d := fun i => 2 * q i

/-- A lattice point as a vector of Euclidean space. -/
private noncomputable def wtVec (x : Site d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => (x i : ℝ)

/-- Every lattice point is `n q + r` for exactly one `q` and one `r` with coordinates in `[0, n)`,
so a sum over the lattice is the sum over `q` of the finite sums over `r`. -/
private lemma wt_tsum_blk (n : ℕ) [NeZero n] (g : Site d → ℝ≥0∞) :
    ∑' y, g y = ∑' q, ∑ r : Fin d → Fin n, g (wtBlk n q r) := by
  let E : (Site d × (Fin d → Fin n)) ≃ Site d :=
    ((Equiv.piCongrRight fun _ => Int.divModEquiv n).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)).symm
  calc ∑' y, g y = ∑' p, g (E p) := (E.tsum_eq g).symm
    _ = ∑' q, ∑' r, g (E (q, r)) := ENNReal.tsum_prod'
    _ = _ := by simp only [tsum_fintype]; rfl

private lemma wt_tsum_le_of_blk (n : ℕ) [NeZero n] (g F : Site d → ℝ≥0∞)
    (h : ∀ q r, g (wtBlk n q r) ≤ F q) : ∑' y, g y ≤ (n : ℝ≥0∞) ^ d * ∑' q, F q := by
  rw [wt_tsum_blk n g, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q => ?_
  calc ∑ r : Fin d → Fin n, g (wtBlk n q r) ≤ ∑ _r : Fin d → Fin n, F q :=
        Finset.sum_le_sum fun r _ => h q r
    _ = (n : ℝ≥0∞) ^ d * F q := by simp

private lemma wt_le_tsum_of_blk (n : ℕ) [NeZero n] (g F : Site d → ℝ≥0∞)
    (h : ∀ q r, F q ≤ g (wtBlk n q r)) : (n : ℝ≥0∞) ^ d * ∑' q, F q ≤ ∑' y, g y := by
  rw [wt_tsum_blk n g, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q => ?_
  calc (n : ℝ≥0∞) ^ d * F q = ∑ _r : Fin d → Fin n, F q := by simp
    _ ≤ _ := Finset.sum_le_sum fun r _ => h q r

private lemma wtDbl_injective : Function.Injective (wtDbl : Site d → Site d) := fun a b h => by
  funext i
  have := congr_fun h i
  simp only [wtDbl] at this
  omega

/-! ## The Euclidean norm -/

private lemma wt_euclNorm_eq (x : Site d) : euclNorm x = ‖wtVec x‖ := Split.euclNorm_eq x

private lemma wt_euclNorm_nonneg (x : Site d) : 0 ≤ euclNorm x := Real.sqrt_nonneg _

private lemma wt_ne_zero {x : Site d} (h : 0 < euclNorm x) : x ≠ 0 := by
  rintro rfl
  simp [euclNorm] at h

private lemma wt_vec_blk {n : ℕ} (q : Site d) (r : Fin d → Fin n) :
    wtVec (wtBlk n q r) = (n : ℝ) • wtVec q + wtVec (wtRem r) := by
  ext i
  simp [wtVec, wtBlk, wtRem]
  ring

/-- A residue has norm at most `√d n`. -/
private lemma wt_rem_le {n : ℕ} (r : Fin d → Fin n) : euclNorm (wtRem r) ≤ Real.sqrt d * n :=
  Split.box_norm _ _ (Nat.cast_nonneg _) fun i => by simp [wtRem]

private lemma wt_euclNorm_dbl (q : Site d) : euclNorm (wtDbl q) = 2 * euclNorm q := by
  have h : wtVec (wtDbl q) = (2 : ℝ) • wtVec q := by
    ext i
    simp [wtVec, wtDbl]
  rw [wt_euclNorm_eq, wt_euclNorm_eq, h, norm_smul, Real.norm_of_nonneg zero_le_two]

/-! ## The weights -/

private lemma wt_weight_zero (α : ℝ) : weight α (0 : Site d) = 0 := by
  simp [weight]

private lemma wt_weight_dbl (α : ℝ) (q : Site d) :
    weight α (wtDbl q) = 2 ^ (-((d : ℝ) + α)) * weight α q := by
  have h0 : wtDbl (0 : Site d) = 0 := by
    funext i
    simp [wtDbl]
  by_cases hq : q = 0
  · subst hq
    rw [h0, wt_weight_zero, mul_zero]
  · have h2 : wtDbl q ≠ 0 := fun h => hq (wtDbl_injective (h.trans h0.symm))
    rw [weight_of_ne hq, weight_of_ne h2, wt_euclNorm_dbl,
      Real.mul_rpow zero_le_two (wt_euclNorm_nonneg q)]

/-- `x^d x^(-(d + α)) = x^(-α)`. -/
private lemma wt_pow_mul_rpow {x α : ℝ} (hx : 0 < x) :
    x ^ d * x ^ (-((d : ℝ) + α)) = x ^ (-α) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hx]
  congr 1
  ring

/-- If `y ≤ 2 x` then `x^(-α) ≤ 2 y^(-α)` for `0 < α ≤ 1`. -/
private lemma wt_rpow_neg_le_two {x y α : ℝ} (hy : 0 < y) (hyx : y ≤ 2 * x)
    (hα : 0 < α) (hα1 : α ≤ 1) : x ^ (-α) ≤ 2 * y ^ (-α) := by
  have h2 : (2 : ℝ) ^ α ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
  calc x ^ (-α) ≤ (y / 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = 2 ^ α * y ^ (-α) := by
        rw [Real.div_rpow hy.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
    _ ≤ 2 * y ^ (-α) := by gcongr

/-! ## Comparison of a point with its coset index -/

/-- Lower bound: if `ρ ≤ m` and some coordinate of `q` has absolute value at least `2`, then
`m q + r` lies outside the ball of radius `ρ`, and its norm is at most `m (1 + √d) |q|`. -/
private lemma wt_lower_point {α ρ : ℝ} (hα : 0 < α) (hρ : 1 ≤ ρ) {m : ℕ} (hm : ρ ≤ m)
    (q : Site d) (hq : ∃ i, 2 ≤ |q i|) (r : Fin d → Fin m) :
    ρ < euclNorm (wtBlk m q r) ∧
      (m : ℝ) ^ (-((d : ℝ) + α)) * (1 + Real.sqrt d) ^ (-((d : ℝ) + α)) * weight α q ≤
        weight α (wtBlk m q r) := by
  obtain ⟨i, hi⟩ := hq
  have hm1 : (1 : ℝ) ≤ m := hρ.trans hm
  -- The coordinate `i` of `m q + r` has absolute value at least `m + 1`.
  have hyi : (m : ℤ) + 1 ≤ |wtBlk m q r i| := by
    have h0 : (0 : ℤ) ≤ ((r i : ℕ) : ℤ) := Int.natCast_nonneg _
    have h1 : ((r i : ℕ) : ℤ) < m := by exact_mod_cast (r i).isLt
    have hm0 : (1 : ℤ) ≤ m := by exact_mod_cast hm1
    simp only [wtBlk]
    rcases le_or_gt 0 (q i) with h | h
    · rw [abs_of_nonneg h] at hi
      exact le_trans (by nlinarith) (le_abs_self _)
    · rw [abs_of_neg h] at hi
      exact le_trans (by nlinarith) (neg_le_abs _)
  have hyi' : (m : ℝ) + 1 ≤ |(wtBlk m q r i : ℝ)| := by exact_mod_cast hyi
  have hρy : ρ < euclNorm (wtBlk m q r) := by linarith [Split.coord (wtBlk m q r) i]
  have hq2 : (2 : ℝ) ≤ euclNorm q := by
    have : (2 : ℝ) ≤ |(q i : ℝ)| := by exact_mod_cast hi
    linarith [Split.coord q i]
  have hy0 : 0 < euclNorm (wtBlk m q r) := by linarith
  refine ⟨hρy, ?_⟩
  have hy : euclNorm (wtBlk m q r) ≤ m * euclNorm q + Real.sqrt d * m := by
    have hr := wt_rem_le r
    rw [wt_euclNorm_eq] at hr
    rw [wt_euclNorm_eq, wt_euclNorm_eq, wt_vec_blk]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith
  rw [weight_of_ne (wt_ne_zero (show 0 < euclNorm q by linarith)),
    weight_of_ne (wt_ne_zero hy0), ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (wt_euclNorm_nonneg q)]
  refine Real.rpow_le_rpow_of_nonpos hy0 ?_ (neg_nonpos.mpr (by positivity))
  nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (Nat.cast_nonneg m))
    (show (0 : ℝ) ≤ euclNorm q - 1 by linarith)]

/-- Upper bound: if `m ≤ ρ < |m q + r|`, then the weight of `m q + r` is at most `ρ^(-(d + α))`
when `q = 0`, and otherwise at most `(m / (1 + √d))^(-(d + α))` times the weight of `q`. -/
private lemma wt_upper_point {α ρ : ℝ} (hα : 0 < α) (hρ : 1 ≤ ρ) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : (m : ℝ) ≤ ρ) (q : Site d) (r : Fin d → Fin m) (hy : ρ < euclNorm (wtBlk m q r)) :
    weight α (wtBlk m q r) ≤ (if q = 0 then ρ ^ (-((d : ℝ) + α)) else 0) +
      (m : ℝ) ^ (-((d : ℝ) + α)) * (1 + Real.sqrt d) ^ ((d : ℝ) + α) * weight α q := by
  have hy0 : 0 < euclNorm (wtBlk m q r) := by linarith
  have hs : -((d : ℝ) + α) ≤ 0 := neg_nonpos.mpr (by positivity)
  rw [weight_of_ne (wt_ne_zero hy0)]
  by_cases hq : q = 0
  · subst hq
    rw [ite_eq_left rfl, wt_weight_zero, mul_zero, add_zero]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hy.le hs
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
  have hq1 : (1 : ℝ) ≤ euclNorm q := by
    have : (1 : ℝ) ≤ |(q i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    linarith [Split.coord q i]
  have hmq : (m : ℝ) * euclNorm q ≤ euclNorm (wtBlk m q r) + Real.sqrt d * m := by
    have hr := wt_rem_le r
    have e : (m : ℝ) • wtVec q = wtVec (wtBlk m q r) - wtVec (wtRem r) := by
      rw [wt_vec_blk, add_sub_cancel_right]
    have h := norm_sub_le (wtVec (wtBlk m q r)) (wtVec (wtRem r))
    rw [← e, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
    rw [wt_euclNorm_eq] at hr
    rw [wt_euclNorm_eq q, wt_euclNorm_eq (wtBlk m q r)]
    linarith
  have hs0 : 0 < 1 + Real.sqrt d := by positivity
  have key : (m : ℝ) * (1 + Real.sqrt d)⁻¹ * euclNorm q ≤ euclNorm (wtBlk m q r) := by
    rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ hs0]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ))
      (show (0 : ℝ) ≤ euclNorm (wtBlk m q r) - m by linarith)]
  have hpos : 0 < (m : ℝ) * (1 + Real.sqrt d)⁻¹ * euclNorm q :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (inv_pos.mpr hs0)) (by linarith)
  rw [ite_eq_right hq, zero_add, weight_of_ne hq]
  calc euclNorm (wtBlk m q r) ^ (-((d : ℝ) + α))
      ≤ ((m : ℝ) * (1 + Real.sqrt d)⁻¹ * euclNorm q) ^ (-((d : ℝ) + α)) :=
        Real.rpow_le_rpow_of_nonpos hpos key hs
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (wt_euclNorm_nonneg q),
          Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hs0.le,
          ← Real.rpow_neg hs0.le, neg_neg]

/-- The law of one step gives to a set the normalizing constant times the sum of the weights. -/
private lemma wt_stepLaw_apply {α : ℝ} (he : 0 ≤ eps d α) (A : Set (Site d)) :
    stepLaw d α A = ENNReal.ofReal (eps d α) *
      ∑' y, A.indicator (fun x => ENNReal.ofReal (weight α x)) y := by
  rw [StepLawFacts.eq_tsum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ A <;> simp [hx, stepP, ENNReal.ofReal_mul he]

/-- The tail of the step law: the mass outside the ball of radius `ρ ≥ 1` lies between
two constant multiples of `ρ^(-α)`, uniformly for `0 < α ≤ 1/4`. -/
theorem WalkTailPiece_holds : WalkTailPiece := by
  intro hmass d hd
  obtain ⟨hsum, c, C, hc, hcC, hb⟩ := hmass d hd
  have hC : 0 < C := hc.trans_le hcC
  refine ⟨2⁻¹ * (1 + Real.sqrt d) ^ (-((d : ℝ) + 1)) * 2 ^ (-((d : ℝ) + 1)),
    C + 2 * (1 + Real.sqrt d) ^ ((d : ℝ) + 1), by positivity, add_pos hC (by positivity), ?_⟩
  intro α hα ρ hρ
  obtain ⟨hcε, hεC, -, hP⟩ := hb α hα
  have hα0 : 0 < α := hα.1
  have hα1 : α ≤ 1 := by linarith [hα.2]
  have hε : 0 < eps d α := lt_of_lt_of_le (by positivity) hcε
  have hρ0 : 0 < ρ := by linarith
  have hs0 : (1 : ℝ) ≤ 1 + Real.sqrt d := by linarith [Real.sqrt_nonneg (d : ℝ)]
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑' x : Site d, weight α x := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hSdef]
    exact tsum_nonneg (weight_nonneg α)
  -- The normalizing constant is the inverse of the sum of the weights.
  have hεS : eps d α * S = 1 := by
    rw [hSdef, ← tsum_mul_left]
    exact hP.tsum_eq
  have hW : ∑' x : Site d, ENNReal.ofReal (weight α x) = ENNReal.ofReal S := by
    rw [hSdef]
    exact (ENNReal.ofReal_tsum_of_nonneg (weight_nonneg α) (hsum α hα0)).symm
  have hμ := wt_stepLaw_apply hε.le {y : Site d | ρ < euclNorm y}
  -- The upper bound, with `m = ⌊ρ⌋`.
  have hU : stepLaw d α {y : Site d | ρ < euclNorm y} ≤
      ENNReal.ofReal ((C + 2 * (1 + Real.sqrt d) ^ ((d : ℝ) + 1)) * ρ ^ (-α)) := by
    obtain ⟨m, hm1, hmρ, hρm⟩ : ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ ρ ∧ ρ < m + 1 :=
      ⟨⌊ρ⌋₊, Nat.le_floor (by exact_mod_cast hρ), Nat.floor_le hρ0.le, Nat.lt_floor_add_one ρ⟩
    have : NeZero m := ⟨by omega⟩
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hm0 : (0 : ℝ) < m := by linarith
    obtain ⟨F, hF⟩ : ∃ F : Site d → ℝ≥0∞, ∀ q, F q =
        ENNReal.ofReal (if q = 0 then ρ ^ (-((d : ℝ) + α)) else 0) +
          ENNReal.ofReal ((m : ℝ) ^ (-((d : ℝ) + α)) * (1 + Real.sqrt d) ^ ((d : ℝ) + α)) *
            ENNReal.ofReal (weight α q) := ⟨_, fun _ => rfl⟩
    have hsplit := wt_tsum_le_of_blk m ({y : Site d | ρ < euclNorm y}.indicator
      fun x => ENNReal.ofReal (weight α x)) F fun q r => by
        rw [hF]
        by_cases hy : wtBlk m q r ∈ {y : Site d | ρ < euclNorm y}
        · rw [Set.indicator_of_mem hy, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by split_ifs <;> positivity)
              (mul_nonneg (by positivity) (weight_nonneg α q))]
          exact ENNReal.ofReal_le_ofReal (wt_upper_point hα0 hρ hm1 hmρ q r hy)
        · rw [Set.indicator_of_notMem hy]
          positivity
    have hFsum : ∑' q, F q = ENNReal.ofReal (ρ ^ (-((d : ℝ) + α))) +
        ENNReal.ofReal ((m : ℝ) ^ (-((d : ℝ) + α)) * (1 + Real.sqrt d) ^ ((d : ℝ) + α)) *
          ENNReal.ofReal (S) := by
      rw [tsum_congr hF, ENNReal.tsum_add, ENNReal.tsum_mul_left, hW,
        tsum_eq_single 0 fun q hq => by simp [hq], ite_eq_left rfl]
    have f1 : (m : ℝ) ^ d * ρ ^ (-((d : ℝ) + α)) ≤ ρ ^ (-α) := by
      calc (m : ℝ) ^ d * ρ ^ (-((d : ℝ) + α)) ≤ ρ ^ d * ρ ^ (-((d : ℝ) + α)) := by gcongr
        _ = ρ ^ (-α) := wt_pow_mul_rpow hρ0
    have f3 : (m : ℝ) ^ d * (m : ℝ) ^ (-((d : ℝ) + α)) = (m : ℝ) ^ (-α) := wt_pow_mul_rpow hm0
    have f4 := wt_rpow_neg_le_two (x := (m : ℝ)) hρ0 (by linarith) hα0 hα1
    have f5 : (1 + Real.sqrt d) ^ ((d : ℝ) + α) ≤ (1 + Real.sqrt d) ^ ((d : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le hs0 (by linarith)
    have f2 : eps d α ≤ C := by linarith [mul_le_mul_of_nonneg_left hα1 hC.le]
    have g1 := mul_le_mul f2 f1 (by positivity) hC.le
    have g2 := mul_le_mul f4 f5 (by positivity) (by positivity)
    have hreal : eps d α * ((m : ℝ) ^ d * (ρ ^ (-((d : ℝ) + α)) +
        (m : ℝ) ^ (-((d : ℝ) + α)) * (1 + Real.sqrt d) ^ ((d : ℝ) + α) * S)) ≤
        (C + 2 * (1 + Real.sqrt d) ^ ((d : ℝ) + 1)) * ρ ^ (-α) := by
      have e : eps d α * ((m : ℝ) ^ d * (ρ ^ (-((d : ℝ) + α)) +
          (m : ℝ) ^ (-((d : ℝ) + α)) * (1 + Real.sqrt d) ^ ((d : ℝ) + α) * S)) =
          eps d α * ((m : ℝ) ^ d * ρ ^ (-((d : ℝ) + α))) +
            (m : ℝ) ^ (-α) * (1 + Real.sqrt d) ^ ((d : ℝ) + α) := by
        linear_combination ((m : ℝ) ^ d * (m : ℝ) ^ (-((d : ℝ) + α)) *
          (1 + Real.sqrt d) ^ ((d : ℝ) + α)) * hεS + (1 + Real.sqrt d) ^ ((d : ℝ) + α) * f3
      rw [e]
      linarith
    calc stepLaw d α {y : Site d | ρ < euclNorm y}
        ≤ ENNReal.ofReal (eps d α) * ((m : ℝ≥0∞) ^ d * (ENNReal.ofReal (ρ ^ (-((d : ℝ) + α))) +
          ENNReal.ofReal ((m : ℝ) ^ (-((d : ℝ) + α)) * (1 + Real.sqrt d) ^ ((d : ℝ) + α)) *
            ENNReal.ofReal (S))) := by
          rw [hμ, ← hFsum]
          gcongr
      _ = ENNReal.ofReal (eps d α * ((m : ℝ) ^ d * (ρ ^ (-((d : ℝ) + α)) +
          (m : ℝ) ^ (-((d : ℝ) + α)) * (1 + Real.sqrt d) ^ ((d : ℝ) + α) *
            S))) := by
          conv_rhs => rw [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hS0),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  -- The lower bound, with `m = ⌈ρ⌉`.
  have hL : ENNReal.ofReal (2⁻¹ * (1 + Real.sqrt d) ^ (-((d : ℝ) + 1)) * 2 ^ (-((d : ℝ) + 1)) *
      ρ ^ (-α)) ≤ stepLaw d α {y : Site d | ρ < euclNorm y} := by
    obtain ⟨m, hmρ, hm2⟩ : ∃ m : ℕ, ρ ≤ m ∧ (m : ℝ) ≤ 2 * ρ :=
      ⟨⌈ρ⌉₊, Nat.le_ceil ρ, by linarith [Nat.ceil_lt_add_one hρ0.le]⟩
    have hm1 : 1 ≤ m := by exact_mod_cast hρ.trans hmρ
    have : NeZero m := ⟨by omega⟩
    have hm0 : (0 : ℝ) < m := by linarith
    obtain ⟨F, hF⟩ : ∃ F : Site d → ℝ≥0∞, ∀ q, F q = if ∃ i, 2 ≤ |q i| then
        ENNReal.ofReal ((m : ℝ) ^ (-((d : ℝ) + α)) * (1 + Real.sqrt d) ^ (-((d : ℝ) + α))) *
          ENNReal.ofReal (weight α q) else 0 := ⟨_, fun _ => rfl⟩
    have hsplit := wt_le_tsum_of_blk m ({y : Site d | ρ < euclNorm y}.indicator
      fun x => ENNReal.ofReal (weight α x)) F fun q r => by
        rw [hF]
        split_ifs with hq
        · obtain ⟨hy, hw⟩ := wt_lower_point hα0 hρ hmρ q hq r
          rw [Set.indicator_of_mem (show wtBlk m q r ∈ {y : Site d | ρ < euclNorm y} from hy),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hw
        · positivity
    -- Only the indices `2 q` are kept; their weights are `2^(-(d + α))` times those of `q`.
    have hdbl : ENNReal.ofReal ((m : ℝ) ^ (-((d : ℝ) + α)) *
        (1 + Real.sqrt d) ^ (-((d : ℝ) + α)) * 2 ^ (-((d : ℝ) + α))) *
          ENNReal.ofReal (S) ≤ ∑' q, F q := by
      rw [← hW, ← ENNReal.tsum_mul_left]
      refine le_trans (ENNReal.tsum_le_tsum fun q => ?_)
        (ENNReal.tsum_comp_le_tsum_of_injective wtDbl_injective F)
      rw [hF]
      by_cases hq : q = 0
      · subst hq
        simp [wt_weight_zero]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
      have h2 : 2 ≤ |wtDbl q i| := by
        have := Int.one_le_abs hi
        simp only [wtDbl, abs_mul, abs_two]
        linarith
      rw [ite_eq_left ⟨i, h2⟩, wt_weight_dbl,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have f3 : (m : ℝ) ^ d * (m : ℝ) ^ (-((d : ℝ) + α)) = (m : ℝ) ^ (-α) := wt_pow_mul_rpow hm0
    have h1 := wt_rpow_neg_le_two hm0 hm2 hα0 hα1
    have h2 : (1 + Real.sqrt d) ^ (-((d : ℝ) + 1)) ≤ (1 + Real.sqrt d) ^ (-((d : ℝ) + α)) :=
      Real.rpow_le_rpow_of_exponent_le hs0 (by linarith)
    have h3 : (2 : ℝ) ^ (-((d : ℝ) + 1)) ≤ 2 ^ (-((d : ℝ) + α)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hreal : 2⁻¹ * (1 + Real.sqrt d) ^ (-((d : ℝ) + 1)) * 2 ^ (-((d : ℝ) + 1)) * ρ ^ (-α) ≤
        eps d α * ((m : ℝ) ^ d * ((m : ℝ) ^ (-((d : ℝ) + α)) *
          (1 + Real.sqrt d) ^ (-((d : ℝ) + α)) * 2 ^ (-((d : ℝ) + α)) * S)) := by
      have e : eps d α * ((m : ℝ) ^ d * ((m : ℝ) ^ (-((d : ℝ) + α)) *
          (1 + Real.sqrt d) ^ (-((d : ℝ) + α)) * 2 ^ (-((d : ℝ) + α)) * S)) =
          (m : ℝ) ^ (-α) * (1 + Real.sqrt d) ^ (-((d : ℝ) + α)) * 2 ^ (-((d : ℝ) + α)) := by
        linear_combination ((m : ℝ) ^ d * (m : ℝ) ^ (-((d : ℝ) + α)) *
          (1 + Real.sqrt d) ^ (-((d : ℝ) + α)) * 2 ^ (-((d : ℝ) + α))) * hεS +
          ((1 + Real.sqrt d) ^ (-((d : ℝ) + α)) * 2 ^ (-((d : ℝ) + α))) * f3
      rw [e]
      calc 2⁻¹ * (1 + Real.sqrt d) ^ (-((d : ℝ) + 1)) * 2 ^ (-((d : ℝ) + 1)) * ρ ^ (-α)
          = (2⁻¹ * ρ ^ (-α)) * (1 + Real.sqrt d) ^ (-((d : ℝ) + 1)) * 2 ^ (-((d : ℝ) + 1)) := by
            ring
        _ ≤ _ := mul_le_mul (mul_le_mul (by linarith) h2 (by positivity) (by positivity)) h3
            (by positivity) (by positivity)
    calc ENNReal.ofReal (2⁻¹ * (1 + Real.sqrt d) ^ (-((d : ℝ) + 1)) * 2 ^ (-((d : ℝ) + 1)) *
          ρ ^ (-α))
        ≤ ENNReal.ofReal (eps d α * ((m : ℝ) ^ d * ((m : ℝ) ^ (-((d : ℝ) + α)) *
          (1 + Real.sqrt d) ^ (-((d : ℝ) + α)) * 2 ^ (-((d : ℝ) + α)) * S))) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (eps d α) * ((m : ℝ≥0∞) ^ d *
          (ENNReal.ofReal ((m : ℝ) ^ (-((d : ℝ) + α)) *
            (1 + Real.sqrt d) ^ (-((d : ℝ) + α)) * 2 ^ (-((d : ℝ) + α))) *
            ENNReal.ofReal (S))) := by
          conv_lhs => rw [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          rw [hμ]
          gcongr
          exact le_trans (by gcongr) hsplit
  rw [tailMass, measureReal_def]
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU)).mp hL,
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (add_pos hC (by positivity)).le (by positivity)) hU⟩

end Short
end ArwLongrange
