-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma walk (ii) (l. 291–318): monotonicity of `p_k` in every coordinate, the law of one coordinate
by its Fourier integral, and the semigroup property for the shift in time.
-/
import DirectedSandpile.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import DirectedSandpile.Proofs.WalkBasics
import DirectedSandpile.Proofs.WalkExit

namespace DirectedSandpile

open LatticeProb (Site unit)
open MeasureTheory
open scoped Real

variable {d : ℕ}

private theorem walk_l1_space_summable (k : ℕ) : Summable (walk d k) :=
  summable_of_hasFiniteSupport (walk_basic k).2.1

private theorem walk_l1_space_shift (k : ℕ) (v : Site d) :
    Summable fun y => walk d k (y + v) :=
  (walk_l1_space_summable k).comp_injective (add_left_injective v)

private theorem walk_l1_space_ite (f : Site d → ℝ) (hf : Summable f) (P : Site d → Prop)
    [DecidablePred P] : Summable fun y => if P y then f y else 0 := by
  refine (hf.indicator {y | P y}).congr fun y => ?_
  simp [Set.indicator_apply]

private theorem walk_l1_space_tsum_shift (g : Site d → ℝ) (v : Site d) :
    ∑' y, g (y + v) = ∑' z, g z :=
  (Equiv.addRight v).tsum_eq g

/-! ### Parity and monotonicity in one coordinate (l. 292–300) -/

private def walk_l1_space_refl (i : Fin d) (y : Site d) : Site d := Function.update y i (-(y i))

private theorem walk_l1_space_refl_add (i j : Fin d) (y : Site d) :
    walk_l1_space_refl i y + unit j =
      walk_l1_space_refl i (if j = i then y - unit i else y + unit j) := by
  funext l
  by_cases hj : j = i <;> by_cases hl : l = i <;>
    (simp [walk_l1_space_refl, unit, Pi.single_apply, hj, hl, Ne.symm]; all_goals omega)

private theorem walk_l1_space_refl_sub (i j : Fin d) (y : Site d) :
    walk_l1_space_refl i y - unit j =
      walk_l1_space_refl i (if j = i then y + unit i else y - unit j) := by
  funext l
  by_cases hj : j = i <;> by_cases hl : l = i <;>
    (simp [walk_l1_space_refl, unit, Pi.single_apply, hj, hl, Ne.symm]; all_goals omega)

private theorem walk_l1_space_even (k : ℕ) (i : Fin d) :
    ∀ y : Site d, walk d k (walk_l1_space_refl i y) = walk d k y := by
  induction k with
  | zero =>
    intro y
    have h : walk_l1_space_refl i y = 0 ↔ y = 0 := by
      constructor
      · intro h
        funext l
        have hl := congrFun h l
        by_cases e : l = i
        · subst e; simpa [walk_l1_space_refl] using hl
        · simpa [walk_l1_space_refl, e] using hl
      · rintro rfl
        funext l
        by_cases e : l = i <;> simp [walk_l1_space_refl, e]
    simp only [walk, h]
  | succ k ih =>
    intro y
    simp only [walk]
    rw [ih y]
    congr 2
    unfold nbr
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [walk_l1_space_refl_add, walk_l1_space_refl_sub, ih, ih]
    by_cases hj : j = i
    · subst hj; simp [add_comm]
    · simp [hj]

private theorem walk_l1_space_mono (k : ℕ) (i : Fin d) :
    ∀ y : Site d, 0 ≤ y i → walk d k (y + unit i) ≤ walk d k y := by
  induction k with
  | zero =>
    intro y hy
    have h : y + unit i ≠ 0 := by
      intro h
      have := congrFun h i
      simp [unit] at this
      omega
    simp only [walk, ite_eq_right h]
    split <;> norm_num
  | succ k ih =>
    intro y hy
    simp only [walk]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold nbr
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i,
          (walk d k (y + unit i + unit j) + walk d k (y + unit i - unit j)) ≤
        ∑ j ∈ Finset.univ.erase i, (walk d k (y + unit j) + walk d k (y - unit j)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have h0 : (unit j : Site d) i = 0 := by simp [unit, hji]
      have h1 := ih (y + unit j) (by rw [Pi.add_apply, h0, add_zero]; exact hy)
      have h2 := ih (y - unit j) (by rw [Pi.sub_apply, h0, sub_zero]; exact hy)
      rw [add_right_comm y (unit j)] at h1
      rw [sub_add_eq_add_sub y (unit j)] at h2
      exact add_le_add h1 h2
    have hfar : walk d k (y + unit i + unit i) ≤ walk d k (y - unit i) := by
      have h1 := ih (y + unit i) (by simp [unit]; omega)
      rcases hy.lt_or_eq with hpos | hzero
      · have h2 := ih (y - unit i) (by simp [unit]; omega)
        rw [sub_add_cancel] at h2
        exact h1.trans ((ih y hy).trans h2)
      · have e : y - unit i = walk_l1_space_refl i (y + unit i) := by
          funext l
          by_cases hl : l = i
          · subst hl; simp [walk_l1_space_refl, unit, ← hzero]
          · simp [walk_l1_space_refl, unit, hl]
        rw [e, walk_l1_space_even]
        exact h1
    rw [add_sub_cancel_right]
    linarith

private theorem walk_l1_space_mono_neg (k : ℕ) (i : Fin d) (y : Site d) (hy : y i < 0) :
    walk d k y ≤ walk d k (y + unit i) := by
  set z := walk_l1_space_refl i (y + unit i) with hz
  have h1 : z + unit i = walk_l1_space_refl i y := by
    rw [hz, walk_l1_space_refl_add, ite_eq_left rfl, add_sub_cancel_right]
  have h2 := walk_l1_space_mono k i z (by simp [hz, walk_l1_space_refl, unit]; omega)
  rw [h1, hz, walk_l1_space_even, walk_l1_space_even] at h2
  exact h2

/-! ### The law of one coordinate (l. 307–312) -/

private noncomputable def walk_l1_space_q (k : ℕ) (i : Fin d) (n : ℤ) : ℝ :=
  ∑' y : Site d, if y i = n then walk d k y else 0

private noncomputable def walk_l1_space_chi (d : ℕ) (θ : ℝ) : ℝ :=
  (2 * (d : ℝ) - 1 + 2 * Real.cos θ) / (2 * (d : ℝ) + 1)

private theorem walk_l1_space_q_shift (k : ℕ) (i : Fin d) (n : ℤ) (v : Site d) :
    ∑' y : Site d, (if y i = n then walk d k (y + v) else 0) = walk_l1_space_q k i (n + v i) := by
  unfold walk_l1_space_q
  rw [← walk_l1_space_tsum_shift (fun z => if z i = n + v i then walk d k z else 0) v]
  refine tsum_congr fun y => ?_
  simp only [Pi.add_apply, add_left_inj]

private theorem walk_l1_space_q_succ (k : ℕ) (i : Fin d) (n : ℤ) :
    walk_l1_space_q (k + 1) i n =
      ((2 * (d : ℝ) - 1) * walk_l1_space_q k i n + walk_l1_space_q k i (n + 1) +
        walk_l1_space_q k i (n - 1)) / (2 * (d : ℝ) + 1) := by
  have hs : ∀ v : Site d, Summable fun y => if y i = n then walk d k (y + v) else 0 :=
    fun v => walk_l1_space_ite _ (walk_l1_space_shift k v) _
  have h0 : Summable fun y : Site d => if y i = n then walk d k y else 0 :=
    walk_l1_space_ite _ (walk_l1_space_summable k) _
  have hsub : ∀ j : Fin d, Summable fun y : Site d =>
      if y i = n then walk d k (y - unit j) else 0 := by
    intro j; simpa only [sub_eq_add_neg] using hs (-unit j)
  have hpt : ∀ y : Site d, (if y i = n then walk d (k + 1) y else 0) =
      ((if y i = n then walk d k y else 0) +
        ∑ j : Fin d, ((if y i = n then walk d k (y + unit j) else 0) +
          (if y i = n then walk d k (y - unit j) else 0))) / (2 * (d : ℝ) + 1) := by
    intro y
    split
    · simp only [walk, nbr]
    · simp
  have hsum : ∀ j ∈ (Finset.univ : Finset (Fin d)), Summable fun y : Site d =>
      (if y i = n then walk d k (y + unit j) else 0) +
        (if y i = n then walk d k (y - unit j) else 0) :=
    fun j _ => (hs (unit j)).add (hsub j)
  have hterm : ∀ j : Fin d, (∑' y : Site d, ((if y i = n then walk d k (y + unit j) else 0) +
        (if y i = n then walk d k (y - unit j) else 0))) =
      walk_l1_space_q k i (n + (unit j : Site d) i) +
        walk_l1_space_q k i (n - (unit j : Site d) i) := by
    intro j
    rw [(hs (unit j)).tsum_add (hsub j), walk_l1_space_q_shift]
    have := walk_l1_space_q_shift k i n (-unit j)
    simp only [← sub_eq_add_neg, Pi.neg_apply] at this
    rw [this]
  have hrest : ∑ j ∈ Finset.univ.erase i, (walk_l1_space_q k i (n + (unit j : Site d) i) +
        walk_l1_space_q k i (n - (unit j : Site d) i)) =
      ((d : ℝ) - 1) * (2 * walk_l1_space_q k i n) := by
    have h1 : ∀ j ∈ Finset.univ.erase i, walk_l1_space_q k i (n + (unit j : Site d) i) +
        walk_l1_space_q k i (n - (unit j : Site d) i) = 2 * walk_l1_space_q k i n := by
      intro j hj
      have h0 : (unit j : Site d) i = 0 := by
        simp [unit, (Finset.ne_of_mem_erase hj).symm]
      rw [h0, add_zero, sub_zero, two_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 fun h => by
      subst h; exact i.elim0
    rw [Nat.cast_sub hd, Nat.cast_one]
  have hmain : walk_l1_space_q (k + 1) i n =
      (walk_l1_space_q k i n + ∑ j : Fin d, (walk_l1_space_q k i (n + (unit j : Site d) i) +
        walk_l1_space_q k i (n - (unit j : Site d) i))) / (2 * (d : ℝ) + 1) := by
    conv_lhs => unfold walk_l1_space_q
    rw [tsum_congr hpt, tsum_div_const, h0.tsum_add (summable_sum hsum),
      Summable.tsum_finsetSum hsum, Finset.sum_congr rfl fun j _ => hterm j]
    rfl
  have hi : (unit i : Site d) i = 1 := by simp [unit]
  rw [hmain, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hrest, hi]
  ring

private theorem walk_l1_space_cos_int (n : ℤ) :
    ∫ θ in (-π)..π, Real.cos ((n : ℝ) * θ) = if n = 0 then 2 * π else 0 := by
  split
  · rename_i h
    subst h
    simp [two_mul]
  · rename_i h
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left Real.cos hn, integral_cos, mul_neg,
      Real.sin_neg, Real.sin_int_mul_pi]
    simp

private theorem walk_l1_space_q_eq (k : ℕ) (i : Fin d) : ∀ n : ℤ,
    walk_l1_space_q k i n =
      (∫ θ in (-π)..π, walk_l1_space_chi d θ ^ k * Real.cos ((n : ℝ) * θ)) / (2 * π) := by
  induction k with
  | zero =>
    intro n
    have h1 : walk_l1_space_q 0 i n = if n = 0 then 1 else 0 := by
      unfold walk_l1_space_q
      rw [tsum_eq_single (0 : Site d)]
      · simp [walk, eq_comm]
      · intro y hy
        simp [walk, hy]
    rw [h1]
    simp only [pow_zero, one_mul, walk_l1_space_cos_int]
    split
    · rw [div_self (by positivity)]
    · simp
  | succ k ih =>
    intro n
    have hc : ∀ m : ℤ, IntervalIntegrable
        (fun θ => walk_l1_space_chi d θ ^ k * Real.cos ((m : ℝ) * θ)) volume (-π) π := by
      intro m
      apply Continuous.intervalIntegrable
      unfold walk_l1_space_chi
      fun_prop
    have hpt : ∀ θ : ℝ, walk_l1_space_chi d θ ^ (k + 1) * Real.cos ((n : ℝ) * θ) =
        ((2 * (d : ℝ) - 1) * (walk_l1_space_chi d θ ^ k * Real.cos ((n : ℝ) * θ)) +
          walk_l1_space_chi d θ ^ k * Real.cos (((n + 1 : ℤ) : ℝ) * θ) +
          walk_l1_space_chi d θ ^ k * Real.cos (((n - 1 : ℤ) : ℝ) * θ)) /
          (2 * (d : ℝ) + 1) := by
      intro θ
      have e1 : (((n + 1 : ℤ) : ℝ) * θ) = (n : ℝ) * θ + θ := by push_cast; ring
      have e2 : (((n - 1 : ℤ) : ℝ) * θ) = (n : ℝ) * θ - θ := by push_cast; ring
      rw [e1, e2, Real.cos_add, Real.cos_sub, pow_succ]
      unfold walk_l1_space_chi
      ring
    rw [walk_l1_space_q_succ, ih n, ih (n + 1), ih (n - 1)]
    simp only [hpt]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (((hc n).const_mul _).add (hc (n + 1))) (hc (n - 1)),
      intervalIntegral.integral_add ((hc n).const_mul _) (hc (n + 1)),
      intervalIntegral.integral_const_mul]
    ring

private theorem walk_l1_space_chi_bound (hd : 1 ≤ d) (θ : ℝ) (hθ : |θ| ≤ π) :
    |walk_l1_space_chi d θ| ≤ Real.exp (-θ ^ 2 / (10 * d)) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2d : (0 : ℝ) < 2 * d + 1 := by positivity
  have hpi : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hsq : θ ^ 2 ≤ π ^ 2 := by
    rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
  have hcos := Real.cos_le_one_sub_mul_cos_sq hθ
  have hquad : θ ^ 2 / (10 * d) ≤ 4 * θ ^ 2 / (π ^ 2 * (2 * d + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : π ^ 2 * (2 * d + 1) ≤ 40 * d := by
      nlinarith [mul_le_mul_of_nonneg_right hpi h2d.le]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg θ)]
  rw [abs_le]
  constructor
  · have h1 : -(1 / 3) ≤ walk_l1_space_chi d θ := by
      unfold walk_l1_space_chi
      rw [le_div_iff₀ h2d]
      have := Real.neg_one_le_cos θ
      nlinarith
    have h2 : (1 : ℝ) / 3 ≤ Real.exp (-θ ^ 2 / (10 * d)) := by
      have h3 : θ ^ 2 / (10 * d) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      have h4 : Real.exp (-1) ≤ Real.exp (-θ ^ 2 / (10 * d)) := by
        rw [Real.exp_le_exp, neg_div]
        linarith
      have h5 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
      exact h5.trans h4
    linarith
  · have h1 : walk_l1_space_chi d θ ≤ 1 - 4 * θ ^ 2 / (π ^ 2 * (2 * d + 1)) := by
      unfold walk_l1_space_chi
      rw [div_le_iff₀ h2d]
      have e : (1 - 4 * θ ^ 2 / (π ^ 2 * (2 * d + 1))) * (2 * d + 1)
          = 2 * d + 1 - 2 * (2 / π ^ 2 * θ ^ 2) := by
        field_simp
        ring
      rw [e]
      linarith
    refine h1.trans ?_
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [neg_div]
    linarith

private theorem walk_l1_space_q_zero (hd : 1 ≤ d) (k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    walk_l1_space_q k i 0 ≤ Real.sqrt (d / k) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set b : ℝ := k / (10 * d) with hb
  have hb0 : 0 < b := by positivity
  have hint : Integrable fun θ : ℝ => Real.exp (-b * θ ^ 2) := integrable_exp_neg_mul_sq hb0
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have h1 : (∫ θ in (-π)..π, walk_l1_space_chi d θ ^ k * Real.cos (((0 : ℤ) : ℝ) * θ)) ≤
      ∫ θ in (-π)..π, Real.exp (-b * θ ^ 2) := by
    refine intervalIntegral.integral_mono_on hpi ?_ hint.intervalIntegrable fun θ hθ => ?_
    · apply Continuous.intervalIntegrable
      unfold walk_l1_space_chi
      fun_prop
    · have hθ' : |θ| ≤ π := abs_le.2 ⟨hθ.1, hθ.2⟩
      simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
      refine (le_abs_self _).trans ?_
      rw [abs_pow]
      refine (pow_le_pow_left₀ (abs_nonneg _) (walk_l1_space_chi_bound hd θ hθ') k).trans ?_
      rw [← Real.exp_nat_mul]
      refine le_of_eq (congrArg Real.exp ?_)
      rw [hb]
      ring
  have h2 : (∫ θ in (-π)..π, Real.exp (-b * θ ^ 2)) ≤ Real.sqrt (π / b) := by
    rw [← integral_gaussian b, intervalIntegral.integral_of_le hpi]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun θ => (Real.exp_pos _).le)
  have h3 : Real.sqrt (π / b) ≤ Real.sqrt (d / k) * (2 * π) := by
    have e : Real.sqrt (d / k) * (2 * π) = Real.sqrt (d / k * (2 * π) ^ 2) := by
      rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    have e2 : π / b = d / k * (10 * π) := by rw [hb]; field_simp
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [Real.pi_gt_three]
  rw [walk_l1_space_q_eq, div_le_iff₀ (by positivity)]
  exact h1.trans (h2.trans h3)

/-! ### The shift in space (l. 301–313) -/

private noncomputable def walk_l1_space_D (k : ℕ) (v : Site d) : ℝ :=
  ∑' y : Site d, |walk d k (y - v) - walk d k y|

private theorem walk_l1_space_D_summable (k : ℕ) (v : Site d) :
    Summable fun y : Site d => |walk d k (y - v) - walk d k y| := by
  refine (Summable.sub ?_ (walk_l1_space_summable k)).abs
  simpa only [sub_eq_add_neg] using walk_l1_space_shift k (-v)

private theorem walk_l1_space_D_add (k : ℕ) (u v : Site d) :
    walk_l1_space_D k (u + v) ≤ walk_l1_space_D k u + walk_l1_space_D k v := by
  have h1 : Summable fun y : Site d => |walk d k (y - v - u) - walk d k (y - v)| := by
    refine (walk_l1_space_D_summable k u).comp_injective (i := fun y => y - v) ?_
    exact sub_left_injective
  have e : ∑' y : Site d, |walk d k (y - v - u) - walk d k (y - v)| = walk_l1_space_D k u := by
    unfold walk_l1_space_D
    rw [← walk_l1_space_tsum_shift (fun z => |walk d k (z - u) - walk d k z|) (-v)]
    simp only [← sub_eq_add_neg]
  rw [← e]
  unfold walk_l1_space_D
  rw [← h1.tsum_add (walk_l1_space_D_summable k v)]
  refine (walk_l1_space_D_summable k (u + v)).tsum_le_tsum (fun y => ?_)
    (h1.add (walk_l1_space_D_summable k v))
  rw [show y - (u + v) = y - v - u by abel]
  exact abs_sub_le _ _ _

private theorem walk_l1_space_D_zero (k : ℕ) : walk_l1_space_D k (0 : Site d) = 0 := by
  simp [walk_l1_space_D]

private theorem walk_l1_space_D_neg (k : ℕ) (v : Site d) :
    walk_l1_space_D k (-v) = walk_l1_space_D k v := by
  unfold walk_l1_space_D
  rw [← walk_l1_space_tsum_shift (fun z => |walk d k (z - v) - walk d k z|) v]
  refine tsum_congr fun y => ?_
  rw [sub_neg_eq_add, add_sub_cancel_right, abs_sub_comm]

private theorem walk_l1_space_D_zsmul (k : ℕ) (n : ℤ) (v : Site d) :
    walk_l1_space_D k (n • v) ≤ |(n : ℝ)| * walk_l1_space_D k v := by
  have hnat : ∀ m : ℕ, walk_l1_space_D k (m • v) ≤ m * walk_l1_space_D k v := by
    intro m
    induction m with
    | zero => simp [walk_l1_space_D_zero]
    | succ m ih =>
      rw [succ_nsmul]
      refine (walk_l1_space_D_add k _ _).trans ?_
      push_cast
      linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using hnat m
  · rw [neg_smul, walk_l1_space_D_neg, natCast_zsmul]
    simpa using hnat m

private theorem walk_l1_space_D_unit (k : ℕ) (i : Fin d) :
    walk_l1_space_D k (unit i : Site d) = 2 * walk_l1_space_q k i 0 := by
  have hp := walk_l1_space_summable (d := d) k
  have hpe := walk_l1_space_shift (d := d) k (unit i)
  have h1 : walk_l1_space_D k (unit i : Site d) =
      ∑' y : Site d, |walk d k y - walk d k (y + unit i)| := by
    unfold walk_l1_space_D
    rw [← walk_l1_space_tsum_shift (fun z => |walk d k (z - unit i) - walk d k z|) (unit i)]
    simp only [add_sub_cancel_right]
  have hA : Summable fun y : Site d => if 0 ≤ y i then walk d k y else 0 :=
    walk_l1_space_ite _ hp _
  have hB : Summable fun y : Site d => if 0 ≤ y i then walk d k (y + unit i) else 0 :=
    walk_l1_space_ite _ hpe _
  have hC : Summable fun y : Site d => if y i < 0 then walk d k (y + unit i) else 0 :=
    walk_l1_space_ite _ hpe _
  have hD : Summable fun y : Site d => if y i < 0 then walk d k y else 0 :=
    walk_l1_space_ite _ hp _
  have hB' : Summable fun y : Site d => if 1 ≤ y i then walk d k y else 0 :=
    walk_l1_space_ite _ hp _
  have hC' : Summable fun y : Site d => if y i ≤ 0 then walk d k y else 0 :=
    walk_l1_space_ite _ hp _
  have hi : (unit i : Site d) i = 1 := by simp [unit]
  have eB : ∑' y : Site d, (if 0 ≤ y i then walk d k (y + unit i) else 0) =
      ∑' y : Site d, if 1 ≤ y i then walk d k y else 0 := by
    rw [← walk_l1_space_tsum_shift (fun z => if 1 ≤ z i then walk d k z else 0) (unit i)]
    refine tsum_congr fun y => ?_
    simp only [Pi.add_apply, hi]
    exact if_congr (by omega) rfl rfl
  have eC : ∑' y : Site d, (if y i < 0 then walk d k (y + unit i) else 0) =
      ∑' y : Site d, if y i ≤ 0 then walk d k y else 0 := by
    rw [← walk_l1_space_tsum_shift (fun z => if z i ≤ 0 then walk d k z else 0) (unit i)]
    refine tsum_congr fun y => ?_
    simp only [Pi.add_apply, hi]
    exact if_congr (by omega) rfl rfl
  have hpt : ∀ y : Site d, |walk d k y - walk d k (y + unit i)| =
      ((if 0 ≤ y i then walk d k y else 0) - (if 0 ≤ y i then walk d k (y + unit i) else 0)) +
      ((if y i < 0 then walk d k (y + unit i) else 0) - (if y i < 0 then walk d k y else 0)) := by
    intro y
    by_cases h : 0 ≤ y i
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (not_lt.2 h), ite_eq_right (not_lt.2 h),
        abs_of_nonneg (sub_nonneg.2 (walk_l1_space_mono k i y h))]
      ring
    · have h' : y i < 0 := not_le.1 h
      rw [ite_eq_right h, ite_eq_right h, ite_eq_left h', ite_eq_left h', abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (walk_l1_space_mono_neg k i y h'))]
      ring
  have e1 : (∑' y : Site d, if 0 ≤ y i then walk d k y else 0) -
      (∑' y : Site d, if 1 ≤ y i then walk d k y else 0) = walk_l1_space_q k i 0 := by
    rw [← hA.tsum_sub hB']
    refine tsum_congr fun y => ?_
    by_cases h0 : y i = 0
    · simp [h0]
    · by_cases h : 0 ≤ y i
      · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_right h0, sub_self]
      · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right h0, sub_self]
  have e2 : (∑' y : Site d, if y i ≤ 0 then walk d k y else 0) -
      (∑' y : Site d, if y i < 0 then walk d k y else 0) = walk_l1_space_q k i 0 := by
    rw [← hC'.tsum_sub hD]
    refine tsum_congr fun y => ?_
    by_cases h0 : y i = 0
    · simp [h0]
    · by_cases h : y i < 0
      · rw [ite_eq_left h.le, ite_eq_left h, ite_eq_right h0, sub_self]
      · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right h0, sub_self]
  rw [h1, tsum_congr hpt, (hA.sub hB).tsum_add (hC.sub hD), hA.tsum_sub hB, hC.tsum_sub hD,
    eB, eC, e1, e2, two_mul]

theorem walk_l1_space (k : ℕ) (hk : 1 ≤ k) (x : Site d) :
    ∑' y : Site d, |walk d k (y - x) - walk d k y| ≤ 2 * d * ‖toRd x‖ / Real.sqrt k := by
  change walk_l1_space_D k x ≤ _
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hx, walk_l1_space_D_zero]
    simp
  have hx : ∑ i, x i • (unit i : Site d) = x := by
    funext l
    simp [unit, Finset.sum_apply, Pi.single_apply]
  have h1 : walk_l1_space_D k x ≤ ∑ i, |(x i : ℝ)| * (2 * Real.sqrt (d / k)) := by
    conv_lhs => rw [← hx]
    refine (Finset.le_sum_of_subadditive (walk_l1_space_D (d := d) k)
      (walk_l1_space_D_zero k).le (walk_l1_space_D_add k) _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)
    refine (walk_l1_space_D_zsmul k _ _).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [walk_l1_space_D_unit]
    exact mul_le_mul_of_nonneg_left (walk_l1_space_q_zero hd k hk i) zero_le_two
  have h2 : ∑ i, |(x i : ℝ)| ≤ Real.sqrt d * ‖toRd x‖ := by
    have hn : ‖toRd x‖ = Real.sqrt (∑ i, (x i : ℝ) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [toRd]
    rw [hn, ← Real.sqrt_mul (Nat.cast_nonneg d)]
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin d => |(x i : ℝ)|)
    simpa using this
  refine h1.trans ?_
  rw [← Finset.sum_mul, Real.sqrt_div (Nat.cast_nonneg d)]
  have hk0 : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have h3 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ 2 * (Real.sqrt d / Real.sqrt k) by positivity)
  refine h3.trans (le_of_eq ?_)
  have h4 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  calc Real.sqrt d * ‖toRd x‖ * (2 * (Real.sqrt d / Real.sqrt k))
      = 2 * (Real.sqrt d * Real.sqrt d) * ‖toRd x‖ / Real.sqrt k := by ring
    _ = 2 * d * ‖toRd x‖ / Real.sqrt k := by rw [h4]

/-! ### The shift in time (l. 314–318) -/

theorem walk_l1 (k r : ℕ) (hk : 1 ≤ k) (x : Site d) :
    ∑' y : Site d, |walk d (k + r) (y - x) - walk d k y| ≤
      2 * d * (‖toRd x‖ + Real.sqrt r) / Real.sqrt k := by
  set F : Finset (Site d) := (walk_basic (d := d) r).2.1.toFinset with hF
  have hF0 : ∀ w ∉ F, walk d r w = 0 := by
    intro w hw
    simpa [hF, Set.Finite.mem_toFinset] using hw
  have hnn : ∀ w, 0 ≤ walk d r w := (walk_basic r).1
  have hone : ∑ w ∈ F, walk d r w = 1 := by
    rw [← (walk_basic (d := d) r).2.2]
    exact (tsum_eq_sum hF0).symm
  have hdiff : ∀ y : Site d, walk d (k + r) (y - x) - walk d k y =
      ∑ w ∈ F, walk d r w * (walk d k (y - (x + w)) - walk d k y) := by
    intro y
    have h1 : walk d (k + r) (y - x) = ∑ w ∈ F, walk d r w * walk d k (y - (x + w)) := by
      rw [add_comm k r, ← walk_add r k (y - x)]
      rw [tsum_eq_sum (s := F) fun w hw => by rw [hF0 w hw, zero_mul]]
      exact Finset.sum_congr rfl fun w _ => by rw [sub_add_eq_sub_sub]
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hone, one_mul, h1]
  have hsum : ∀ w ∈ F, Summable fun y : Site d =>
      walk d r w * |walk d k (y - (x + w)) - walk d k y| :=
    fun w _ => (walk_l1_space_D_summable k (x + w)).mul_left _
  have hle : ∀ y : Site d, |walk d (k + r) (y - x) - walk d k y| ≤
      ∑ w ∈ F, walk d r w * |walk d k (y - (x + w)) - walk d k y| := by
    intro y
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun w _ => by rw [abs_mul, abs_of_nonneg (hnn w)]
  have hL : Summable fun y : Site d => |walk d (k + r) (y - x) - walk d k y| := by
    refine (Summable.sub ?_ (walk_l1_space_summable k)).abs
    simpa only [sub_eq_add_neg] using walk_l1_space_shift (k + r) (-x)
  have h1 : ∑' y : Site d, |walk d (k + r) (y - x) - walk d k y| ≤
      ∑ w ∈ F, walk d r w * walk_l1_space_D k (x + w) := by
    refine (hL.tsum_le_tsum hle (summable_sum hsum)).trans (le_of_eq ?_)
    rw [Summable.tsum_finsetSum hsum]
    exact Finset.sum_congr rfl fun w _ => tsum_mul_left
  have hsecond : ∑ w ∈ F, walk d r w * ‖toRd w‖ ^ 2 ≤ r := by
    have e : ∑' w : Site d, walk d r w * ‖toRd w‖ ^ 2 = ∑ w ∈ F, walk d r w * ‖toRd w‖ ^ 2 :=
      tsum_eq_sum fun w hw => by rw [hF0 w hw, zero_mul]
    rw [← e]
    exact walk_second_moment r
  have hfirst : ∑ w ∈ F, walk d r w * ‖toRd w‖ ≤ Real.sqrt r := by
    refine Real.le_sqrt_of_sq_le ?_
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F (r := fun w => walk d r w * ‖toRd w‖)
      (f := fun w => walk d r w) (g := fun w => walk d r w * ‖toRd w‖ ^ 2)
      (fun w _ => hnn w) (fun w _ => mul_nonneg (hnn w) (sq_nonneg _))
      (fun w _ => le_of_eq (by ring))
    rw [hone, one_mul] at h
    exact h.trans hsecond
  have hk0 : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have htri : ∀ w : Site d, ‖toRd (x + w)‖ ≤ ‖toRd x‖ + ‖toRd w‖ := by
    intro w
    have e : toRd (x + w) = toRd x + toRd w := by
      ext i; simp [toRd]
    rw [e]
    exact norm_add_le _ _
  have h2 : ∑ w ∈ F, walk d r w * walk_l1_space_D k (x + w) ≤
      ∑ w ∈ F, walk d r w * (2 * d * (‖toRd x‖ + ‖toRd w‖) / Real.sqrt k) := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (hnn w)
    refine (walk_l1_space k hk (x + w)).trans ?_
    refine div_le_div_of_nonneg_right ?_ hk0.le
    exact mul_le_mul_of_nonneg_left (htri w) (by positivity)
  have h3 : ∑ w ∈ F, walk d r w * (2 * d * (‖toRd x‖ + ‖toRd w‖) / Real.sqrt k) =
      2 * d / Real.sqrt k * (‖toRd x‖ + ∑ w ∈ F, walk d r w * ‖toRd w‖) := by
    have e : ∀ w, walk d r w * (2 * d * (‖toRd x‖ + ‖toRd w‖) / Real.sqrt k) =
        2 * d / Real.sqrt k * (walk d r w * ‖toRd x‖ + walk d r w * ‖toRd w‖) := by
      intro w; ring
    simp only [e]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hone, one_mul]
  refine h1.trans (h2.trans ?_)
  rw [h3]
  have h4 : 2 * d * (‖toRd x‖ + Real.sqrt r) / Real.sqrt k =
      2 * d / Real.sqrt k * (‖toRd x‖ + Real.sqrt r) := by ring
  rw [h4]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hfirst) (by positivity)

end DirectedSandpile
