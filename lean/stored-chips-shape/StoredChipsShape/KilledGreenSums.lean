import StoredChipsShape.Claims
import ArwPoint.GreenBox
import ArwStacks.GreenPointwiseAll

/-!
Sums and rescaled bounds for the Green function of the killing box, used for its size
(S l.369-373).
-/

open MeasureTheory Filter
open scoped ENNReal Topology
open ArwMonotonicity ArwDensity ArwStacks ArwPoint
open StoredChips (centred)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape.GreenSums

variable {d : ℕ}

/-- A sum over a centred box of a function of the maximum norm, shell by shell. -/
private lemma sum_shells (hd : 1 ≤ d) (f : ℕ → ℝ) (hf : ∀ s, 0 ≤ f s) (M : ℕ) :
    ∑ x ∈ box d M, f (supNorm x)
      ≤ 2 * d * 3 ^ (d - 1) * ∑ s ∈ Finset.range (M + 1), ((s : ℝ) + 1) ^ (d - 1) * f s := by
  have hc : (1 : ℝ) ≤ 2 * d * 3 ^ (d - 1) := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : (1 : ℝ) ≤ 3 ^ (d - 1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (by linarith) h2
  induction M with
  | zero =>
    have h : ∀ x ∈ box d 0, f (supNorm x) = f 0 := fun x hx => by
      rw [Nat.le_zero.1 ((mem_box_iff_supNorm 0 x).1 hx)]
    rw [Finset.sum_congr rfl h, Finset.sum_const, card_box]
    simpa using le_mul_of_one_le_left (hf 0) hc
  | succ M ih =>
    have hsub : box d M ⊆ box d (M + 1) := fun x hx =>
      (mem_box_iff_supNorm _ _).2 (((mem_box_iff_supNorm _ _).1 hx).trans (Nat.le_succ M))
    have hsh : ∀ x ∈ box d (M + 1) \ box d M, f (supNorm x) = f (M + 1) := by
      intro x hx
      rw [Finset.mem_sdiff, mem_box_iff_supNorm, mem_box_iff_supNorm] at hx
      rw [show supNorm x = M + 1 by omega]
    have hcard : (((box d (M + 1) \ box d M).card : ℕ) : ℝ)
        ≤ 2 * d * 3 ^ (d - 1) * ((M : ℝ) + 2) ^ (d - 1) := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), card_box,
        card_box]
      have h := abs_pow_sub_pow_le (2 * (M : ℝ) + 3) (2 * M + 1) d
      rw [show 2 * (M : ℝ) + 3 - (2 * M + 1) = 2 by ring, abs_two,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * M + 3),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * M + 1), max_eq_left (by linarith)] at h
      have h' : (2 * (M : ℝ) + 3) ^ (d - 1) ≤ 3 ^ (d - 1) * ((M : ℝ) + 2) ^ (d - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]) _
      have h'' := mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ 2 * d)
      push_cast
      rw [show 2 * ((M : ℝ) + 1) + 1 = 2 * M + 3 by ring]
      refine (le_abs_self _).trans (h.trans ?_)
      linarith
    rw [← Finset.sum_sdiff hsub, Finset.sum_range_succ _ (M + 1), mul_add, add_comm]
    refine add_le_add ih ?_
    rw [Finset.sum_congr rfl hsh, Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (hf _)).trans (le_of_eq ?_)
    push_cast
    ring

private lemma mem_centred {x y : Site d} {L : ℕ} : y ∈ centred x L ↔ ∀ i, |y i - x i| < L := by
  simp only [centred, Fintype.mem_piFinset, Finset.mem_Ioo, abs_lt]
  exact forall_congr' fun i => by omega

lemma centred_zero_eq (L : ℕ) : centred (0 : Site d) (L + 1) = box d L := by
  ext y
  rw [mem_centred, mem_box_iff_supNorm, supNorm, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies, Pi.zero_apply, sub_zero, Int.abs_eq_natAbs]
  exact forall_congr' fun i => by omega

lemma one_le_scale {n : ℕ} (hn : 1 ≤ n) : 1 ≤ scale d n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by positivity)

lemma scale_pow (hd : d ≠ 0) (n : ℕ) : scale d n ^ d = (n : ℝ) :=
  Real.rpow_inv_natCast_pow n.cast_nonneg hd

/-- `n / R^2 = R^(d-2)`. -/
private lemma ratio_eq (hd : d ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / scale d n ^ 2 = scale d n ^ ((d : ℤ) - 2) := by
  have h : scale d n ≠ 0 := (zero_lt_one.trans_le (one_le_scale hn)).ne'
  rw [zpow_sub₀ h, zpow_natCast, scale_pow hd]
  norm_num

private lemma log_part {A R s J : ℝ} (hA : 0 ≤ A) (hAJ : A ≤ J * R) (hJ : 1 ≤ J) (hR : 0 < R)
    (hs : 0 < s) : max (Real.log (A / s)) 0 ≤ Real.log J + max (Real.log (R / s)) 0 := by
  have hJ0 : 0 ≤ Real.log J := Real.log_nonneg hJ
  refine max_le ?_ (add_nonneg hJ0 (le_max_right _ _))
  rcases hA.eq_or_lt with h | h
  · rw [← h, zero_div, Real.log_zero]
    exact add_nonneg hJ0 (le_max_right _ _)
  · have h1 : Real.log (A / s) ≤ Real.log (J * (R / s)) := by
      refine Real.log_le_log (div_pos h hs) ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hAJ hs.le
    rw [Real.log_mul (by linarith) (div_pos hR hs).ne'] at h1
    exact h1.trans (add_le_add le_rfl (le_max_left _ _))

/-- The sum over the sites with maximum norm at most `M`, for `d > 2`. -/
lemma sum_high (hd : 2 < d) {C : ℝ} (hC : 0 ≤ C) (M : ℕ) :
    ∑ x ∈ box d M, C * (1 + (supNorm x : ℝ)) ^ ((2 : ℤ) - d)
      ≤ 2 * d * 3 ^ (d - 1) * (C * ((M : ℝ) + 1) ^ 2) := by
  have hf : ∀ s : ℕ, 0 ≤ C * (1 + (s : ℝ)) ^ ((2 : ℤ) - d) := fun s =>
    mul_nonneg hC (zpow_nonneg (by positivity) _)
  refine (sum_shells (by omega) (fun s => C * (1 + (s : ℝ)) ^ ((2 : ℤ) - d)) hf M).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h : ∀ s ∈ Finset.range (M + 1),
      ((s : ℝ) + 1) ^ (d - 1) * (C * (1 + (s : ℝ)) ^ ((2 : ℤ) - d)) ≤ C * ((M : ℝ) + 1) := by
    intro s hs
    have hs0 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have e : ((s : ℝ) + 1) ^ (d - 1) * (1 + (s : ℝ)) ^ ((2 : ℤ) - d) = (s : ℝ) + 1 := by
      rw [add_comm (1 : ℝ), ← zpow_natCast, ← zpow_add₀ hs0.ne',
        show ((d - 1 : ℕ) : ℤ) + (2 - (d : ℤ)) = 1 by omega, zpow_one]
    rw [mul_left_comm, e]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have : (s : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    linarith
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The same sum for `d = 2`. -/
lemma sum_planar {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (M : ℕ) :
    ∑ x ∈ box 2 M, C * (1 + max (Real.log (A / (1 + (supNorm x : ℝ)))) 0)
      ≤ 2 * (2 : ℕ) * 3 ^ (2 - 1) *
        (C * ((M : ℝ) + 1) ^ 2 * (2 + max (Real.log (A / ((M : ℝ) + 1))) 0)) := by
  set P := max (Real.log (A / ((M : ℝ) + 1))) 0 with hP
  have hP0 : 0 ≤ P := le_max_right _ _
  have hf : ∀ s : ℕ, 0 ≤ C * (1 + max (Real.log (A / (1 + (s : ℝ)))) 0) := fun s =>
    mul_nonneg hC (add_nonneg zero_le_one (le_max_right _ _))
  refine (sum_shells (d := 2) (by omega)
    (fun s => C * (1 + max (Real.log (A / (1 + (s : ℝ)))) 0)) hf M).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h : ∀ s ∈ Finset.range (M + 1),
      ((s : ℝ) + 1) ^ (2 - 1) * (C * (1 + max (Real.log (A / (1 + (s : ℝ)))) 0))
        ≤ C * ((M : ℝ) + 1) * (2 + P) := by
    intro s hs
    have hsM : (s : ℝ) + 1 ≤ (M : ℝ) + 1 := by
      have : (s : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
      linarith
    have hs0 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hM0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    set t := ((M : ℝ) + 1) / ((s : ℝ) + 1) with ht
    have ht1 : 1 ≤ t := (one_le_div hs0).2 hsM
    have hlog : max (Real.log (A / (1 + (s : ℝ)))) 0 ≤ P + Real.log t := by
      refine max_le ?_ (add_nonneg hP0 (Real.log_nonneg ht1))
      rcases hA.eq_or_lt with h0 | h0
      · rw [← h0, zero_div, Real.log_zero]
        exact add_nonneg hP0 (Real.log_nonneg ht1)
      · have e : A / (1 + (s : ℝ)) = A / ((M : ℝ) + 1) * t := by
          rw [ht, add_comm (1 : ℝ)]
          field_simp
        rw [e, Real.log_mul (div_pos h0 hM0).ne' (by linarith)]
        exact add_le_add (le_max_left _ _) le_rfl
    have hst : ((s : ℝ) + 1) * Real.log t ≤ (M : ℝ) + 1 := by
      have h1 := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ht1)
      have h2 := mul_le_mul_of_nonneg_left h1 hs0.le
      have e : ((s : ℝ) + 1) * (t - 1) = ((M : ℝ) + 1) - ((s : ℝ) + 1) := by
        rw [ht]
        field_simp
      linarith
    rw [show 2 - 1 = 1 from rfl, pow_one, mul_left_comm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h3 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hlog) hs0.le
    have h4 := mul_le_mul_of_nonneg_right hsM (add_nonneg zero_le_one hP0)
    linarith
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The bounds for the Green function of a box, rescaled: for large killing boxes. -/
lemma large_bound {C : ℝ} (hC : 0 < C) {J n L : ℕ} (hd : 2 ≤ d) (hJ : 1 ≤ J) (hn : 1 ≤ n)
    (hLJ : (L : ℝ) ≤ J * scale d n)
    (hG : ∀ x ∈ box d L,
      (d = 2 → greenAt d (box d L) 0 x ≤
        C * (1 + max (Real.log ((L : ℝ) / (1 + (supNorm x : ℝ)))) 0)) ∧
      (2 < d → greenAt d (box d L) 0 x ≤ C * (1 + (supNorm x : ℝ)) ^ ((2 : ℤ) - d)))
    (x : Site d) :
    (d = 2 → (n : ℝ) / scale d n ^ 2 * greenAt d (box d L) 0 x ≤
        C * (1 + Real.log J) *
          (1 + max (Real.log (scale d n / (1 + (supNorm x : ℝ)))) 0)) ∧
      (2 < d → (n : ℝ) / scale d n ^ 2 * greenAt d (box d L) 0 x ≤
        C * ((1 + (supNorm x : ℝ)) / scale d n) ^ ((2 : ℤ) - d)) := by
  have hd0 : d ≠ 0 := by omega
  have hR1 : 1 ≤ scale d n := one_le_scale hn
  have hR : 0 < scale d n := zero_lt_one.trans_le hR1
  have hs : (0 : ℝ) < 1 + (supNorm x : ℝ) := by positivity
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hlJ : 0 ≤ Real.log J := Real.log_nonneg hJ1
  rw [ratio_eq hd0 hn]
  have hzero : x ∉ box d L → greenAt d (box d L) 0 x = 0 := fun hx =>
    dite_eq_right fun h => hx h.2
  constructor
  · intro h2
    have e0 : (d : ℤ) - 2 = 0 := by omega
    rw [e0, zpow_zero, one_mul]
    set Q := max (Real.log (scale d n / (1 + (supNorm x : ℝ)))) 0 with hQ
    have hQ0 : 0 ≤ Q := le_max_right _ _
    by_cases hx : x ∈ box d L
    · refine ((hG x hx).1 h2).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      have h := log_part (R := scale d n) L.cast_nonneg hLJ hJ1 hR hs
      rw [← hQ] at h
      have := mul_nonneg hlJ hQ0
      linarith
    · rw [hzero hx]
      exact mul_nonneg (mul_nonneg hC.le (by linarith)) (by linarith)
  · intro h2
    by_cases hx : x ∈ box d L
    · refine (mul_le_mul_of_nonneg_left ((hG x hx).2 h2) (zpow_nonneg hR.le _)).trans
        (le_of_eq ?_)
      rw [div_zpow, show (d : ℤ) - 2 = -((2 : ℤ) - d) by ring, zpow_neg]
      ring
    · rw [hzero hx, mul_zero]
      exact mul_nonneg hC.le (zpow_nonneg (div_nonneg hs.le hR.le) _)

/-- The integral over a ball of a field on the cells is at most the sum over the sites met. -/
lemma ball_le (b0a : CellsAndLaplacian) [NeZero d] {R b : ℝ} (hR : 0 < R) (_hb : 0 ≤ b)
    (g h : Site d → ℝ) (hgh : ∀ y, g y ≤ h y) (h0 : ∀ y, 0 ≤ h y) :
    ∫⁻ x in Metric.closedBall (0 : Pt d) b, ENNReal.ofReal (g (cellOf R x))
      ≤ ENNReal.ofReal ((R ^ d)⁻¹ * ∑ y ∈ box d (⌊R * b⌋₊ + 1), h y) := by
  set M := ⌊R * b⌋₊ + 1 with hM
  have hcell := (b0a d).1 R hR
  have hin : ∀ x ∈ Metric.closedBall (0 : Pt d) b, cellOf R x ∈ box d M := by
    intro x hx
    rw [mem_box_iff_supNorm, supNorm, Finset.sup_le_iff]
    intro k _
    have hxk : |x k| ≤ b := by
      have h1 := PiLp.norm_apply_le x k
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (by simpa using hx)
    have h2 : |R * x k| ≤ R * b := by
      rw [abs_mul, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left hxk hR.le
    have h3 : R * b < (⌊R * b⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h4 := abs_le.1 h2
    have h5 : ⌊R * x k⌋ < (M : ℤ) := by
      rw [Int.floor_lt, hM]
      push_cast
      linarith
    have h6 : -(M : ℤ) ≤ ⌊R * x k⌋ := by
      rw [Int.le_floor, hM]
      push_cast
      linarith
    change (⌊R * x k⌋).natAbs ≤ M
    omega
  have hpt : ∀ x ∈ Metric.closedBall (0 : Pt d) b, ENNReal.ofReal (g (cellOf R x))
      ≤ ∑ y ∈ box d M, {z : Pt d | cellOf R z = y}.indicator
          (fun _ => ENNReal.ofReal (h y)) x := by
    intro x hx
    refine (ENNReal.ofReal_le_ofReal (hgh _)).trans ?_
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => bot_le) (hin x hx))
    rw [Set.indicator_of_mem (show x ∈ {z : Pt d | cellOf R z = cellOf R x} from rfl)]
  refine (setLIntegral_mono' measurableSet_closedBall hpt).trans
    ((setLIntegral_le_lintegral _ _).trans (le_of_eq ?_))
  rw [lintegral_finsetSum _ fun y _ => measurable_const.indicator (hcell y).1,
    Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
      fun y _ => mul_nonneg (inv_nonneg.2 (pow_nonneg hR.le _)) (h0 y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [lintegral_indicator_const (hcell y).1, (hcell y).2, mul_comm (R ^ d)⁻¹,
    ENNReal.ofReal_mul (h0 y)]

end HeightStacks.Shape.GreenSums
