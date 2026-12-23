/-
The lattice heat kernel: what is used of it, and the `ℓ¹` norms of its differences.

In each coordinate the kernel is the law of the difference of two independent Poisson counts of mean `s`.
The semigroup law is that of the Poisson counts. A first difference costs at most the total variation
of the Poisson mass function, and that is at most twice its largest value, of order `s^{-1/2}`; a second
difference in one direction is a convolution of two first differences at time `s/2`.
-/
import FinalRotors.Ready
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace FinalRotors

open AlignedRotor
open scoped ENNReal Nat

namespace G5a

/-! ### The Poisson mass function -/

/-- The Poisson mass function. -/
noncomputable def po (s : ℝ) (m : ℕ) : ℝ := Real.exp (-s) * s ^ m / m !

theorem po_nonneg {s : ℝ} (hs : 0 ≤ s) (m : ℕ) : 0 ≤ po s m :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hs m)) (Nat.cast_nonneg _)

theorem hasSum_po (s : ℝ) : HasSum (po s) 1 := by
  have h := NormedSpace.expSeries_div_hasSum_exp s
  rw [← Real.exp_eq_exp_ℝ] at h
  have h2 := h.mul_left (Real.exp (-s))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  refine h2.congr_fun fun m => ?_
  unfold po
  ring

theorem po_succ (s : ℝ) (m : ℕ) : po s (m + 1) = po s m * (s / (m + 1)) := by
  unfold po
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-- The sum of two independent counts. -/
theorem po_add (s t : ℝ) (m : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, po s p.1 * po t p.2 = po (s + t) m := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b => po s a * po t b]
  unfold po
  rw [add_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have e := Nat.choose_mul_factorial_mul_factorial h
  have e' : (m.choose a : ℝ) * a ! * (m - a)! = m ! := by exact_mod_cast e
  have c0 : (m.choose a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  have a0 : (a ! : ℝ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have b0 : ((m - a)! : ℝ) ≠ 0 := by exact_mod_cast (m - a).factorial_ne_zero
  rw [← e', neg_add, Real.exp_add]
  field_simp

/-- The Poisson mass as an extended number. -/
noncomputable def qm (s : ℝ) (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (po s m)

theorem tsum_q {s : ℝ} (hs : 0 ≤ s) : ∑' m, qm s m = 1 := by
  unfold qm
  rw [← ENNReal.ofReal_tsum_of_nonneg (po_nonneg hs) (hasSum_po s).summable, (hasSum_po s).tsum_eq,
    ENNReal.ofReal_one]

theorem q_conv {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (g : ℕ → ℝ≥0∞) :
    ∑' m, qm (s + t) m * g m = ∑' a, qm s a * ∑' c, qm t c * g (a + c) := by
  have h1 : ∑' a, qm s a * ∑' c, qm t c * g (a + c) = ∑' p : ℕ × ℕ, qm s p.1 * qm t p.2 * g (p.1 + p.2) := by
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun c => (mul_assoc _ _ _).symm
  rw [h1, ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq
      fun p : ℕ × ℕ => qm s p.1 * qm t p.2 * g (p.1 + p.2),
    ENNReal.tsum_sigma']
  refine tsum_congr fun m => ?_
  rw [tsum_fintype]
  have h2 : ∀ p : Finset.HasAntidiagonal.antidiagonal m,
      (fun p : ℕ × ℕ => qm s p.1 * qm t p.2 * g (p.1 + p.2))
          (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨m, p⟩)
        = (fun p : ℕ × ℕ => qm s p.1 * qm t p.2 * g m) p.1 := by
    intro p
    have hp : p.1.1 + p.1.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
    simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply, hp]
  rw [Finset.sum_congr rfl fun p _ => h2 p,
    Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal m) fun p : ℕ × ℕ => qm s p.1 * qm t p.2 * g m,
    ← Finset.sum_mul]
  congr 1
  unfold qm
  rw [← po_add, ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (po_nonneg hs _) (po_nonneg ht _)]
  exact Finset.sum_congr rfl fun p _ => ENNReal.ofReal_mul (po_nonneg hs _)

/-! ### The difference of two counts -/

/-- The expectation of a function of the difference. -/
noncomputable def Ex (s : ℝ) (g : ℤ → ℝ≥0∞) : ℝ≥0∞ := ∑' a, qm s a * ∑' b : ℕ, qm s b * g ((a : ℤ) - b)

theorem Ex_comm (s t : ℝ) (g : ℤ → ℤ → ℝ≥0∞) :
    Ex s (fun x => Ex t fun y => g x y) = Ex t (fun y => Ex s fun x => g x y) := by
  -- both sides are the same sum over four counts
  have flat : ∀ (u : ℝ) (h : ℤ → ℝ≥0∞), Ex u h = ∑' p : ℕ × ℕ, qm u p.1 * qm u p.2 * h ((p.1 : ℤ) - p.2) := by
    intro u h
    unfold Ex
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun b => (mul_assoc _ _ _).symm
  simp only [flat]
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun p => tsum_congr fun r => by ring

theorem Ex_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (g : ℤ → ℝ≥0∞) :
    Ex (s + t) g = Ex s fun x => Ex t fun y => g (x + y) := by
  unfold Ex
  rw [q_conv hs ht]
  refine tsum_congr fun a => ?_
  congr 1
  -- the second pair: move the sum over `c` outside, then split the other count
  have h1 : ∀ c, ∑' b : ℕ, qm (s + t) b * g (((a + c : ℕ) : ℤ) - b)
      = ∑' b : ℕ, qm s b * ∑' d : ℕ, qm t d * g (((a + c : ℕ) : ℤ) - ((b + d : ℕ) : ℤ)) := fun c =>
    q_conv hs ht fun b => g (((a + c : ℕ) : ℤ) - b)
  simp only [h1]
  have h2 : ∀ (b : ℕ), ∑' c : ℕ, qm t c * ∑' d : ℕ, qm t d * g ((a : ℤ) - b + ((c : ℤ) - d))
      = ∑' c : ℕ, qm t c * ∑' d : ℕ, qm t d * g (((a + c : ℕ) : ℤ) - ((b + d : ℕ) : ℤ)) := fun b =>
    tsum_congr fun c => by
      congr 1
      refine tsum_congr fun d => ?_
      congr 2
      push_cast
      ring
  simp only [h2]
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun c => tsum_congr fun d => by ring

/-- The mass at `n`. -/
noncomputable def Hd (s : ℝ) (n : ℤ) : ℝ≥0∞ := Ex s fun x => if x = n then 1 else 0

theorem tsum_H_mul (s : ℝ) (g : ℤ → ℝ≥0∞) : ∑' n, Hd s n * g n = Ex s g := by
  unfold Hd Ex
  simp only [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  have e : ∑' n, (qm s a * ∑' b : ℕ, qm s b * (if (a : ℤ) - b = n then 1 else 0)) * g n
      = qm s a * ∑' n, (∑' b : ℕ, qm s b * (if (a : ℤ) - b = n then 1 else 0)) * g n := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun n => mul_assoc _ _ _
  rw [e]
  congr 1
  symm
  calc ∑' b : ℕ, qm s b * g ((a : ℤ) - b)
      = ∑' b : ℕ, ∑' n : ℤ, qm s b * ((if (a : ℤ) - b = n then 1 else 0) * g n) := by
        refine tsum_congr fun b => ?_
        rw [ENNReal.tsum_mul_left]
        congr 1
        rw [tsum_eq_single ((a : ℤ) - b) fun n hn => by rw [if_neg (Ne.symm hn), zero_mul], if_pos rfl, one_mul]
    _ = ∑' n : ℤ, ∑' b : ℕ, qm s b * (if (a : ℤ) - b = n then 1 else 0) * g n := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun n => tsum_congr fun b => (mul_assoc _ _ _).symm
    _ = _ := by
        simp only [ENNReal.tsum_mul_right]

theorem H_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℤ) : Hd (s + t) n = ∑' k, Hd s k * Hd t (n - k) := by
  rw [tsum_H_mul s fun k => Hd t (n - k)]
  unfold Hd
  rw [Ex_add hs ht]
  congr 1
  funext x
  congr 1
  funext y
  exact if_congr (by omega) rfl rfl

theorem tsum_H {s : ℝ} (hs : 0 ≤ s) : ∑' n, Hd s n = 1 := by
  have := tsum_H_mul s fun _ => 1
  simp only [mul_one] at this
  rw [this]
  unfold Ex
  simp only [mul_one, tsum_q hs]

/-- The mass function on the integers, zero on the negative ones. -/
noncomputable def P (s : ℝ) (n : ℤ) : ℝ := if 0 ≤ n then po s n.toNat else 0

theorem P_nonneg {s : ℝ} (hs : 0 ≤ s) (n : ℤ) : 0 ≤ P s n := by
  unfold P
  split_ifs
  exacts [po_nonneg hs _, le_rfl]

theorem heat1_neg (s : ℝ) (n : ℤ) : heat1 s (-n) = heat1 s n := by
  unfold heat1
  rw [Int.natAbs_neg]

theorem po_mul_po (s : ℝ) (m k : ℕ) :
    po s m * po s (m + k) = Real.exp (-2 * s) * (s ^ (2 * m + k) / (m ! * (m + k)!)) := by
  unfold po
  have e : Real.exp (-2 * s) = Real.exp (-s) * Real.exp (-s) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  ring

/-- The terms of the series. -/
noncomputable def term (k m : ℕ) (s : ℝ) : ℝ := s ^ (2 * m + k) / (m ! * (m + k)!)

theorem summable_term (k : ℕ) (s : ℝ) : Summable fun m => term k m s := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (s ^ 2)).mul_left (|s| ^ k)) fun m => ?_
  unfold term
  rw [Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m ! : ℝ) * ((m + k)! : ℝ))]
  have e : |s| ^ (2 * m + k) = |s| ^ k * (s ^ 2) ^ m := by
    rw [pow_add, pow_mul, sq_abs, mul_comm]
  have h1 : (1 : ℝ) ≤ ((m + k)! : ℝ) := by exact_mod_cast (m + k).factorial_pos
  have hm : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast m.factorial_pos
  rw [e, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (sq_nonneg _) _)) hm
    (le_mul_of_one_le_right hm.le h1)

theorem heat1_eq (s : ℝ) (n : ℤ) : heat1 s n = Real.exp (-2 * s) * ∑' m, term n.natAbs m s := rfl

theorem summable_po_po (s : ℝ) (k : ℕ) : Summable fun m => po s m * po s (m + k) := by
  simp only [po_mul_po]
  exact (summable_term k s).mul_left _

theorem heat1_eq_po (s : ℝ) (n : ℤ) : heat1 s n = ∑' m, po s m * po s (m + n.natAbs) := by
  unfold heat1
  rw [← tsum_mul_left]
  exact tsum_congr fun m => (po_mul_po s m n.natAbs).symm

theorem heat1_nonneg {s : ℝ} (hs : 0 ≤ s) (n : ℤ) : 0 ≤ heat1 s n := by
  rw [heat1_eq_po]
  exact tsum_nonneg fun m => mul_nonneg (po_nonneg hs _) (po_nonneg hs _)

/-- The kernel as a convolution of the mass function with its reflection. -/
theorem hasSum_heat1 {s : ℝ} (_hs : 0 ≤ s) (n : ℤ) :
    HasSum (fun b : ℕ => po s b * P s (n + b)) (heat1 s n) := by
  rw [heat1_eq_po]
  rcases Int.le_total 0 n with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have e : ∀ b : ℕ, po s b * P s ((k : ℤ) + b) = po s b * po s (b + (k : ℤ).natAbs) := by
      intro b
      unfold P
      rw [if_pos (by omega)]
      congr 2
      omega
    simp only [e]
    exact (summable_po_po s _).hasSum
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨n.natAbs, by omega⟩
    subst hk
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    have z : ∀ b ∈ Finset.range k, po s b * P s (-(k : ℤ) + b) = 0 := by
      intro b hb
      rw [Finset.mem_range] at hb
      unfold P
      rw [if_neg (by omega), mul_zero]
    have shifted : HasSum (fun m => po s (m + k) * P s (-(k : ℤ) + ((m + k : ℕ) : ℤ)))
        (∑' m, po s m * po s (m + k)) := by
      have e : ∀ m : ℕ, po s (m + k) * P s (-(k : ℤ) + ((m + k : ℕ) : ℤ)) = po s m * po s (m + k) := by
        intro m
        unfold P
        rw [if_pos (by omega), mul_comm]
        congr 2
        omega
      simp only [e]
      exact (summable_po_po s k).hasSum
    have := (hasSum_nat_add_iff (f := fun b : ℕ => po s b * P s (-(k : ℤ) + b)) k).mp shifted
    rwa [Finset.sum_eq_zero z, add_zero] at this

theorem ofReal_heat1 {s : ℝ} (hs : 0 ≤ s) (n : ℤ) : ENNReal.ofReal (heat1 s n) = Hd s n := by
  have nn : ∀ b : ℕ, 0 ≤ po s b * P s (n + b) := fun b => mul_nonneg (po_nonneg hs _) (P_nonneg hs _)
  rw [← (hasSum_heat1 hs n).tsum_eq, ENNReal.ofReal_tsum_of_nonneg nn (hasSum_heat1 hs n).summable]
  unfold Hd Ex
  -- exchange the two counts: the first one is the second one shifted by `n`
  have h1 : ∑' a, qm s a * ∑' b : ℕ, qm s b * (if (a : ℤ) - b = n then 1 else 0)
      = ∑' b : ℕ, qm s b * ∑' a : ℕ, qm s a * (if (a : ℤ) - b = n then 1 else 0) := by
    simp only [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun b => tsum_congr fun a => by ring
  rw [h1]
  refine tsum_congr fun b => ?_
  rw [ENNReal.ofReal_mul (po_nonneg hs _)]
  unfold qm
  congr 1
  unfold P
  split_ifs with h
  · rw [tsum_eq_single (n + b).toNat fun a ha => by rw [if_neg (by omega), mul_zero],
      if_pos (by omega), mul_one]
  · rw [ENNReal.ofReal_zero]
    symm
    exact ENNReal.tsum_eq_zero.mpr fun a => by rw [if_neg (by omega), mul_zero]

theorem hasSum_heat1_one {s : ℝ} (hs : 0 ≤ s) : HasSum (heat1 s) 1 := by
  have h : ∑' n, ENNReal.ofReal (heat1 s n) = 1 := by
    simp only [ofReal_heat1 hs]
    exact tsum_H hs
  have h1 := ENNReal.hasSum_toReal (f := fun n => ENNReal.ofReal (heat1 s n)) (by rw [h]; exact ENNReal.one_ne_top)
  have h2 := ENNReal.tsum_toReal_eq (f := fun n => ENNReal.ofReal (heat1 s n)) fun _ => ENNReal.ofReal_ne_top
  rw [h, ENNReal.toReal_one] at h2
  simp only [ENNReal.toReal_ofReal (heat1_nonneg hs _)] at h1 h2
  rwa [← h2] at h1

theorem hasSum_heat1_conv {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℤ) :
    HasSum (fun k => heat1 s k * heat1 t (n - k)) (heat1 (s + t) n) := by
  have nn : ∀ k, 0 ≤ heat1 s k * heat1 t (n - k) := fun k => mul_nonneg (heat1_nonneg hs _) (heat1_nonneg ht _)
  have h : ∑' k, ENNReal.ofReal (heat1 s k * heat1 t (n - k)) = ENNReal.ofReal (heat1 (s + t) n) := by
    rw [ofReal_heat1 (add_nonneg hs ht), H_add hs ht]
    refine tsum_congr fun k => ?_
    rw [ENNReal.ofReal_mul (heat1_nonneg hs _), ofReal_heat1 hs, ofReal_heat1 ht]
  have h1 := ENNReal.hasSum_toReal (f := fun k => ENNReal.ofReal (heat1 s k * heat1 t (n - k)))
    (by rw [h]; exact ENNReal.ofReal_ne_top)
  have h2 := ENNReal.tsum_toReal_eq (f := fun k => ENNReal.ofReal (heat1 s k * heat1 t (n - k)))
    fun _ => ENNReal.ofReal_ne_top
  rw [h, ENNReal.toReal_ofReal (heat1_nonneg (add_nonneg hs ht) _)] at h2
  simp only [ENNReal.toReal_ofReal (nn _)] at h1 h2
  rwa [← h2] at h1

/-! ### The heat equation -/

theorem hasDerivAt_term (k m : ℕ) (s : ℝ) :
    HasDerivAt (term k m) ((2 * m + k : ℕ) * s ^ (2 * m + k - 1) / (m ! * (m + k)!)) s :=
  (hasDerivAt_pow (2 * m + k) s).div_const _

/-- The two halves of the derivative of a term. -/
noncomputable def lower (k m : ℕ) (s : ℝ) : ℝ := m * s ^ (2 * m + k - 1) / (m ! * (m + k)!)

noncomputable def upper (k m : ℕ) (s : ℝ) : ℝ := (m + k : ℕ) * s ^ (2 * m + k - 1) / (m ! * (m + k)!)

theorem lower_succ (k m : ℕ) (s : ℝ) : lower k (m + 1) s = term (k + 1) m s := by
  unfold lower term
  have e1 : 2 * (m + 1) + k - 1 = 2 * m + (k + 1) := by omega
  have e2 : m + 1 + k = m + (k + 1) := by omega
  rw [e1, e2, Nat.factorial_succ m]
  push_cast
  have : (m ! : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have : ((m + (k + 1))! : ℝ) ≠ 0 := by exact_mod_cast (m + (k + 1)).factorial_ne_zero
  field_simp

theorem upper_succ (k m : ℕ) (s : ℝ) : upper (k + 1) m s = term k m s := by
  unfold upper term
  have e1 : 2 * m + (k + 1) - 1 = 2 * m + k := by omega
  have e2 : m + (k + 1) = (m + k) + 1 := by omega
  rw [e1, e2, Nat.factorial_succ (m + k)]
  push_cast
  have : (m ! : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have : ((m + k)! : ℝ) ≠ 0 := by exact_mod_cast (m + k).factorial_ne_zero
  field_simp

theorem hasSum_lower (k : ℕ) (s : ℝ) : HasSum (fun m => lower k m s) (∑' m, term (k + 1) m s) := by
  have h : HasSum (fun m => lower k (m + 1) s) (∑' m, term (k + 1) m s) := by
    simp only [lower_succ]
    exact (summable_term (k + 1) s).hasSum
  have := (hasSum_nat_add_iff (f := fun m => lower k m s) 1).mp h
  simpa [lower] using this

theorem hasSum_upper (k : ℕ) (s : ℝ) :
    HasSum (fun m => upper k m s) (∑' m, term (((k : ℤ) - 1).natAbs) m s) := by
  cases k with
  | zero =>
    have e : ∀ m, upper 0 m s = lower 0 m s := fun m => by unfold upper lower; simp
    have e1 : (((0 : ℕ) : ℤ) - 1).natAbs = 1 := rfl
    simp only [e, e1]
    exact hasSum_lower 0 s
  | succ k =>
    have e1 : (((k + 1 : ℕ) : ℤ) - 1).natAbs = k := by omega
    simp only [upper_succ, e1]
    exact (summable_term k s).hasSum

theorem hasDerivAt_series (k : ℕ) (s : ℝ) :
    HasDerivAt (fun t => ∑' m, term k m t)
      ((∑' m, term (k + 1) m s) + ∑' m, term (((k : ℤ) - 1).natAbs) m s) s := by
  set R : ℝ := |s| + 1 with hR
  have hR0 : 0 < R := by positivity
  have split : ∀ (m : ℕ) (t : ℝ), ((2 * m + k : ℕ) : ℝ) * t ^ (2 * m + k - 1) / (m ! * (m + k)!)
      = lower k m t + upper k m t := by
    intro m t
    unfold lower upper
    push_cast
    ring
  have bound : Summable fun m => lower k m R + upper k m R :=
    (hasSum_lower k R).summable.add (hasSum_upper k R).summable
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun m t => term k m t)
    (g' := fun m t => ((2 * m + k : ℕ) : ℝ) * t ^ (2 * m + k - 1) / (m ! * (m + k)!))
    (t := Set.Ioo (-R) R) (y₀ := s) (y := s) bound isOpen_Ioo isPreconnected_Ioo
    (fun m t _ => hasDerivAt_term k m t) (fun m t ht => ?_)
    (abs_lt.mp (by linarith : |s| < R)) (summable_term k s) (abs_lt.mp (by linarith : |s| < R))
  · simp only [split] at h
    rw [(hasSum_lower k s).summable.tsum_add (hasSum_upper k s).summable, (hasSum_lower k s).tsum_eq,
      (hasSum_upper k s).tsum_eq] at h
    exact h
  · rw [split]
    have ht' : |t| ≤ R := (abs_lt.mpr ht).le
    have pw : |t ^ (2 * m + k - 1)| ≤ R ^ (2 * m + k - 1) := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ht' _
    have le : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → ‖c * t ^ (2 * m + k - 1) / d‖ ≤ c * R ^ (2 * m + k - 1) / d := by
      intro c d hc hd
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pw hc) hd
    exact (norm_add_le _ _).trans (add_le_add (le _ _ (Nat.cast_nonneg _) (by positivity))
      (le _ _ (Nat.cast_nonneg _) (by positivity)))

theorem hasDerivAt_heat1 (s : ℝ) (n : ℤ) :
    HasDerivAt (fun t => heat1 t n) (heat1 s (n + 1) + heat1 s (n - 1) - 2 * heat1 s n) s := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (Real.exp (-2 * s) * -2) s := by
    have := ((hasDerivAt_id s).const_mul (-2)).exp
    simpa using this
  have h := h1.mul (hasDerivAt_series n.natAbs s)
  refine h.congr_deriv ?_
  have key : (∑' m, term (n.natAbs + 1) m s) + ∑' m, term (((n.natAbs : ℤ) - 1).natAbs) m s
      = (∑' m, term (n + 1).natAbs m s) + ∑' m, term (n - 1).natAbs m s := by
    rcases Int.le_total 0 n with h0 | h0
    · have a : (n + 1).natAbs = n.natAbs + 1 := by omega
      have b : (n - 1).natAbs = ((n.natAbs : ℤ) - 1).natAbs := by omega
      rw [a, b]
    · have a : (n - 1).natAbs = n.natAbs + 1 := by omega
      have b : (n + 1).natAbs = ((n.natAbs : ℤ) - 1).natAbs := by omega
      rw [a, b, add_comm]
  rw [key]
  simp only [heat1_eq]
  ring

/-! ### The total variation of the Poisson mass function -/

theorem po_le_succ {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (h : (m : ℝ) + 1 ≤ s) : po s m ≤ po s (m + 1) := by
  rw [po_succ]
  refine le_mul_of_one_le_right (po_nonneg hs _) ?_
  rw [one_le_div (by positivity)]
  exact h

theorem po_succ_le {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (h : s ≤ (m : ℝ) + 1) : po s (m + 1) ≤ po s m := by
  rw [po_succ]
  refine mul_le_of_le_one_right (po_nonneg hs _) ?_
  rw [div_le_one (by positivity)]
  exact h

/-- The mode is `⌊s⌋`, and it is at most `e / √s`. -/
theorem po_mode_le {s : ℝ} (hs : 0 < s) : po s ⌊s⌋₊ ≤ Real.exp 1 / Real.sqrt s := by
  set m0 := ⌊s⌋₊ with hm0
  set r := Real.sqrt s with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hs
  have hrr : r * r = s := Real.mul_self_sqrt hs.le
  set J := ⌊r⌋₊ with hJ
  have hm0s : (m0 : ℝ) ≤ s := Nat.floor_le hs.le
  have hJr : (J : ℝ) ≤ r := Nat.floor_le hr0.le
  -- the next `J` masses are not much smaller than the mode
  have step : ∀ j : ℕ, j ≤ J → po s m0 * Real.exp (-(j / r)) ≤ po s (m0 + j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have hj' : ((j : ℝ) + 1) ≤ r := by
        have : ((j + 1 : ℕ) : ℝ) ≤ J := by exact_mod_cast hj
        push_cast at this
        linarith
      have ratio : Real.exp (-(1 / r)) ≤ s / (((m0 + j : ℕ) : ℝ) + 1) := by
        have h2 : (((m0 + j : ℕ) : ℝ) + 1) ≤ s * (1 + 1 / r) := by
          have e : s * (1 + 1 / r) = s + r := by
            rw [← hrr]; field_simp
          push_cast
          linarith
        have h3 := Real.add_one_le_exp (1 / r)
        rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
        refine h2.trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) hs.le
      have h4 := mul_le_mul h1 ratio (Real.exp_pos _).le (po_nonneg hs.le _)
      rw [← po_succ, mul_assoc, ← Real.exp_add] at h4
      have e : -(((j + 1 : ℕ) : ℝ) / r) = -((j : ℝ) / r) + -(1 / r) := by
        push_cast; ring
      rw [e, ← add_assoc]
      exact h4
  have low : ∀ j ∈ Finset.range (J + 1), po s m0 * Real.exp (-1) ≤ po s (m0 + j) := by
    intro j hj
    have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (po_nonneg hs.le _))
      (step j hj')
    rw [div_le_one hr0]
    exact le_trans (by exact_mod_cast hj') hJr
  have mass : ∑ j ∈ Finset.range (J + 1), po s (m0 + j) ≤ 1 := by
    have h1 := Finset.sum_range_add (po s) m0 (J + 1)
    have h2 : ∑ x ∈ Finset.range (m0 + (J + 1)), po s x ≤ 1 := by
      rw [← (hasSum_po s).tsum_eq]
      exact (hasSum_po s).summable.sum_le_tsum _ fun i _ => po_nonneg hs.le i
    have h3 : 0 ≤ ∑ x ∈ Finset.range m0, po s x := Finset.sum_nonneg fun i _ => po_nonneg hs.le i
    linarith
  have h := (Finset.sum_le_sum low).trans mass
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have hJ1 : r ≤ ((J + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one r
    push_cast
    exact this.le
  have h2 : r * (po s m0 * Real.exp (-1)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hJ1 (mul_nonneg (po_nonneg hs.le _) (Real.exp_pos _).le)).trans h
  rw [le_div_iff₀ hr0]
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
  have e : r * (po s m0 * Real.exp (-1)) * Real.exp 1 = po s m0 * r := by
    have : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc r * (po s m0 * Real.exp (-1)) * Real.exp 1
        = po s m0 * r * (Real.exp (-1) * Real.exp 1) := by ring
      _ = po s m0 * r := by rw [this, mul_one]
  rwa [e, one_mul] at h3

/-- The total variation on the naturals, with the jump from zero. -/
theorem variation_sum_le {s : ℝ} (hs : 0 ≤ s) (N : ℕ) :
    po s 0 + ∑ m ∈ Finset.range N, |po s (m + 1) - po s m| ≤ 2 * po s ⌊s⌋₊ := by
  set m0 := ⌊s⌋₊ with hm0
  have up : ∀ m < m0, |po s (m + 1) - po s m| = po s (m + 1) - po s m := by
    intro m hm
    refine abs_of_nonneg (sub_nonneg.mpr (po_le_succ hs ?_))
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hm
    push_cast at h1
    exact h1.trans (Nat.floor_le hs)
  have down : ∀ m, m0 ≤ m → |po s (m + 1) - po s m| = po s m - po s (m + 1) := by
    intro m hm
    rw [abs_sub_comm]
    refine abs_of_nonneg (sub_nonneg.mpr (po_succ_le hs ?_))
    have h1 : (m0 : ℝ) ≤ m := by exact_mod_cast hm
    have h2 := Nat.lt_floor_add_one s
    rw [← hm0] at h2
    linarith
  have main : ∀ M, po s 0 + ∑ m ∈ Finset.range (m0 + M), |po s (m + 1) - po s m|
      = 2 * po s m0 - po s (m0 + M) := by
    intro M
    rw [Finset.sum_range_add, Finset.sum_congr rfl fun m hm => up m (Finset.mem_range.mp hm),
      Finset.sum_congr rfl fun m _ => down (m0 + m) (Nat.le_add_right _ _), Finset.sum_range_sub (po s)]
    have := Finset.sum_range_sub' (fun m => po s (m0 + m)) M
    simp only [Nat.add_zero, ← Nat.add_assoc] at this
    rw [this]
    ring
  have mono : ∑ m ∈ Finset.range N, |po s (m + 1) - po s m|
      ≤ ∑ m ∈ Finset.range (m0 + N), |po s (m + 1) - po s m| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (Nat.le_add_left _ _))
      fun _ _ _ => abs_nonneg _
  have := main N
  linarith [po_nonneg hs (m0 + N)]

/-- The bound for a first difference. -/
noncomputable def V (s : ℝ) : ℝ := 2 * Real.exp 1 / Real.sqrt s

theorem tsum_abs_P {s : ℝ} (hs : 0 < s) : ∑' n : ℤ, ENNReal.ofReal |P s (n + 1) - P s n| ≤ ENNReal.ofReal (V s) := by
  rw [tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
  have pos : ∀ m : ℕ, P s ((m : ℤ) + 1) - P s m = po s (m + 1) - po s m := by
    intro m
    unfold P
    rw [if_pos (by omega), if_pos (by omega)]
    congr 2
  have neg : ∀ m : ℕ, ENNReal.ofReal |P s (-((m : ℤ) + 1) + 1) - P s (-((m : ℤ) + 1))|
      = if m = 0 then ENNReal.ofReal (po s 0) else 0 := by
    intro m
    have h1 : P s (-((m : ℤ) + 1)) = 0 := if_neg (by omega)
    split_ifs with hm
    · subst hm
      have h2 : P s (-(((0 : ℕ) : ℤ) + 1) + 1) = po s 0 := rfl
      rw [h1, h2, sub_zero, abs_of_nonneg (po_nonneg hs.le _)]
    · have h2 : P s (-((m : ℤ) + 1) + 1) = 0 := if_neg (by omega)
      rw [h1, h2, sub_zero, abs_zero, ENNReal.ofReal_zero]
  simp only [pos, neg]
  rw [tsum_ite_eq, add_comm]
  have h : ∀ N, ENNReal.ofReal (po s 0) + ∑ m ∈ Finset.range N, ENNReal.ofReal |po s (m + 1) - po s m|
      ≤ ENNReal.ofReal (V s) := by
    intro N
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _,
      ← ENNReal.ofReal_add (po_nonneg hs.le _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((variation_sum_le hs.le N).trans ?_)
    have := po_mode_le hs
    unfold V
    rw [mul_div_assoc]
    linarith
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  exact iSup_le h

/-- The first difference of the kernel in one coordinate. -/
noncomputable def d1 (s : ℝ) (n : ℤ) : ℝ := heat1 s (n + 1) - heat1 s n

theorem tsum_abs_d1 {s : ℝ} (hs : 0 < s) : ∑' n, ENNReal.ofReal |d1 s n| ≤ ENNReal.ofReal (V s) := by
  have pt : ∀ n, ENNReal.ofReal |d1 s n| ≤ ∑' b : ℕ, qm s b * ENNReal.ofReal |P s (n + b + 1) - P s (n + b)| := by
    intro n
    have h : HasSum (fun b : ℕ => po s b * (P s (n + b + 1) - P s (n + b))) (d1 s n) := by
      have h1 := (hasSum_heat1 hs.le (n + 1)).sub (hasSum_heat1 hs.le n)
      refine h1.congr_fun fun b => ?_
      rw [add_right_comm n (b : ℤ) 1, mul_sub]
    have e : ∀ b : ℕ, ‖po s b * (P s (n + b + 1) - P s (n + b))‖ = po s b * |P s (n + b + 1) - P s (n + b)| :=
      fun b => by rw [norm_mul, Real.norm_of_nonneg (po_nonneg hs.le _), Real.norm_eq_abs]
    have sm : Summable fun b : ℕ => po s b * |P s (n + b + 1) - P s (n + b)| :=
      h.summable.norm.congr e
    have le : |d1 s n| ≤ ∑' b : ℕ, po s b * |P s (n + b + 1) - P s (n + b)| := by
      rw [← h.tsum_eq, ← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm h.summable.norm).trans (le_of_eq (tsum_congr e))
    refine (ENNReal.ofReal_le_ofReal le).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun b => mul_nonneg (po_nonneg hs.le _) (abs_nonneg _)) sm]
    exact tsum_congr fun b => ENNReal.ofReal_mul (po_nonneg hs.le _)
  refine (ENNReal.tsum_le_tsum pt).trans ?_
  rw [ENNReal.tsum_comm]
  have shift : ∀ b : ℕ, ∑' n : ℤ, qm s b * ENNReal.ofReal |P s (n + b + 1) - P s (n + b)|
      = qm s b * ∑' n : ℤ, ENNReal.ofReal |P s (n + 1) - P s n| := by
    intro b
    rw [ENNReal.tsum_mul_left]
    congr 1
    exact (Equiv.addRight (b : ℤ)).tsum_eq fun m => ENNReal.ofReal |P s (m + 1) - P s m|
  simp only [shift]
  rw [ENNReal.tsum_mul_right, tsum_q hs.le, one_mul]
  exact tsum_abs_P hs

/-- The second difference is the convolution of two first differences at half the time. -/
theorem d2_conv {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℤ) :
    HasSum (fun k => d1 s k * d1 t (n - k)) (d1 (s + t) (n + 1) - d1 (s + t) n) := by
  -- first move one difference to the second factor, then shift to move another to the first
  have first : ∀ m, HasSum (fun k => heat1 s k * d1 t (m - k)) (d1 (s + t) m) := by
    intro m
    have h := (hasSum_heat1_conv hs ht (m + 1)).sub (hasSum_heat1_conv hs ht m)
    refine h.congr_fun fun k => ?_
    unfold d1
    rw [show m - k + 1 = m + 1 - k by ring, mul_sub]
  have shifted : HasSum (fun k => heat1 s (k + 1) * d1 t (n - k)) (d1 (s + t) (n + 1)) := by
    have := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (first (n + 1))
    refine this.congr_fun fun k => ?_
    simp only [Function.comp_apply, Equiv.coe_addRight]
    rw [show n + 1 - (k + 1) = n - k by ring]
  refine (shifted.sub (first n)).congr_fun fun k => ?_
  unfold d1
  ring

theorem tsum_abs_d2 {s : ℝ} (hs : 0 < s) :
    ∑' n, ENNReal.ofReal |d1 s (n + 1) - d1 s n| ≤ ENNReal.ofReal (V (s / 2)) * ENNReal.ofReal (V (s / 2)) := by
  have h2 : 0 < s / 2 := by linarith
  have pt : ∀ n, ENNReal.ofReal |d1 s (n + 1) - d1 s n|
      ≤ ∑' k, ENNReal.ofReal |d1 (s / 2) k| * ENNReal.ofReal |d1 (s / 2) (n - k)| := by
    intro n
    have h := d2_conv h2.le h2.le n
    rw [add_halves] at h
    have le : |d1 s (n + 1) - d1 s n| ≤ ∑' k, |d1 (s / 2) k| * |d1 (s / 2) (n - k)| := by
      rw [← h.tsum_eq, ← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm h.summable.norm).trans
        (le_of_eq (tsum_congr fun k => by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]))
    have sm : Summable fun k => |d1 (s / 2) k| * |d1 (s / 2) (n - k)| :=
      h.summable.norm.congr fun k => by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (ENNReal.ofReal_le_ofReal le).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (abs_nonneg _) (abs_nonneg _)) sm]
    exact tsum_congr fun k => ENNReal.ofReal_mul (abs_nonneg _)
  refine (ENNReal.tsum_le_tsum pt).trans ?_
  rw [ENNReal.tsum_comm]
  have shift : ∀ k : ℤ, ∑' n : ℤ, ENNReal.ofReal |d1 (s / 2) k| * ENNReal.ofReal |d1 (s / 2) (n - k)|
      = ENNReal.ofReal |d1 (s / 2) k| * ∑' n : ℤ, ENNReal.ofReal |d1 (s / 2) n| := by
    intro k
    rw [ENNReal.tsum_mul_left]
    congr 1
    exact (Equiv.subRight k).tsum_eq fun m => ENNReal.ofReal |d1 (s / 2) m|
  simp only [shift]
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul' (tsum_abs_d1 h2) (tsum_abs_d1 h2)

/-! ### Two coordinates -/

theorem hasSum_prod_coords {f g : ℤ → ℝ} {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun x : Z2 => f (x 0) * g (x 1)) (a * b) := by
  have h := summable_mul_of_summable_norm hf.summable.norm hg.summable.norm
  have prod := hf.mul hg h
  exact (finTwoArrowEquiv ℤ).hasSum_iff.mpr prod

/-- From a bound on the extended sum of the absolute values. -/
theorem summable_of_tsum_le {f : ℤ → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∑' n, ENNReal.ofReal |f n| ≤ ENNReal.ofReal B) :
    Summable (fun n => |f n|) ∧ ∑' n, |f n| ≤ B := by
  have ne : ∑' n, ENNReal.ofReal |f n| ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have sm := ENNReal.summable_toReal ne
  simp only [ENNReal.toReal_ofReal (abs_nonneg _)] at sm
  refine ⟨sm, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) sm]
  exact h

theorem norm_prod_le {f g : ℤ → ℝ} {F G : ℝ} (hf : Summable fun n => |f n|) (hF : ∑' n, |f n| ≤ F)
    (hg : Summable fun n => |g n|) (hG : ∑' n, |g n| ≤ G) :
    Summable (fun x : Z2 => |f (x 0) * g (x 1)|) ∧ ∑' x : Z2, |f (x 0) * g (x 1)| ≤ F * G := by
  have h := hasSum_prod_coords hf.hasSum hg.hasSum
  have h' : HasSum (fun x : Z2 => |f (x 0) * g (x 1)|) ((∑' n, |f n|) * ∑' n, |g n|) :=
    h.congr_fun fun x => abs_mul _ _
  refine ⟨h'.summable, h'.tsum_eq.le.trans ?_⟩
  exact mul_le_mul hF hG (tsum_nonneg fun _ => abs_nonneg _)
    (le_trans (tsum_nonneg fun _ => abs_nonneg _) hF)

theorem add_unit0 (x : Z2) : (x + unitStep 0) 0 = x 0 + 1 ∧ (x + unitStep 0) 1 = x 1 := by
  simp [unitStep]

theorem add_unit1 (x : Z2) : (x + unitStep 1) 0 = x 0 ∧ (x + unitStep 1) 1 = x 1 + 1 := by
  simp [unitStep]

end G5a

open G5a

theorem heatKernelFacts_holds : heatKernelFacts := by
  refine ⟨fun x => ?_, fun s x => ?_, fun s hs => ?_, fun s t hs ht x => ?_⟩
  · have z : ∀ n : ℤ, heat1 0 n = if n = 0 then 1 else 0 := by
      intro n
      rw [heat1_eq, mul_zero, Real.exp_zero, one_mul]
      rw [tsum_eq_single 0 fun m hm => by
        unfold term
        rw [zero_pow (by omega), zero_div]]
      unfold term
      split_ifs with h
      · subst h
        simp
      · rw [zero_pow (by omega), zero_div]
    have e : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
      rw [funext_iff, Fin.forall_fin_two]
      rfl
    unfold heat
    rw [z, z]
    by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;> simp [e, h0, h1]
  · have h := (hasDerivAt_heat1 s (x 0)).mul (hasDerivAt_heat1 s (x 1))
    refine h.congr_deriv ?_
    have c0 : (x + step 0) 0 = x 0 + 1 ∧ (x + step 0) 1 = x 1 := by simp [step]
    have c1 : (x + step 1) 0 = x 0 ∧ (x + step 1) 1 = x 1 + 1 := by simp [step]
    have c2 : (x + step 2) 0 = x 0 - 1 ∧ (x + step 2) 1 = x 1 := by simp [step, sub_eq_add_neg]
    have c3 : (x + step 3) 0 = x 0 ∧ (x + step 3) 1 = x 1 - 1 := by simp [step, sub_eq_add_neg]
    rw [Fin.sum_univ_four]
    unfold heat
    rw [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]
    ring
  · exact ⟨fun x => mul_nonneg (heat1_nonneg hs _) (heat1_nonneg hs _),
      by
        have := hasSum_prod_coords (hasSum_heat1_one hs) (hasSum_heat1_one hs)
        rwa [one_mul] at this⟩
  · have h := hasSum_prod_coords (hasSum_heat1_conv hs ht (x 0)) (hasSum_heat1_conv hs ht (x 1))
    refine h.congr_fun fun y => ?_
    unfold heat
    simp only [Pi.sub_apply]
    ring

theorem heatDiff_holds : heatDiff := by
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine ⟨8 * Real.exp 1 ^ 2, fun s hs i => ?_⟩
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have V0 : ∀ t : ℝ, 0 ≤ V t := fun t => div_nonneg (by positivity) (Real.sqrt_nonneg _)
  -- the three one-dimensional norms
  have m := summable_of_tsum_le (f := heat1 s) zero_le_one (by
    rw [ENNReal.ofReal_one]
    refine le_of_eq (Eq.trans (tsum_congr fun n => ?_) (tsum_H hs.le))
    rw [abs_of_nonneg (heat1_nonneg hs.le _), ofReal_heat1 hs.le])
  have f := summable_of_tsum_le (f := d1 s) (V0 s) (tsum_abs_d1 hs)
  have g := summable_of_tsum_le (f := fun n => d1 s (n + 1) - d1 s n) (mul_nonneg (V0 (s / 2)) (V0 (s / 2)))
    (by rw [ENNReal.ofReal_mul (V0 _)]; exact tsum_abs_d2 hs)
  have first : V s ≤ 8 * Real.exp 1 ^ 2 / Real.sqrt s := by
    refine div_le_div_of_nonneg_right ?_ hr.le
    nlinarith
  have sq : V s * V s = 4 * Real.exp 1 ^ 2 / s := by
    unfold V
    rw [div_mul_div_comm, Real.mul_self_sqrt hs.le]
    ring
  have mixed : V s * V s ≤ 8 * Real.exp 1 ^ 2 / s := by
    rw [sq]
    exact div_le_div_of_nonneg_right (by nlinarith) hs.le
  have pure : V (s / 2) * V (s / 2) = 8 * Real.exp 1 ^ 2 / s := by
    unfold V
    rw [div_mul_div_comm, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ s / 2)]
    field_simp
    ring
  -- the differences in the plane are products
  have h0 : ∀ x : Z2, heat s (x + unitStep 0) - heat s x = d1 s (x 0) * heat1 s (x 1) := by
    intro x
    unfold heat d1
    rw [(add_unit0 x).1, (add_unit0 x).2]
    ring
  have h1 : ∀ x : Z2, heat s (x + unitStep 1) - heat s x = heat1 s (x 0) * d1 s (x 1) := by
    intro x
    unfold heat d1
    rw [(add_unit1 x).1, (add_unit1 x).2]
    ring
  have h00 : ∀ x : Z2, heat s (x + unitStep 0 + unitStep 0) - heat s (x + unitStep 0)
      - heat s (x + unitStep 0) + heat s x = (d1 s (x 0 + 1) - d1 s (x 0)) * heat1 s (x 1) := by
    intro x
    unfold heat d1
    rw [(add_unit0 (x + unitStep 0)).1, (add_unit0 (x + unitStep 0)).2, (add_unit0 x).1, (add_unit0 x).2]
    ring
  have h11 : ∀ x : Z2, heat s (x + unitStep 1 + unitStep 1) - heat s (x + unitStep 1)
      - heat s (x + unitStep 1) + heat s x = heat1 s (x 0) * (d1 s (x 1 + 1) - d1 s (x 1)) := by
    intro x
    unfold heat d1
    rw [(add_unit1 (x + unitStep 1)).1, (add_unit1 (x + unitStep 1)).2, (add_unit1 x).1, (add_unit1 x).2]
    ring
  have h01 : ∀ x : Z2, heat s (x + unitStep 0 + unitStep 1) - heat s (x + unitStep 0)
      - heat s (x + unitStep 1) + heat s x = d1 s (x 0) * d1 s (x 1) := by
    intro x
    unfold heat d1
    rw [(add_unit1 (x + unitStep 0)).1, (add_unit1 (x + unitStep 0)).2, (add_unit0 x).1, (add_unit0 x).2,
      (add_unit1 x).1, (add_unit1 x).2]
    ring
  have h10 : ∀ x : Z2, heat s (x + unitStep 1 + unitStep 0) - heat s (x + unitStep 1)
      - heat s (x + unitStep 0) + heat s x = d1 s (x 0) * d1 s (x 1) := by
    intro x
    rw [add_right_comm, ← h01 x]
    ring
  have p0 := norm_prod_le f.1 f.2 m.1 m.2
  have p1 := norm_prod_le m.1 m.2 f.1 f.2
  have p00 := norm_prod_le g.1 g.2 m.1 m.2
  have p11 := norm_prod_le m.1 m.2 g.1 g.2
  have p01 := norm_prod_le f.1 f.2 f.1 f.2
  rw [mul_one] at p0 p00
  rw [one_mul] at p1 p11
  rw [pure] at p00 p11
  revert i
  refine Fin.forall_fin_two.mpr ⟨⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩, ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩⟩
  · simp only [h0]
    exact ⟨p0.1, p0.2.trans first⟩
  · simp only [h00]
    exact p00
  · simp only [h01]
    exact ⟨p01.1, p01.2.trans mixed⟩
  · simp only [h1]
    exact ⟨p1.1, p1.2.trans first⟩
  · simp only [h10]
    exact ⟨p01.1, p01.2.trans mixed⟩
  · simp only [h11]
    exact p11

end FinalRotors

#print axioms FinalRotors.heatKernelFacts_holds
#print axioms FinalRotors.heatDiff_holds
