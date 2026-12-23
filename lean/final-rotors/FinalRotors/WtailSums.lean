/-
Symmetry in final rotors: sums of the exponential weights `W_k^γ`.

For every `γ > 0` the weights times a power of `1 + |k - ζ|` are summable over the lattice and over the
references, with a bound that does not depend on `ζ` (`sum_Z2`, `sum_Ref`, and for a function of at most that
growth `bound_Z2`, `bound_Ref`). Outside the ball of radius `n` around the nearest site the sum gains
`e^{-γn/2}` (`tail_Z2`, `tail_Ref`). `shift` and `ell_le` move the point at which a weight is taken, and
`sum_refs` turns a sum over the references into four sums over the lattice.
-/
import FinalRotors.M0
import FinalRotors.Interfaces

namespace FinalRotors

namespace WtailSums

open AlignedRotor M0

theorem pos (γ : ℝ) (ζ t : ℂ) : 0 < Wtail γ ζ t := Real.exp_pos _

theorem nonneg (γ : ℝ) (ζ t : ℂ) : 0 ≤ Wtail γ ζ t := (pos γ ζ t).le

/-- Moving the point by a bounded amount costs at most a constant factor in the weight. -/
theorem shift {γ : ℝ} (hγ : 0 ≤ γ) (ζ t u : ℂ) :
    Wtail γ ζ (t + u) ≤ Real.exp (γ * (|u.re| + |u.im|)) * Wtail γ ζ t := by
  unfold Wtail
  rw [← Real.exp_add, Real.exp_le_exp, Complex.add_re, Complex.add_im]
  have h : ∀ a b c : ℝ, |a - c| - |b| ≤ |a + b - c| := by
    intro a b c
    have := abs_sub_abs_le_abs_sub (a - c) (-b)
    rw [abs_neg, show a - c - -b = a + b - c by ring] at this
    exact this
  have := mul_le_mul_of_nonneg_left (add_le_add (h t.re u.re ζ.re) (h t.im u.im ζ.im)) hγ
  linarith

/-- The second label of a reference is half a step from the first in each coordinate. -/
theorem ell_le {γ : ℝ} (hγ : 0 ≤ γ) (ζ : ℂ) (a : Ref) :
    Wtail γ ζ (toC a.1.2 + hhalf) ≤ Real.exp γ * Wtail γ ζ (toC a.1.1) := by
  have h := shift hγ ζ (toC a.1.1) (toC a.1.2 + hhalf - toC a.1.1)
  rw [add_sub_cancel] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (nonneg _ _ _))
  have half : ∀ i, |((a.1.2 i : ℤ) : ℝ) + 1 / 2 - (a.1.1 i : ℝ)| = 1 / 2 := by
    intro i
    rcases a.2 i with h | h
    · have : (a.1.2 i : ℝ) = a.1.1 i := by exact_mod_cast sub_eq_zero.1 h
      rw [this, add_sub_cancel_left, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    · have : (a.1.2 i : ℝ) = a.1.1 i - 1 := by
        have h' : a.1.2 i = a.1.1 i - 1 := by omega
        exact_mod_cast h'
      rw [this, show (a.1.1 i : ℝ) - 1 + 1 / 2 - a.1.1 i = -(1 / 2) by ring, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have re : (toC a.1.2 + hhalf - toC a.1.1).re = (a.1.2 0 : ℝ) + 1 / 2 - a.1.1 0 := by
    simp [toC, hhalf]
  have im : (toC a.1.2 + hhalf - toC a.1.1).im = (a.1.2 1 : ℝ) + 1 / 2 - a.1.1 1 := by
    simp [toC, hhalf]
  rw [re, im, half 0, half 1]
  linarith

/-- The distance of `k` from `ζ` against the distance from the nearest site. -/
theorem norm_sub_le (ζ : ℂ) (k : Z2) : ‖toC k - ζ‖ ≤ nl (k - kstar ζ) + 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h : ∀ (a : ℤ) (t : ℝ), |(a : ℝ) - t| ≤ |((a - round t : ℤ) : ℝ)| + 1 / 2 := by
    intro a t
    have h1 := abs_sub_le (a : ℝ) (round t : ℝ) t
    rw [abs_sub_comm (round t : ℝ) t] at h1
    push_cast
    linarith [abs_sub_round t]
  have h0 := h (k 0) ζ.re
  have h1 := h (k 1) ζ.im
  have e0 : (k - kstar ζ) 0 = k 0 - round ζ.re := by simp [kstar]
  have e1 : (k - kstar ζ) 1 = k 1 - round ζ.im := by simp [kstar]
  have re : (toC k - ζ).re = (k 0 : ℝ) - ζ.re := by simp [toC]
  have im : (toC k - ζ).im = (k 1 : ℝ) - ζ.im := by simp [toC]
  unfold nl
  rw [re, im, e0, e1]
  linarith

/-- The weight against the distance from the nearest site. -/
theorem le_center {γ : ℝ} (hγ : 0 ≤ γ) (ζ : ℂ) (k : Z2) :
    Wtail γ ζ (toC k) ≤ Real.exp γ * Real.exp (-(γ * nl (k - kstar ζ))) := by
  unfold Wtail
  rw [← Real.exp_add, Real.exp_le_exp]
  have h : ∀ (a : ℤ) (t : ℝ), |((a - round t : ℤ) : ℝ)| - 1 / 2 ≤ |(a : ℝ) - t| := by
    intro a t
    have h1 := abs_sub_le (a : ℝ) t (round t : ℝ)
    push_cast
    linarith [abs_sub_round t]
  have h0 := h (k 0) ζ.re
  have h1 := h (k 1) ζ.im
  have e0 : (k - kstar ζ) 0 = k 0 - round ζ.re := by simp [kstar]
  have e1 : (k - kstar ζ) 1 = k 1 - round ζ.im := by simp [kstar]
  have re : (toC k).re = (k 0 : ℝ) := by simp [toC]
  have im : (toC k).im = (k 1 : ℝ) := by simp [toC]
  have := mul_le_mul_of_nonneg_left (add_le_add h0 h1) hγ
  unfold nl
  rw [re, im, e0, e1]
  linarith

private theorem pow_le_exp {c : ℝ} (hc : 0 < c) (p : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (2 + t) ^ p ≤ p.factorial / c ^ p * Real.exp (2 * c) * Real.exp (c * t) := by
  have h := Real.pow_div_factorial_le_exp (c * (2 + t)) (by positivity) p
  have hf : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [mul_assoc, ← Real.exp_add, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc p)]
  rw [show 2 * c + c * t = c * (2 + t) by ring]
  linarith

/-- The weights times a power of the distance are summable over the lattice, uniformly in `ζ`. -/
theorem sum_Z2 {γ : ℝ} (hγ : 0 < γ) (p : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ ζ : ℂ,
      Summable (fun k : Z2 => Wtail γ ζ (toC k) * (1 + ‖toC k - ζ‖) ^ p) ∧
      ∑' k : Z2, Wtail γ ζ (toC k) * (1 + ‖toC k - ζ‖) ^ p ≤ S := by
  set M : ℝ := Real.exp γ * (p.factorial / (γ / 2) ^ p * Real.exp (2 * (γ / 2))) with hM
  set g : Z2 → ℝ := fun j => M * Real.exp (-(γ / 2 * nl j)) with hg
  have gs : Summable g := (summable_exp_nl (half_pos hγ)).mul_left M
  have g0 : ∀ j, 0 ≤ g j := fun j => by positivity
  refine ⟨∑' j, g j, tsum_nonneg g0, fun ζ => ?_⟩
  have le : ∀ k : Z2, Wtail γ ζ (toC k) * (1 + ‖toC k - ζ‖) ^ p ≤ g (k - kstar ζ) := by
    intro k
    set t := nl (k - kstar ζ) with ht
    have t0 : 0 ≤ t := nl_nonneg _
    have h1 : (1 + ‖toC k - ζ‖) ^ p ≤ (2 + t) ^ p :=
      pow_le_pow_left₀ (by positivity) (by linarith [norm_sub_le ζ k]) p
    have h2 := h1.trans (pow_le_exp (half_pos hγ) p t0)
    refine (mul_le_mul (le_center hγ.le ζ k) h2 (by positivity) (by positivity)).trans (le_of_eq ?_)
    have e : Real.exp (-(γ * t)) * Real.exp (γ / 2 * t) = Real.exp (-(γ / 2 * t)) := by
      rw [← Real.exp_add]
      ring_nf
    simp only [hg, hM, ← ht, ← e]
    ring
  have s2 : Summable fun k => g (k - kstar ζ) := (Equiv.subRight (kstar ζ)).summable_iff.2 gs
  have s1 : Summable fun k : Z2 => Wtail γ ζ (toC k) * (1 + ‖toC k - ζ‖) ^ p :=
    s2.of_nonneg_of_le (fun k => mul_nonneg (nonneg _ _ _) (by positivity)) le
  exact ⟨s1, (s1.tsum_le_tsum le s2).trans_eq ((Equiv.subRight (kstar ζ)).tsum_eq g)⟩

/-- A reference is its first label and, in each coordinate, the choice of one of the two second labels. -/
def refEquiv : Z2 × (Fin 2 → Bool) ≃ Ref where
  toFun a := ⟨(a.1, fun i => if a.2 i then a.1 i - 1 else a.1 i), fun i => by
    cases h : a.2 i <;> simp [h]⟩
  invFun r := (r.1.1, fun i => decide (r.1.2 i - r.1.1 i = -1))
  left_inv a := by
    refine Prod.ext rfl (funext fun i => ?_)
    cases h : a.2 i <;> simp [h]
  right_inv r := by
    refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
    rcases r.2 i with h | h
    · have : r.1.2 i = r.1.1 i := sub_eq_zero.1 h
      simp [this]
    · have : r.1.2 i = r.1.1 i - 1 := by omega
      simp [this]

/-- A sum over the references of a function of the first label is four times the sum over the lattice. -/
theorem sum_refs {f : Z2 → ℝ} (hf : Summable f) :
    Summable (fun a : Ref => f a.1.1) ∧ ∑' a : Ref, f a.1.1 = 4 * ∑' k : Z2, f k := by
  have one : Summable fun _ : Fin 2 → Bool => (1 : ℝ) := Summable.of_finite
  have s : Summable fun a : Z2 × (Fin 2 → Bool) => f a.1 := by
    have h := Summable.mul_of_nonneg hf.norm one (fun _ => norm_nonneg _) (fun _ => zero_le_one)
    exact Summable.of_norm (h.congr fun a => mul_one _)
  have s' : Summable fun a : Ref => f a.1.1 := refEquiv.summable_iff.1 s
  refine ⟨s', ?_⟩
  rw [← refEquiv.tsum_eq fun a : Ref => f a.1.1]
  show ∑' a : Z2 × (Fin 2 → Bool), f a.1 = _
  rw [s.tsum_prod' fun k => Summable.of_finite, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype]
  show ∑ _b : Fin 2 → Bool, f k = 4 * f k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  norm_num

/-- `sum_Z2` over the references. -/
theorem sum_Ref {γ : ℝ} (hγ : 0 < γ) (p : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ ζ : ℂ,
      Summable (fun a : Ref => Wtail γ ζ (toC a.1.1) * (1 + ‖toC a.1.1 - ζ‖) ^ p) ∧
      ∑' a : Ref, Wtail γ ζ (toC a.1.1) * (1 + ‖toC a.1.1 - ζ‖) ^ p ≤ S := by
  obtain ⟨S, S0, h⟩ := sum_Z2 hγ p
  refine ⟨4 * S, by positivity, fun ζ => ?_⟩
  obtain ⟨s, le⟩ := h ζ
  obtain ⟨s', e⟩ := sum_refs s
  exact ⟨s', e.trans_le (by linarith)⟩

private theorem bound_of {ι : Type*} {w g f : ι → ℝ} {C S : ℝ} (hC : 0 ≤ C) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, |f i| ≤ C * g i) (s : Summable fun i => w i * g i) (le : ∑' i, w i * g i ≤ S) :
    Summable (fun i => w i * f i) ∧ |∑' i, w i * f i| ≤ C * S := by
  have h : ∀ i, ‖w i * f i‖ ≤ C * (w i * g i) := by
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw i)]
    calc w i * |f i| ≤ w i * (C * g i) := mul_le_mul_of_nonneg_left (hf i) (hw i)
      _ = C * (w i * g i) := by ring
  have sC := s.mul_left C
  have sn : Summable fun i => ‖w i * f i‖ := sC.of_nonneg_of_le (fun _ => norm_nonneg _) h
  refine ⟨sn.of_norm, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm sn).trans ((sn.tsum_le_tsum h sC).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left le hC

/-- A function of polynomial growth in the distance has summable weighted values, with a uniform bound. -/
theorem bound_Z2 {γ : ℝ} (hγ : 0 < γ) (p : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (ζ : ℂ) (C : ℝ) (f : Z2 → ℝ), 0 ≤ C → (∀ k, |f k| ≤ C * (1 + ‖toC k - ζ‖) ^ p) →
      Summable (fun k => Wtail γ ζ (toC k) * f k) ∧ |∑' k, Wtail γ ζ (toC k) * f k| ≤ C * S := by
  obtain ⟨S, S0, h⟩ := sum_Z2 hγ p
  exact ⟨S, S0, fun ζ C f hC hf => bound_of hC (fun _ => nonneg _ _ _) hf (h ζ).1 (h ζ).2⟩

/-- `bound_Z2` over the references. -/
theorem bound_Ref {γ : ℝ} (hγ : 0 < γ) (p : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (ζ : ℂ) (C : ℝ) (f : Ref → ℝ), 0 ≤ C →
      (∀ a, |f a| ≤ C * (1 + ‖toC a.1.1 - ζ‖) ^ p) →
      Summable (fun a : Ref => Wtail γ ζ (toC a.1.1) * f a) ∧
      |∑' a : Ref, Wtail γ ζ (toC a.1.1) * f a| ≤ C * S := by
  obtain ⟨S, S0, h⟩ := sum_Ref hγ p
  exact ⟨S, S0, fun ζ C f hC hf => bound_of hC (fun _ => nonneg _ _ _) hf (h ζ).1 (h ζ).2⟩

/-- Outside the ball a weight is at most `e^{-γn/2}` times a weight of half the exponent. -/
theorem le_of_not_inBall {γ : ℝ} (hγ : 0 ≤ γ) {ζ : ℂ} {n : ℕ} {k : Z2} (h : ¬ InBall n (kstar ζ) k) :
    Wtail γ ζ (toC k) ≤ Real.exp (γ / 2) * Real.exp (-(γ * n / 2)) * Wtail (γ / 2) ζ (toC k) := by
  have far : (n : ℝ) + 1 ≤ nl (k - kstar ζ) := by
    have h' : (n : ℤ) + 1 ≤ |k 0 - kstar ζ 0| + |k 1 - kstar ζ 1| := by
      unfold InBall at h
      omega
    unfold nl
    simp only [Pi.sub_apply]
    exact_mod_cast h'
  have half : Wtail γ ζ (toC k) = Wtail (γ / 2) ζ (toC k) * Wtail (γ / 2) ζ (toC k) := by
    unfold Wtail
    rw [← Real.exp_add]
    ring_nf
  rw [half]
  refine mul_le_mul_of_nonneg_right ?_ (nonneg _ _ _)
  refine (le_center (by positivity : 0 ≤ γ / 2) ζ k).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le)
  have := mul_le_mul_of_nonneg_left far (by positivity : 0 ≤ γ / 2)
  linarith

/-- The sum outside the ball of radius `n` around the nearest site. -/
theorem tail_Z2 {γ : ℝ} (hγ : 0 < γ) (p : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (ζ : ℂ) (n : ℕ),
      Summable (fun k : {k : Z2 // ¬ InBall n (kstar ζ) k} =>
        Wtail γ ζ (toC k.1) * (1 + ‖toC k.1 - ζ‖) ^ p) ∧
      ∑' k : {k : Z2 // ¬ InBall n (kstar ζ) k}, Wtail γ ζ (toC k.1) * (1 + ‖toC k.1 - ζ‖) ^ p
        ≤ S * Real.exp (-(γ * n / 2)) := by
  obtain ⟨S, S0, h⟩ := sum_Z2 (half_pos hγ) p
  refine ⟨Real.exp (γ / 2) * S, by positivity, fun ζ n => ?_⟩
  obtain ⟨s, le⟩ := h ζ
  set E : ℝ := Real.exp (γ / 2) * Real.exp (-(γ * n / 2)) with hE
  set f : Z2 → ℝ := fun k => Wtail γ ζ (toC k) * (1 + ‖toC k - ζ‖) ^ p with hf
  set g : Z2 → ℝ := fun k => Wtail (γ / 2) ζ (toC k) * (1 + ‖toC k - ζ‖) ^ p with hg
  have f0 : ∀ k, 0 ≤ f k := fun k => mul_nonneg (nonneg _ _ _) (by positivity)
  have g0 : ∀ k, 0 ≤ g k := fun k => mul_nonneg (nonneg _ _ _) (by positivity)
  have fg : ∀ k : {k : Z2 // ¬ InBall n (kstar ζ) k}, f k.1 ≤ E * g k.1 := by
    intro k
    simp only [hf, hg]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_of_not_inBall hγ.le k.2) (by positivity)
  have sg : Summable fun k : {k : Z2 // ¬ InBall n (kstar ζ) k} => E * g k.1 :=
    (s.subtype _).mul_left E
  have sf : Summable fun k : {k : Z2 // ¬ InBall n (kstar ζ) k} => f k.1 :=
    sg.of_nonneg_of_le (fun k => f0 _) fg
  refine ⟨sf, (sf.tsum_le_tsum fg sg).trans ?_⟩
  rw [tsum_mul_left]
  have sub : ∑' k : {k : Z2 // ¬ InBall n (kstar ζ) k}, g k.1 ≤ S :=
    (s.tsum_subtype_le g _ g0).trans le
  refine (mul_le_mul_of_nonneg_left sub (by positivity)).trans_eq ?_
  rw [hE]
  ring

/-- `tail_Z2` over the references. -/
theorem tail_Ref {γ : ℝ} (hγ : 0 < γ) (p : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (ζ : ℂ) (n : ℕ),
      Summable (fun a : {a : Ref // ¬ InBall n (kstar ζ) a.1.1} =>
        Wtail γ ζ (toC a.1.1.1) * (1 + ‖toC a.1.1.1 - ζ‖) ^ p) ∧
      ∑' a : {a : Ref // ¬ InBall n (kstar ζ) a.1.1}, Wtail γ ζ (toC a.1.1.1) * (1 + ‖toC a.1.1.1 - ζ‖) ^ p
        ≤ S * Real.exp (-(γ * n / 2)) := by
  classical
  obtain ⟨S, S0, h⟩ := tail_Z2 hγ p
  refine ⟨4 * S, by positivity, fun ζ n => ?_⟩
  obtain ⟨s, le⟩ := h ζ n
  set f : Z2 → ℝ := fun k => Wtail γ ζ (toC k) * (1 + ‖toC k - ζ‖) ^ p with hf
  set A : Set Z2 := {k | ¬ InBall n (kstar ζ) k} with hA
  have sA : Summable (A.indicator f) := (summable_subtype_iff_indicator (s := A)).1 s
  obtain ⟨s', e⟩ := sum_refs sA
  set B : Set Ref := {a | ¬ InBall n (kstar ζ) a.1.1} with hB
  have ind : (fun a : Ref => A.indicator f a.1.1) = B.indicator fun a => f a.1.1 := by
    funext a
    by_cases ha : a.1.1 ∈ A
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (show a ∈ B from ha)]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (show a ∉ B from ha)]
  rw [ind] at s' e
  refine ⟨(summable_subtype_iff_indicator (s := B)).2 s', ?_⟩
  show ∑' a : B, f a.1.1.1 ≤ _
  rw [tsum_subtype B fun a : Ref => f a.1.1, e, ← tsum_subtype A f, mul_assoc]
  exact mul_le_mul_of_nonneg_left le (by norm_num)

end WtailSums

end FinalRotors
