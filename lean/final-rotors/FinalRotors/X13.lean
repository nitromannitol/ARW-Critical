/-
Symmetry in final rotors: a simple essential closed walk on the torus has turning
number zero.

The walk, unrolled, is a simple path with a drift. Started at a point that is lowest across the
drift, it lies in one half plane seen from both ends after any number of periods, so its turning
stays bounded (`abs_sum_turn_le`); no closing arc is needed. The turning is additive over periods,
hence zero.
-/
import FinalRotors.Ready

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

private lemma toC_mulG' (q z : Z2) : toC (mulG q z) = toC q * toC z := by
  apply Complex.ext <;> simp [toC, mulG]

private lemma toC_add' (a b : Z2) : toC (a + b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC]

private lemma toC_zsmul' (n : ℤ) (a : Z2) : toC (n • a) = (n : ℂ) * toC a := by
  apply Complex.ext <;> simp [toC]

private lemma toC_eq_zero' {a : Z2} (h : toC a = 0) : a = 0 := by
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp [toC] at h0 h1
  funext i
  fin_cases i
  · exact h0
  · exact h1

private lemma mulG_zsmul' (q h : Z2) (a : ℤ) : mulG q (a • h) = a • mulG q h := by
  funext i
  fin_cases i <;> simp [mulG] <;> ring

private lemma sum_periodic_shift {f : ℕ → ℤ} {p : ℕ} (hf : ∀ n, f (n + p) = f n) (s : ℕ) :
    ∑ k ∈ Finset.range p, f (s + k) = ∑ k ∈ Finset.range p, f k := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 := Finset.sum_range_succ (fun k => f (s + k)) p
    have h2 := Finset.sum_range_succ' (fun k => f (s + k)) p
    rw [hf s] at h1
    simp only [add_zero] at h2
    rw [← ih]
    simp only [show ∀ k, s + 1 + k = s + (k + 1) from fun k => by omega]
    omega

private lemma sum_periods {f : ℕ → ℤ} {p : ℕ} (hf : ∀ n, f (n + p) = f n) (s a : ℕ) :
    ∑ k ∈ Finset.range (a * p), f (s + k) = a * ∑ k ∈ Finset.range p, f k := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : ∑ k ∈ Finset.range p, f (s + (a * p + k)) = ∑ k ∈ Finset.range p, f k := by
      simp only [← add_assoc s (a * p)]
      exact sum_periodic_shift hf _
    rw [add_mul, one_mul, Finset.sum_range_add, ih, h]
    push_cast
    ring

/-- A simple essential closed walk on the torus has turning number zero. -/
theorem essentialTurning_holds : essentialTurning := by
  intro q h hq hh c
  set w : Z2 := mulG q h with hw
  have hW : toC w ≠ 0 := by
    rw [hw, toC_mulG']
    exact mul_ne_zero (fun e => hq (toC_eq_zero' e)) (fun e => hh (toC_eq_zero' e))
  have per : ∀ a r, c.x (r + a * c.len) = c.x r + (a : ℤ) • w := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      intro r
      rw [show r + (a + 1) * c.len = r + a * c.len + c.len by ring, c.winding, ih, ← hw, add_assoc]
      congr 1
      push_cast
      rw [add_smul, one_smul]
  have inj : Function.Injective c.x := by
    intro n k e
    have en : c.x n = c.x (n % c.len) + ((n / c.len : ℕ) : ℤ) • w := by
      rw [← per, Nat.mod_add_div']
    have ek : c.x k = c.x (k % c.len) + ((k / c.len : ℕ) : ℤ) • w := by
      rw [← per, Nat.mod_add_div']
    have key : c.x (n % c.len)
        = c.x (k % c.len) + mulG q ((((k / c.len : ℕ) : ℤ) - (n / c.len : ℕ)) • h) := by
      rw [mulG_zsmul', ← hw, sub_smul, ← add_sub_assoc, ← ek, ← e, en, add_sub_cancel_right]
    have hr := c.simple _ _ (Nat.mod_lt n c.pos) (Nat.mod_lt k c.pos) ⟨_, key⟩
    have hd : n / c.len = k / c.len := by
      rw [en, ek, hr, add_right_inj, ← sub_eq_zero, ← sub_smul] at e
      have e' := congrArg toC e
      rw [toC_zsmul', show toC (0 : Z2) = 0 from by apply Complex.ext <;> simp [toC]] at e'
      have e'' := (mul_eq_zero.1 e').resolve_right hW
      have : ((n / c.len : ℕ) : ℤ) - (k / c.len : ℕ) = 0 := by exact_mod_cast e''
      omega
    rw [← Nat.mod_add_div' n c.len, ← Nat.mod_add_div' k c.len, hr, hd]
  set φ : ℕ → ℝ := fun n => (starRingEnd ℂ (toC w) * toC (c.x n)).im with hφ
  have φper : ∀ a r, φ (r + a * c.len) = φ r := by
    intro a r
    have e : (starRingEnd ℂ (toC w) * ((a : ℂ) * toC w)).im = 0 := by
      simp [Complex.mul_im, Complex.mul_re]
      ring
    simp only [hφ]
    rw [per, toC_add', toC_zsmul', mul_add, Complex.add_im, Int.cast_natCast, e, add_zero]
  obtain ⟨s, -, hs⟩ := Finset.exists_min_image (Finset.range c.len) φ
    ⟨0, Finset.mem_range.2 c.pos⟩
  have low : ∀ n, φ s ≤ φ n := by
    intro n
    rw [← Nat.mod_add_div' n c.len, φper]
    exact hs _ (Finset.mem_range.2 (Nat.mod_lt n c.pos))
  have nonneg : ∀ i j, φ j = φ s →
      0 ≤ (starRingEnd ℂ (toC w) * (toC (c.x i) - toC (c.x j))).im := by
    intro i j hj
    rw [mul_sub, Complex.sub_im]
    have := low i
    simp only [hφ] at this hj ⊢
    linarith
  set f : ℕ → ℤ := fun k => turn (c.d k) (c.d (k + 1)) with hf
  have fper : ∀ n, f (n + c.len) = f n := by
    intro n
    simp only [hf]
    rw [c.dper, show n + c.len + 1 = n + 1 + c.len by omega, c.dper]
  have hturn : ∀ d e : Fin 4, -2 ≤ turn d e ∧ turn d e ≤ 2 := by decide
  have hn : 1 ≤ 7 * c.len := by have := c.pos; omega
  have hρ : starRingEnd ℂ (toC w) ≠ 0 := (map_ne_zero _).2 hW
  have bound := abs_sum_turn_le (z := fun i => c.x (s + i)) (d := fun i => c.d (s + i))
    (n := 7 * c.len) hn
    (fun i _ j _ e => Nat.add_left_cancel (inj e))
    (fun k _ => c.next (s + k))
    (fun k _ e => by
      have e2 : c.x (s + k + 1 + 1) = c.x (s + k) := by
        rw [c.next, c.next, show c.d (s + k + 1) = c.d (s + k) + 2 from e, add_assoc,
          show step (c.d (s + k)) + step (c.d (s + k) + 2) = 0 by
            have : ∀ d : Fin 4, step d + step (d + 2) = 0 := by decide
            exact this _, add_zero]
      have := inj e2
      omega)
    hρ hρ
    (fun i _ => nonneg _ _ (by simp))
    (fun i _ => nonneg _ _ (φper 7 s))
  have total := sum_periods fper s 7
  have split : ∑ k ∈ Finset.range (7 * c.len), f (s + k)
      = ∑ k ∈ Finset.range (7 * c.len - 1), f (s + k) + f (s + (7 * c.len - 1)) := by
    rw [← Finset.sum_range_succ, Nat.sub_add_cancel hn]
  have last := hturn (c.d (s + (7 * c.len - 1))) (c.d (s + (7 * c.len - 1) + 1))
  rw [abs_le] at bound
  have b : ∑ k ∈ Finset.range (7 * c.len - 1), f (s + k)
      = ∑ k ∈ Finset.range (7 * c.len - 1), turn (c.d (s + k)) (c.d (s + (k + 1))) := rfl
  rw [← b] at bound
  have l2 : -2 ≤ f (s + (7 * c.len - 1)) ∧ f (s + (7 * c.len - 1)) ≤ 2 := last
  show ∑ k ∈ Finset.range c.len, f k = 0
  omega

end FinalRotors

#print axioms FinalRotors.essentialTurning_holds
