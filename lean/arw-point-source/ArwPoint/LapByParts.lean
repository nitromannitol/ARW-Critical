/-
Summation by parts on a box for a function which vanishes near its boundary: the generator moves
from the odometer to the test function, and the divergence of the direction discrepancies becomes
the discrepancies against the differences of the test function.
-/
import ArwPoint.PiecesB
import ArwPoint.Toppling

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwPoint

variable {d : ℕ}

/-- The shift by one direction, moved from one factor to the other. -/
theorem sum_shift_mul (N : ℕ) (hN : 2 ≤ N) (f g : Site d → ℝ)
    (hg : ∀ y ∉ nbox (0 : Site d) (N - 2), g y = 0) (e : Fin d × Bool) :
    ∑ x ∈ nbox (0 : Site d) N, f (nbr x e) * g x
      = ∑ y ∈ nbox (0 : Site d) N, f y * g (nbr y (e.1, !e.2)) := by
  have hstep : ∀ (z : Site d) (p : Fin d × Bool), z ∈ nbox (0 : Site d) (N - 2) →
      nbr z p ∈ nbox (0 : Site d) N ∧ z ∈ nbox (0 : Site d) N := by
    intro z p hz
    simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc] at hz ⊢
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := hz i
      have h2 : |nbr z p i - z i| ≤ 1 := by
        obtain ⟨j, b⟩ := p
        simp only [nbr]
        by_cases h : i = j
        · subst h
          rw [Function.update_self]
          cases b <;> simp
        · rw [Function.update_of_ne h]
          simp
      have h3 := abs_le.1 h2
      omega
    · have h1 := hz i
      omega
  have hsupp : ∀ z, g z ≠ 0 → z ∈ nbox (0 : Site d) (N - 2) := fun z hz => by
    by_contra h
    exact hz (hg z h)
  have hback : ∀ y : Site d, nbr (nbr y (e.1, !e.2)) e = y := fun y => by
    simpa using nbr_back y (e.1, !e.2)
  refine Finset.sum_bij_ne_zero (fun x _ _ => nbr x e) ?_ ?_ ?_ ?_
  · intro x _ h
    exact (hstep x e (hsupp x (right_ne_zero_of_mul h))).1
  · intro x _ _ y _ _ h
    have := congrArg (fun z => nbr z (e.1, !e.2)) h
    simpa only [nbr_back] using this
  · intro y _ h
    have hy := hsupp _ (right_ne_zero_of_mul h)
    refine ⟨nbr y (e.1, !e.2), (hstep _ e hy).2, ?_, hback y⟩
    rwa [hback]
  · intro x _ _
    rw [nbr_back]

theorem LapByParts_holds : LapByParts := by
  intro d hd a u N hN g hg
  have hflip : ∀ F : Fin d × Bool → ℝ, ∑ e : Fin d × Bool, F (e.1, !e.2) = ∑ e, F e :=
    fun F => Equiv.sum_comp ((Equiv.refl (Fin d)).prodCongr
      ⟨not, not, Bool.not_not, Bool.not_not⟩) F
  constructor
  · have key : ∑ x ∈ nbox (0 : Site d) N, (∑ e : Fin d × Bool, (u (nbr x e) : ℝ)) * g x
        = ∑ x ∈ nbox (0 : Site d) N, (u x : ℝ) * ∑ e : Fin d × Bool, g (nbr x e) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      rw [← hflip fun e => ∑ x ∈ nbox (0 : Site d) N, (u x : ℝ) * g (nbr x e)]
      exact Finset.sum_congr rfl fun e _ => sum_shift_mul N hN (fun y => (u y : ℝ)) g hg e
    unfold lap lapR nbrAvg
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, div_mul_eq_mul_div, mul_div_assoc',
      ← Finset.sum_div, key]
  · have hzero : ∀ (y : Site d) (l : ℕ), ∑ e : Fin d × Bool, disc a y e l = 0 := by
      intro y l
      unfold disc
      have h1 : ∑ e : Fin d × Bool, ((Finset.range l).filter fun k => a y k = e).card = l := by
        rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (a y k)),
          Finset.card_range]
      have h2 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, h1, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      field_simp
      ring
    have key : ∑ x ∈ nbox (0 : Site d) N, divE a u x * g x
        = ∑ y ∈ nbox (0 : Site d) N, ∑ e : Fin d × Bool, disc a y e (u y) * g (nbr y e) := by
      unfold divE
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h := sum_shift_mul N hN (fun y => disc a y e (u y)) g hg (e.1, !e.2)
      simpa only [Bool.not_not, Prod.mk.eta] using h
    rw [key]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero]

end ArwPoint
