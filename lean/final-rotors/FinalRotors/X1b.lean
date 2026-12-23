/-
The orientation of the arrow tree and its dual tree has no simple counterclockwise directed circuit.
-/
import FinalRotors.X1a

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit X1a

/-- A positive counterclockwise circuit would cut off the dual vertices inside it, so that the dual tree could
not lead them to the exterior. -/
theorem eta_no_ccw_holds : eta_no_ccw := by
  intro P Q w par η hD hO ⟨n, l, hmem, hpos⟩
  have : NeZero n := ⟨by have := l.three; omega⟩
  have hin : ∀ f, l.wind f ≠ 0 → f ∈ Set.Icc P (Q - 1) := fun f hf => wind_inside l hmem hf
  -- the winding number does not change along the dual tree
  have hstep : ∀ f ∈ Set.Icc P (Q - 1), l.wind f ≠ 0 → l.wind (f + step (par f)) = l.wind f := by
    intro f hf hne
    set k := par f with hk
    set v := f + corner k with hv
    have hf' : Loop.face v (k - 1 - 1) = f := by
      have h : ∀ k : Fin 4, corner k = (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (k - 1 - 1) := by
        decide
      rw [Loop.face, hv, h, add_sub_cancel_right]
    have hg : Loop.face v (k - 1) = f + step k := by
      have h := face_next v (k - 1)
      rw [hf', sub_add_cancel] at h
      exact h.symm
    have hval : stepVal η v (k - 1) = 1 / 2 := by
      rw [hv, ← stepVal_dual]
      exact hO.2.2 f hf
    have hj := l.wind_jump v (k - 1)
    rw [hg, hf', Finset.sum_eq_zero, sub_eq_zero] at hj
    · exact hj
    intro j _
    have h1 : ¬(l.d j = k - 1 ∧ l.x j = v) := by
      rintro ⟨e1, e2⟩
      apply hne
      have h := l.wind_right j
      rwa [e1, e2, hf'] at h
    have h2 : ¬(l.d j = k - 1 + 2 ∧ l.x j = v + step (k - 1)) := by
      rintro ⟨e1, e2⟩
      have h := hpos j
      rw [e1, e2, stepVal_rev, hval] at h
      norm_num at h
    rw [if_neg h1, if_neg h2, sub_zero]
  -- start at the face to the left of the first step
  set f₀ := Loop.face (l.x 0) (l.d 0) with hf₀
  have h1 : l.wind f₀ = 1 := by rw [hf₀, l.wind_left, l.wind_right, zero_add]
  have hall : ∀ m, l.wind ((fun g => g + step (par g))^[m] f₀) = 1 := by
    intro m
    induction m with
    | zero => exact h1
    | succ m ih =>
      have hne : l.wind ((fun g => g + step (par g))^[m] f₀) ≠ 0 := by rw [ih]; exact one_ne_zero
      rw [Function.iterate_succ_apply', hstep _ (hin _ hne) hne, ih]
  obtain ⟨m, hm⟩ := hD.2.1 f₀ (hin _ (by rw [h1]; exact one_ne_zero))
  exact hm (hin _ (by rw [hall]; exact one_ne_zero))

end FinalRotors

#print axioms FinalRotors.eta_no_ccw_holds
