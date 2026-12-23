/-
From half-edges to edges on a torus: the half-edge pairing equals the usual one against the induced field,
since a shift of the sum over one period by one step brings both ends of an edge together.
-/
import FinalRotors.Pairs
import FinalRotors.G1a0

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

theorem halfPairing_holds : halfPairing := by
  intro q hq E hE s hs
  obtain ⟨hfin, -, -, hshift, -⟩ := torusBasics_holds q hq
  have fs : ∀ f : Z2 → ℝ, ∑ᶠ x ∈ fund q, f x = ∑ x ∈ hfin.toFinset, f x :=
    fun f => finsum_mem_eq_finite_toFinset_sum f hfin
  -- the two ends of the edges in one direction
  have ends : ∀ (i : Fin 2) (d : Fin 4),
      ∑ x ∈ hfin.toFinset, E i (x - unitStep i) * s x d
        = ∑ x ∈ hfin.toFinset, E i x * s (x + unitStep i) d := by
    intro i d
    have h := hshift (fun x => E i (x - unitStep i) * s x d) (fun x z => by
      show E i (x + mulG q z - unitStep i) * s (x + mulG q z) d = E i (x - unitStep i) * s x d
      rw [add_sub_right_comm, hE, hs]) (unitStep i)
    rw [fs, fs] at h
    simpa only [add_sub_cancel_right] using h.symm
  have left : ∀ x, (∑ d : Fin 4, stepVal E x d * s x d)
      = E 0 x * s x 0 + E 1 x * s x 1 - E 0 (x - unitStep 0) * s x 2 - E 1 (x - unitStep 1) * s x 3 := by
    intro x
    have h2 : (2 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 1 := by decide
    have h3 : (3 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 1 ∧ (3 : Fin 4) ≠ 2 := by decide
    simp only [Fin.sum_univ_four, stepVal, if_true, if_neg (one_ne_zero : (1 : Fin 4) ≠ 0),
      if_neg h2.1, if_neg h2.2, if_neg h3.1, if_neg h3.2.1, if_neg h3.2.2]
    ring
  have right : ∀ x, (∑ i, E i x * inducedField s i x)
      = E 0 x * s x 0 + E 1 x * s x 1 - E 0 x * s (x + unitStep 0) 2 - E 1 x * s (x + unitStep 1) 3 := by
    intro x
    simp only [Fin.sum_univ_two, inducedField, if_true, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
    ring
  rw [fs, fs, Finset.sum_congr rfl fun x _ => left x, Finset.sum_congr rfl fun x _ => right x]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [ends 0 2, ends 1 3]

#print axioms halfPairing_holds

end FinalRotors
