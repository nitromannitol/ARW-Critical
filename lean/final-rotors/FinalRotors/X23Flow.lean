import FinalRotors.J2a
import FinalRotors.W1

/-!
An integer flow without divergence on a finite set, zero on the edges that leave it and without a directed
circuit in it, is zero (`x23_flow`).
-/

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

theorem x23_flow_holds : x23_flow := by
  intro S A hdiv hout hnc v0 hv0 d0
  by_contra hne
  set V : Set Z2 := {v | v ∈ S ∧ ∃ d, 0 < flowZ A v d} with hV
  have sub : V ⊆ ↑S := fun v hv => hv.1
  -- a site with a nonzero edge has an edge with positive flow
  have pos : ∀ v ∈ S, ∀ d, flowZ A v d ≠ 0 → ∃ d', 0 < flowZ A v d' := by
    intro v hv d hd
    by_contra h
    push Not at h
    have z := (Finset.sum_eq_zero_iff_of_nonpos fun e (_ : e ∈ Finset.univ) => h e).1 (hdiv v hv)
    exact hd (z d (Finset.mem_univ _))
  refine hnc (hasDirIn_of_forall_exists _ _ V (S.finite_toSet.subset sub)
    ⟨v0, hv0, pos v0 hv0 d0 hne⟩ sub ?_)
  rintro v ⟨hv, d, hd⟩
  have hw : v + step d ∈ S := by
    by_contra h
    exact hd.ne' (hout v hv d h)
  refine ⟨d, ⟨hw, pos _ hw (d + 2) ?_⟩, hd⟩
  rw [J2a.flowZ_rev]
  omega

end FinalRotors

#print axioms FinalRotors.x23_flow_holds
