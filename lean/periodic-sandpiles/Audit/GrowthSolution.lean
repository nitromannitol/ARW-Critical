import Square
import Audit.Vocabulary.Growth

/-!
# The solution for the growth matrices

The statements of `GrowthChallenge.lean`, proved from the library. The one translation is that the library writes the
cap with weights on the two directions, here all equal to one.
-/

set_option autoImplicit false

namespace Audit

open Audit.Growth

private theorem capped_eq : letI := Square.Weights.ones; Capped = Square.Capped := by
  letI wt : Square.Weights := Square.Weights.ones
  funext u
  apply propext
  unfold Capped Square.Capped
  apply forall_congr'
  intro z
  have he : Square.lap u z = u (z.1+1,z.2) + u (z.1-1,z.2) + u (z.1,z.2+1) + u (z.1,z.2-1) - 4*u z := by
    rw [Square.lap, show wt.a z = 1 from rfl, show wt.b z = 1 from rfl]
    rcases z with ⟨x,y⟩
    simp [Square.e₁, Square.e₂, Prod.mk_add_mk, Prod.mk_sub_mk]
    ring
  rw [he]

private theorem gamma_eq : letI := Square.Weights.ones; Gamma = Square.Γ := by
  letI := Square.Weights.ones
  unfold Gamma
  rw [capped_eq]
  rfl

theorem family : Family := by
  intro n hu hn r hr hr'
  letI := Square.Weights.ones
  obtain ⟨hadm, hbd, hirr, hlow, hphys⟩ := Square.unit_family n hn hu r hr hr'
  rw [gamma_eq]
  refine ⟨hadm, hbd, hirr, ?_, ?_⟩
  · intro u hc hg o N hN
    rw [capped_eq] at hc ⊢
    obtain ⟨v, hv, ho⟩ := hlow u hc hg o N hN
    exact ⟨v, hv.1, hv.2.1, hv.2.2.2, ho⟩
  · rintro ⟨u, hg, hp⟩
    unfold Physical at hp
    rw [capped_eq] at hp
    exact hphys ⟨u, hg, hp⟩

theorem allUnitBoundary : AllUnitBoundary := by
  intro n hu r hr hr'
  letI := Square.Weights.ones
  rw [gamma_eq]
  exact Square.all_unit_boundary n hu r hr hr'

theorem squareExample : Example := by
  exact square_lattice_counterexample

end Audit
