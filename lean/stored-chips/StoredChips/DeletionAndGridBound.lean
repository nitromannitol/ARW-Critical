import StoredChips.Claims.TwoSidedChain
import StoredChips.Claims.DeletionAndGridBound
import StoredChips.PopLaw
import StoredChips.DeleteSites
import StoredChips.InvTransfer
import StoredChips.InvRoot
import StoredChips.ThermoBadCubes
import StoredChips.ThermoDelete
import StoredChips.ThermoSeparated
import StoredChips.ThermoGridBound
import ArwStacks.InvExplore
import ArwStacks.InvTail
import ArwStacks.InvGreen
import ArwStacks.InvSolves
import ArwStacks.ZeroBitTest
import ArwStacks.ThermoGridFacts

/-!
Proof of `SC0b`. Takes `P3a1` (independent copies of a stationary law are stationary) and `SC4`;
`T1b`, `T4a` and `P4a` enter through the files that prove them.
-/

open MeasureTheory
open ArwStacks

namespace HeightStacks

/-- Proof of `SC0b`. -/
theorem SC0b_holds (h3 : P3a1) (h4 : SC4) : SC0b := by
  refine ⟨⟨?_, ?_⟩, Th.GridBound_of ?_ ArwStacks.Th.GridFactsAll_of fun _ _ => Th.BadCubes_of⟩
  · intro Ht _ _ _ _ V _ _ A _ _ _ net
    exact ⟨Heredity_holds, RestrictStationary_holds,
      fun ν => ⟨PopLaw_holds net ν, DeleteSites_holds⟩⟩
  · intro Ht _ _ _ _
    exact InverseEstimate_of InvExplore_holds InvTail_holds InvGreen_holds
      (InvSolves_holds InvExplore_holds InvGreen_holds) InvTransfer_holds
      fun _ _ _ L _ net =>
        letI : ∀ i, MeasurableSpace (L i) := fun _ => ⊤
        ZeroBitTest_holds net
  · intro Ht _ _ _ _ κ hκ
    have hst : ∀ (V : Type) [Fintype V] [DecidableEq V], Stationary (prodLaw κ V) := h3.2 Ht κ hκ
    obtain ⟨⟨hrel, -⟩, h⟩ := h4 Ht
    obtain ⟨hprod, -, hres, -, hnu, -⟩ := h κ hκ
    exact ⟨Th.Delete_of hst hrel hres, Th.Separated_of hst hrel hres hprod hnu⟩

#print axioms SC0b_holds

end HeightStacks
