import StoredChips.StatRelabel
import StoredChips.StatProduct
import StoredChips.Claims.TwoSidedChain
import ArwStacks.BNet

/-!
Proof of `SC4`. Takes `P3a1`: independent copies of a stationary law are stationary.
-/

open MeasureTheory
open ArwStacks

namespace HeightStacks

/-- The terminal law on a translate is the terminal law, moved. -/
theorem Moved_of {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht] {κ : Measure (Seq Ht)}
    (hrel : StatRelabel Ht) (htr : GridTranslate κ)
    (hst : ∀ (V : Type) [Fintype V] [DecidableEq V], Stationary (prodLaw κ V)) : Moved κ := by
  intro d _ V z
  obtain ⟨e, he, hR, hmap⟩ := htr d V z
  refine ⟨e, he, ?_⟩
  rw [← hrel _ _ _ _ _ _ e _ hR (GridTransient_holds d V) _ (hst V), hmap]

/-- Proof of `SC4`. -/
theorem SC4_holds (h3 : P3a1) : SC4 := by
  intro Ht _ _ _ _
  refine ⟨⟨StatRelabel_holds, fun V _ _ A _ _ _ net => RestrictLaw_holds net⟩, fun κ hκ => ?_⟩
  have hst : ∀ (V : Type) [Fintype V] [DecidableEq V], Stationary (prodLaw κ V) := h3.2 Ht κ hκ
  exact ⟨StatProduct_holds hκ hst, RestrictIndep_holds hκ, GridRestrict_holds hκ,
    GridTranslate_holds hκ, RestrictNu_holds hκ,
    Moved_of StatRelabel_holds (GridTranslate_holds hκ) hst⟩

#print axioms SC4_holds

end HeightStacks
