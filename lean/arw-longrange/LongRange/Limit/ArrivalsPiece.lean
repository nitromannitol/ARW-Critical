/-
L1, the added particles (line 305): for odd side larger than twice the support of `β`, the lift is
a left inverse on that support, so a large torus keeps every added particle once.
-/
import LongRange.StageBLimitPieces
import LongRange.Model.TorusDominatePiece

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB

theorem ArrivalsPiece_holds : ArrivalsPiece := by
  intro d β hβ
  refine ⟨2 * (β.support.sup fun y => Finset.univ.sup fun i => (y i).natAbs) + 1,
    fun N _ hN _ => ?_⟩
  set c : Site d → Torus d N := fun y i => (y i : ZMod N) with hc
  have hlift : ∀ y ∈ β.support, torusLift (c y) = y := fun y hy => by
    refine TorusDominate.lift_cast y fun i => ?_
    have h1 : (y i).natAbs ≤ β.support.sup fun y => Finset.univ.sup fun i => (y i).natAbs :=
      (Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun y : Site d => Finset.univ.sup fun i => (y i).natAbs) hy)
    omega
  have hsum : ∑ x : Torus d N, torusArrivals (N := N) β x = β.sum fun _ n => n := by
    have himg : β.support ⊆ Finset.univ.image (torusLift : Torus d N → Site d) := fun y hy =>
      Finset.mem_image.mpr ⟨c y, Finset.mem_univ _, hlift y hy⟩
    rw [Finsupp.sum, Finset.sum_subset himg fun y _ hy => Finsupp.notMem_support_iff.mp hy,
      Finset.sum_image fun a _ b _ hab => TorusDominate.lift_injective N hab]
    rfl
  refine ⟨fun h0 => hβ (Finsupp.ext fun y => ?_), hsum⟩
  by_cases hy : y ∈ β.support
  · have h1 := congrFun h0 (c y)
    simp only [torusArrivals, hlift y hy] at h1
    exact h1
  · exact Finsupp.notMem_support_iff.mp hy

end StageB
end ArwLongrange
