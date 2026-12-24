import StoredChips.FirstScale
import StoredChips.FirstLimit
import StoredChips.FirstRoot
import StoredChips.FirstStatProb
import StoredChips.FirstBadMoved
import StoredChips.FirstClassBound
import StoredChips.Claims.Decoupling
import StoredChips.Claims.DensityAlongCubes
import StoredChips.Claims.RestrictionAndIndependence
import StoredChips.Claims.TwoSidedChain
import ArwStacks.FirstPolyCover
import ArwStacks.FirstSubFit
import ArwStacks.FirstTiles
import ArwStacks.FirstNumbers
import ArwStacks.FirstMassBounds

/-!
For independent copies of one stationary law at the sites, the potential of
the terminal heights minus a constant density is small along a sequence of cubes. The density lies
between `0` and the bound of the heights. The invariance under translations is that of `SC4`.
-/

open MeasureTheory

namespace HeightStacks

open Fi

theorem SC2_holds (h0a : SC0a) (h1 : SC1) (h4 : SC4) (hT4a : T4a) (hP4a : P4a) (hP3a1 : P3a1) :
    SC2 := by
  intro Ht _ _ _ _ κ hκ hB d _
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  obtain ⟨hGood, hNet⟩ := h1 Ht hB
  obtain ⟨C, hC, hTest⟩ := h0a Ht κ hκ hB d
  have hStat := hP3a1.2 Ht κ hκ
  have hScale : ScaleBound Ht :=
    ScaleBound_holds hNet ArwStacks.Fi.PolyCover_of ArwStacks.Fi.SubFit_of ArwStacks.Fi.Tiles_of
      ClassBound_of
  have hLim : Limit Ht := Limit_of ArwStacks.Fi.MassBounds_of
  exact first_of hd hGood (fun V => prodLaw κ V) hC hTest (((h4 Ht).2 κ hκ).2.2.2.2.2 d)
    (fun V => StatProb_of hT4a hP4a d V _ (hStat V)) BadMoved_of hScale ArwStacks.Fi.Numbers_of hLim

end HeightStacks
