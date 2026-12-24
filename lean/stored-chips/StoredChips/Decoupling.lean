import ArwStacks.GreenBasic
import ArwStacks.PopStops
import ArwStacks.PopTail
import ArwStacks.S1a
import ArwStacks.S1b2
import ArwStacks.S1f
import StoredChips.Claims.TwoSidedChain
import StoredChips.Claims.SourceShift
import StoredChips.Claims.Decoupling
import StoredChips.Claims.DeletionAndGridBound
import StoredChips.Claims.RestrictionAndIndependence
import StoredChips.Claims.LeastSolutions
import StoredChips.Claims.ShiftsAndInverseEquation
import StoredChips.Claims.MeanIdentity
import StoredChips.S1Root
import StoredChips.S1b1
import StoredChips.S1b3
import StoredChips.S1c1
import StoredChips.S1c2
import StoredChips.S1d1
import StoredChips.S1d2
import StoredChips.S1e

/-!
The decoupling lemma for independent copies of one stationary law of the heights.

The steps are put together with `testFrom_of_pieces`. The steps which speak only of the letters and
of the walk (`S1a`, `S1b2`, `S1f`) are those of the bit form.
-/

open MeasureTheory
open ArwStacks ArwMonotonicity ArwDensity

namespace HeightStacks

/-- What the root uses itself, from the earlier claims. -/
theorem s1Rows (h1 : T1b) (h2 : T4a) (h3 : P4a) (h5 : P3a1) (h7 : SC0bNet)
    {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht] [MeasurableSingletonClass Ht]
    (κ : Measure (Seq Ht)) (hκ : SiteStationary κ) : S1Rows κ where
  green := GreenBasicAll_holds
  transient := GridTransient_holds
  bits _ V := h5.2 Ht κ hκ V
  meas d _ V := (h2 Ht V _ (gridNet d V)).1
  least d _ V ν := (h1 Ht V _ (gridNet d V)).2.2.2.2 ν
  popStops d _ V := PopStops_holds (gridNet d V)
  popLaw d _ V ν := ((h7.1 Ht V _ (gridNet d V)).2.2 ν).1
  terminal d _ V ν := (h3 Ht V _ (gridNet d V) ν).2.2.2

/-- The steps, from the earlier claims. -/
theorem s1Pieces (h1 : T1b) (h2 : T4a) (h3 : P4a) (h4 : T4b) (h5 : P3a1) (h6 : SC4) (h7 : SC0bNet)
    (Ht : Type) [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht] [MeasurableSingletonClass Ht] :
    S1Pieces Ht where
  a := ArwStacks.S1a_holds GridNetWalk_holds
  f := S1f_holds
  b1 ha hf := S1b1_holds ha hf (h7.2 Ht) GreenBasicAll_holds GridTransient_holds
  b2 hf := ArwStacks.S1b2_holds hf (fun _ _ _ => PopTail_holds _) GreenBasicAll_holds
    GridTransient_holds
  b3 ha hb1 hb2 := S1b3_holds ha hb1 hb2
    (fun d _ V ν => ((h7.1 Ht V _ (gridNet d V)).2.2 ν).1)
    (fun d _ V => (h1 Ht V _ (gridNet d V)).1)
    (fun d _ V ν => (h1 Ht V _ (gridNet d V)).2.2.2.2 ν)
    (fun d _ V ν => (h3 Ht V _ (gridNet d V) ν).2.2.2) GridTransient_holds
    (fun d _ V => (h2 Ht V _ (gridNet d V)).1) fun d _ V => PopStops_holds (gridNet d V)
  c1 := S1c1_holds (fun d _ V => (h1 Ht V _ (gridNet d V)).2.2.2.1)
    fun d _ V => (h1 Ht V _ (gridNet d V)).2.2.1
  c2 := S1c2_holds (fun W _ _ B _ _ _ net => (h6 Ht).1.2 W B net)
    (fun κ hκ => ((h6 Ht).2 κ hκ).2.1) fun κ hκ W _ _ => h5.2 Ht κ hκ W
  d1 ha hb1 hb2 := S1d1_holds ha hb1 hb2 (fun d _ V ν => ((h7.1 Ht V _ (gridNet d V)).2.2 ν).1)
    GridTransient_holds fun d _ V => (h2 Ht V _ (gridNet d V)).1
  d2 ha := S1d2_holds ha (fun d _ V => (h1 Ht V _ (gridNet d V)).1)
    fun d _ V => (h1 Ht V _ (gridNet d V)).2.2.1
  e ha := S1e_holds ha (fun d _ V ν => h4 Ht V _ (gridNet d V) ν)
    (fun d _ V ν => ((h7.1 Ht V _ (gridNet d V)).2.2 ν).1)
    (fun d _ V ν => (h1 Ht V _ (gridNet d V)).2.2.2.2 ν)
    (fun d _ V => (h1 Ht V _ (gridNet d V)).2.2.1) GridTransient_holds
    fun d _ V => (h2 Ht V _ (gridNet d V)).1

/-- Proof of `SC0a`. -/
theorem SC0a_holds (h1 : T1b) (h2 : T4a) (h3 : P4a) (h4 : T4b) (h5 : P3a1) (h6 : SC4)
    (h7 : SC0bNet) : SC0a := by
  intro Ht _ _ _ _ κ hκ hB d _
  obtain ⟨C, hC, h⟩ := testFrom_of_pieces κ hκ hB (s1Rows h1 h2 h3 h5 h7 κ hκ)
    (s1Pieces h1 h2 h3 h4 h5 h6 h7 Ht) d NeZero.one_le
  exact ⟨C, hC, h _ fun _ => rfl⟩

end HeightStacks

#print axioms HeightStacks.SC0a_holds
