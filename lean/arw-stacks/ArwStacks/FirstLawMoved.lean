/-
`LawMoved` of `FirstCut.lean`: both laws of the bits give translation invariant terminal laws.
-/
import ArwStacks.FirstCut
import ArwStacks.BNet
import ArwStacks.BitLawsStationary

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Fi

theorem LawMoved_of : StatRelabel.{0,0} → GridTranslate → LawMoved := by
  intro hRel hTr d _
  constructor
  · intro s V z
    obtain ⟨e, he, hR, hbits, -⟩ := hTr d V z
    refine ⟨e, he, ?_⟩
    have h := hRel _ _ _ _ _ (gridNet d (ArwDensity.shift d z V)) e (fun _ => Equiv.refl _) hR
      (GridTransient_holds d V) _ ((BitLawsStationary_holds V).1 fun _ => s)
    rwa [hbits] at h
  · intro V z
    obtain ⟨e, he, hR, -, hbits⟩ := hTr d V z
    refine ⟨e, he, ?_⟩
    have h := hRel _ _ _ _ _ (gridNet d (ArwDensity.shift d z V)) e (fun _ => Equiv.refl _) hR
      (GridTransient_holds d V) _ (BitLawsStationary_holds V).2
    rwa [hbits] at h

end Fi

end ArwStacks
