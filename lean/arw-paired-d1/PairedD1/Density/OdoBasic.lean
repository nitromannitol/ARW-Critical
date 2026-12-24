/-
`OdoBasic` (l.268): `odoOn` is monotone in the set and in the particles, it is `sOdoV` on a finite
set and `sOdometer` on the line, and it vanishes outside the set. The facts on finite sets are the
premise `SOdoFacts 1`.
-/
import PairedD1.Density.Statements

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint

namespace ArwPaired

theorem OdoBasic_holds (hF : ArwSOdo.SOdoFacts 1) : OdoBasic := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V V' hV ν ν' a hν x
    refine iSup₂_le fun W hW => ?_
    exact le_iSup₂_of_le W (hW.trans hV) (hF.mono_input W ν ν' a hν x)
  · intro V ω x
    refine le_antisymm
      (iSup₂_le fun W hW => hF.mono_set W V ω (Finset.coe_subset.1 hW) x) ?_
    exact le_iSup₂_of_le V subset_rfl le_rfl
  · intro ω x
    simp only [odoOn, sOdometer, Set.subset_univ, iSup_pos]
  · intro V ω x hx
    refine le_antisymm (iSup₂_le fun W hW => ?_) zero_le
    exact (hF.outside W ω x fun h => hx (hW h)).le

end ArwPaired

#print axioms ArwPaired.OdoBasic_holds
