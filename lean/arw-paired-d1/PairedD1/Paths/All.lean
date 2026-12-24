/-
Section 6 from its steps. The premises are the statements of `Paths/Statements.lean` and the
statements of other sections that the steps use. The conclusion holds the structure of the limit
family at record scales, which sections 8 and 9 use.
-/

import PairedD1.Paths.Statements
import PairedD1.Variance.Statements
import PairedD1.Gaps.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

theorem row3_root {𝓜 : Set Model}
    -- from the files of the limit family and of the maps
    (mapFam : MapFamilyOfLimit) (data : DataStmt) (lshift : LineShiftStmt 𝓜) (osc : OscStmt 𝓜)
    -- from sections 3 and 4
    (good : GoodAE 𝓜) (meas : MeasOut) (restr : Restriction) (mono : MonoInputs)
    (glueLe : GlueLe)
    (treeProb : TreeProb 𝓜) (wPres : WalkPreserve 𝓜) (wAdd : WalkAdd 𝓜) (wChange : WalkChange 𝓜)
    (wBern : WalkBernstein 𝓜) (source : NeedSourceChange 𝓜)
    -- from section 5 and the shift of the two stacks
    (shiftId : ShiftId) (shiftLaw : ShiftLaw 𝓜) (shiftTail : ShiftTail 𝓜) (zeroExit : ZeroExit 𝓜)
    (box : BoxBound 𝓜) (origins : ChangeOrigins 𝓜)
    (recHyp : RecordsScaleHyp 𝓜) (recRate : RecordsRate 𝓜)
    (qs : QStmt 𝓜) (base : BasePiece 𝓜) (tail : TailPiece) (cutValues : CutValuesStmt 𝓜)
    (dyadic : DyadicStmt) (ratPaths : RatPathsPiece) (extend : PathExtendPiece)
    (glueUp : GlueUpPiece 𝓜) (macro_ : MacroPiece 𝓜) (micro : MicroPiece 𝓜) (bisect : BisectPiece 𝓜)
    (gap : ArwPaired.GapCoupling 𝓜) (limit : LimitCouplingPiece 𝓜) (sep : ArwPaired.SepPiece 𝓜)
    (high : HighStmt) (loss : LossStmt) (net : NetStmt) (positive : PositivePiece)
    (refl : ReflectStmt) :
    Variance.NeedFamily 𝓜 ∧ FamilyStmt 𝓜 ∧ PathsStmt 𝓜 ∧ LocalStmt 𝓜 ∧ ReflectStmt ∧ HighStmt ∧
      PositiveStmt := by
  have hbase := base mapFam qs
  have hpaths : PathsStmt 𝓜 := by
    intro lam b B κ q S hS φ hφ Ω _ P _ F G R hR
    have hb := hbase lam b B κ q S hS φ hφ Ω P F G R hR
    have ht := tail Ω P F G q κ hb
    have hc := cutValues good meas restr lam b B κ q S hS φ hφ Ω P F G R hR
    have hr := ratPaths dyadic Ω P F G R q κ hb ht hc
    exact { hb with
      tail := ht
      path := extend Ω P F G q κ hb hr
      glueUp := glueUp good meas glueLe lam b B κ q S hS φ hφ Ω P F G R hR }
  have hlocal : LocalStmt 𝓜 :=
    bisect (macro_ box origins lshift)
      (micro treeProb wPres wAdd wChange wBern source zeroExit lshift) restr good mono
  have hsep : SepLimit 𝓜 :=
    sep hlocal gap (limit osc mapFam data) shiftId shiftLaw shiftTail good qs
  have hfam : FamilyStmt 𝓜 := by
    intro lam b B κ q S hS hrate hB φ hφ Ω _ P _ F G R hR
    exact { hpaths lam b B κ q S hS φ hφ Ω P F G R hR with
      sep := hsep lam b B κ q S hS hrate hB φ hφ Ω P F G R hR }
  refine ⟨?_, hfam, hpaths, hlocal, refl, high, positive loss net⟩
  intro lam ε S hrec φ hφ Ω _ P _ F G R hR
  exact hfam lam (3 / 8) (5 / 8) 1 Real.sqrt S (recHyp lam ε S hrec) (recRate lam ε S hrec)
    (by norm_num) φ hφ Ω P F G R hR

end ArwHyper.Paths
