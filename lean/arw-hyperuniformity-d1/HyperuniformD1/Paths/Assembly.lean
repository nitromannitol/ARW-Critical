import HyperuniformD1.Paths.Statements
import HyperuniformD1.Variance.Statements

/-!
Paths: the assembly.

The premises are the statements of `Paths.Statements` and those of other parts that they use. The
conclusion holds the structure of the limit family at record scales, which the parts on running
maxima and on the variance use.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

theorem paths_assembly
    -- from the files of the limit family and of the maps
    (mapFam : MapFamilyOfLimit) (data : DataStmt) (lshift : LineShiftStmt) (osc : OscStmt)
    -- From the part on the first bound
    (good : GoodAE) (meas : MeasOut) (restr : Restriction) (mono : MonoInputs)
    (glueLe : GlueLe)
    (treeProb : TreeProb) (wPres : WalkPreserve) (wAdd : WalkAdd) (wChange : WalkChange)
    (wBern : WalkBernstein) (source : NeedSourceChange)
    -- From the part on balanced inputs and the shift of the two stacks
    (shiftId : ShiftId) (shiftLaw : ShiftLaw) (shiftTail : ShiftTail) (zeroExit : ZeroExit)
    (box : BoxBound) (origins : ChangeOrigins)
    (recHyp : RecordsScaleHyp) (recRate : RecordsRate)
    -- the statements on paths
    (qs : QStmt) (base : BasePiece) (tail : TailPiece) (cutValues : CutValuesStmt)
    (dyadic : DyadicStmt) (ratPaths : RatPathsPiece) (extend : PathExtendPiece)
    (glueUp : GlueUpPiece) (macro_ : MacroPiece) (micro : MicroPiece) (bisect : BisectPiece)
    (gap : GapCouplingPiece) (limit : LimitCouplingPiece) (sep : SepPiece)
    (high : HighStmt) (loss : LossStmt) (net : NetStmt) (positive : PositivePiece)
    (refl : ReflectStmt) :
    Variance.NeedFamily ∧ FamilyStmt ∧ PathsStmt ∧ LocalStmt ∧ ReflectStmt ∧ HighStmt ∧
      PositiveStmt := by
  have hbase := base mapFam qs
  have hpaths : PathsStmt := by
    intro lam b B κ q S hS φ hφ Ω _ P _ F G R hR
    have hb := hbase lam b B κ q S hS φ hφ Ω P F G R hR
    have ht := tail Ω P F G q κ hb
    have hc := cutValues good meas restr lam b B κ q S hS φ hφ Ω P F G R hR
    have hr := ratPaths dyadic Ω P F G R q κ hb ht hc
    exact { hb with
      tail := ht
      path := extend Ω P F G q κ hb hr
      glueUp := glueUp good meas glueLe lam b B κ q S hS φ hφ Ω P F G R hR }
  have hlocal : LocalStmt :=
    bisect (macro_ box origins lshift)
      (micro treeProb wPres wAdd wChange wBern source zeroExit lshift) restr good mono
  have hsep : SepLimit :=
    sep hlocal gap (limit osc mapFam data) shiftId shiftLaw shiftTail good qs
  have hfam : FamilyStmt := by
    intro lam b B κ q S hS hrate hB φ hφ Ω _ P _ F G R hR
    exact { hpaths lam b B κ q S hS φ hφ Ω P F G R hR with
      sep := hsep lam b B κ q S hS hrate hB φ hφ Ω P F G R hR }
  refine ⟨?_, hfam, hpaths, hlocal, refl, high, positive loss net⟩
  intro lam ε S hrec φ hφ Ω _ P _ F G R hR
  exact hfam lam (3 / 8) (5 / 8) 1 Real.sqrt S (recHyp lam ε S hrec) (recRate lam ε S hrec)
    (by norm_num) φ hφ Ω P F G R hR

end ArwHyper.Paths
