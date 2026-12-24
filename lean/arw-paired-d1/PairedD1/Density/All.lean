/-
A density at which large intervals concentrate is the threshold of the driven sandpile on the line.
No hypothesis.
-/
import PairedD1.Density.Statements
import PairedD1.Density.LimitStatements
import PairedD1.Density.AbsCont
import PairedD1.Density.AvgSmall
import PairedD1.Density.BlockProb
import PairedD1.Density.Contra
import PairedD1.Density.DenseTests
import PairedD1.Density.Diagonal
import PairedD1.Density.Dichotomy
import PairedD1.Density.Extract
import PairedD1.Density.FillBound
import PairedD1.Density.FillPhase
import PairedD1.Density.FillSplit
import PairedD1.Density.FixBelow
import PairedD1.Density.Green1
import PairedD1.Density.GrowAbove
import PairedD1.Density.LimDensity
import PairedD1.Density.LimEquation
import PairedD1.Density.MaxAbove
import PairedD1.Density.Modulus
import PairedD1.Density.OdoBasic
import PairedD1.Density.OdoFinite
import PairedD1.Density.OdoRestrict
import PairedD1.Density.OdoShift
import PairedD1.Density.OdoStable
import PairedD1.Density.OscProb
import PairedD1.Density.Parity1
import PairedD1.Density.PhaseSampling
import PairedD1.Density.PotProb
import PairedD1.Density.SOdoOne
import PairedD1.Density.SourceOut
import PairedD1.Density.SquaresProb
import PairedD1.Density.Walk1
import PairedD1.Density.WalkDom
import PairedD1.Density.WeakDirProb
import PairedD1.Density.WinBalance
import PairedD1.Density.WindowCover
import PairedD1.Density.ZeroSet

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

theorem highOdometer_closed : HighOdometer :=
  highOdometer_of (Walk1_holds Green1_holds) WalkDom_holds OdoFinite_holds FillBound_holds
    (FillPhase_holds Green1_holds OdoFinite_holds Parity1_holds) FillSplit_holds
    PhaseSampling_holds

theorem partC_closed :
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, Concentrates 1 (fun _ => parityBits) ρ → ρ = ArwPoint.rhoCS 1 := by
  have f := sodoFacts_one
  have o := OdoBasic_holds f
  have s := OdoShift_holds f
  exact identSSM1_of
    (growFromStat_of f o highOdometer_closed s (OdoRestrict_holds f) Dichotomy_holds
      WindowCover_holds WinBalance_holds SquaresProb_holds PotProb_holds DenseTests_holds
      WeakDirProb_holds OscProb_holds BlockProb_holds Diagonal_holds Modulus_holds Extract_holds
      LimDensity_holds LimEquation_holds ZeroSet_holds Contra_holds)
    (noSpike_of f o WinBalance_holds SquaresProb_holds PotProb_holds Diagonal_holds Modulus_holds)
    (FixBelow_holds f s) (GrowAbove_holds f (SourceOut_holds (OdoStable_holds f)) o s)
    (MaxAbove_holds (Walk1_holds Green1_holds) WalkDom_holds) (AvgSmall_holds f o s) AbsCont_holds

end ArwPaired

#print axioms ArwPaired.partC_closed
