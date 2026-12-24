/-
The strict lower bound in every dimension, the line included: the premises of `strictAll_of` are
proved. On the line, the identification of the density of the driven sandpile and the fixation below
it come from the library for the sandpile on the line.
-/
import HighDim.One.Root
import HighDim.Strict.Theorem
import PairedD1.Density.All
import PairedD1.Identification.All

open MeasureTheory ArwDensity ArwStacks ArwPoint ArwPaired
open scoped NNReal

namespace ArwHighDim.One

/-- On the line, large intervals concentrate at the critical density of the stochastic sandpile. -/
theorem identSSMOne_holds : IdentSSMOne := identSSMOne_closed

/-- The lower bound for the driven density in every dimension, `d = 1` included. -/
theorem drivenBoundAll_holds : DrivenBoundAll := fun d _ hd ρ hρ hconc =>
  Strict.drivenBound_of Strict.drivenSSMStrict_holds.1 Strict.CubeEdges_holds Strict.Numbers_holds
    d hd ρ hρ hconc

/-- On the line, the stochastic sandpile fixates below the bound. -/
theorem fixOne_holds : FixOne := by
  intro r hr
  obtain ⟨ρ, hρ, hconc, -⟩ := identSSMOne_holds
  have f := sodoFacts_one
  have o := OdoBasic_holds f
  have s := OdoShift_holds f
  have grow : GrowFromStat :=
    growFromStat_of f o highOdometer_closed s (OdoRestrict_holds f) Dichotomy_holds
      WindowCover_holds WinBalance_holds SquaresProb_holds PotProb_holds DenseTests_holds
      WeakDirProb_holds OscProb_holds BlockProb_holds Diagonal_holds Modulus_holds Extract_holds
      LimDensity_holds LimEquation_holds ZeroSet_holds Contra_holds
  exact FixBelow_holds f s ρ (grow ρ hρ hconc) r
    (hr.trans_le (drivenBoundAll_holds 1 le_rfl ρ hρ hconc))

/-- The strict lower bound in every dimension `d ≥ 1`: fixation below the bound, and the bound for
the critical density. -/
theorem strictAll_holds : StrictFixation ∧ StrictBound :=
  strictAll_of identSSMOne_holds drivenBoundAll_holds fixOne_holds

end ArwHighDim.One
