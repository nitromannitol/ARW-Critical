/-
A probability space carrying two independent real Brownian motions with all paths continuous
exists. Take one Brownian motion with continuous paths and run two copies of it on the product
of its probability space with itself, one on each coordinate.
-/
import ArwInterface.Limit
import LatticeProb.Prob.KolmogorovChentsovContinuity.BrownianContAll

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal unitInterval

namespace ArwInterface

/-- There is a probability space with two independent real Brownian motions whose paths are all
continuous. They are the two coordinate copies of one Brownian motion on the product space. -/
theorem DriverExists_holds : DriverExists := by
  obtain ⟨Ω, mΩ, P, B, hmeas, hB, hcont⟩ := LatticeProb.exists_isBrownianReal_cont
  -- The law of `B` at time `0` is a probability measure, hence so is `P`.
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  -- The whole path, as a map into the space of functions, is measurable.
  have hpath : Measurable fun ω t => B t ω := Measurable.of_eval hmeas
  exact ⟨{
    Ω := Ω × Ω
    P := P.prod P
    W₁ := fun t ω => B t ω.1
    W₂ := fun t ω => B t ω.2
    measurable₁ := fun t => (hmeas t).comp measurable_fst
    measurable₂ := fun t => (hmeas t).comp measurable_snd
    continuous₁ := fun ω => hcont ω.1
    continuous₂ := fun ω => hcont ω.2
    brownian₁ :=
      { hasLaw := fun J => (hB.hasLaw J).comp (measurePreserving_fst (μ := P) (ν := P)).hasLaw
        cont := ae_of_all _ fun ω => hcont ω.1 }
    brownian₂ :=
      { hasLaw := fun J => (hB.hasLaw J).comp (measurePreserving_snd (μ := P) (ν := P)).hasLaw
        cont := ae_of_all _ fun ω => hcont ω.2 }
    indep := indepFun_prod (μ := P) (ν := P) hpath hpath }⟩

end ArwInterface
