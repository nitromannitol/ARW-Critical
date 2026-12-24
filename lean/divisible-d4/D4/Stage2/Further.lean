/- The further conclusions about the limit of the main theorem, proved. -/
import D4.Stage2.All2

namespace D4

/-- **The further conclusions** about the limit of the main theorem. -/
structure FurtherConclusions : Prop where
  mean_intro : MeanIntro
  mean_increment : MeanIncrement
  noise_exists : NoiseExists
  noise_measurable : NoiseMeasurable
  coupled_l2 : CoupledL2
  non_gaussian : NonGaussian
  cor_time : CorTime
  membrane_identified : MembraneIdentified
  same_g : SameG
  large_bound : LargeBound
  large_diagonal : LargeDiagonal

/-- The eleven further conclusions hold. -/
theorem further_conclusions : FurtherConclusions :=
  ⟨MeanIntro_proved, MeanIncrement_proved, NoiseExists_proved, NoiseMeasurable_proved,
    CoupledL2_proved, NonGaussian_proved, CorTime_proved, MembraneIdentified_proved, SameG_proved,
    LargeBound_proved, LargeDiagonal_proved⟩

end D4
