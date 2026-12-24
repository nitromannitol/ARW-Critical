/-
The statements about the limit field which go beyond the main theorem, with every hypothesis filled
in: for each statement `X` of `D4/Stage2/` there is a theorem `X_proved : X` here. In file and
folder names, `Stage2` is this second group of statements, proved after `D4.main_theorem`.
-/
import D4.Proofs.All
import D4.Construction
import D4.Root
import D4.Stage2.Large
import D4.Stage2.MeanTime
import D4.Stage2.NonGauss
import D4.Stage2.Statements2
import D4.Stage2.Proofs.CT01_scaleEnergy
import D4.Stage2.Proofs.CT02_cellLaw
import D4.Stage2.Proofs.CT03_fixedT
import D4.Stage2.Proofs.CT04_timeLip
import D4.Stage2.Proofs.CT05_corTime
import D4.Stage2.Proofs.CT06_sceneryLaw
import D4.Stage2.Proofs.MT01_meanLimit
import D4.Stage2.Proofs.MT02_meanIntro
import D4.Stage2.Proofs.MT03_meanIncrement
import D4.Stage2.Proofs.NG01_latticeNoise
import D4.Stage2.Proofs.NG02_jointLaw
import D4.Stage2.Proofs.NG02b_coupled
import D4.Stage2.Proofs.NG03_noise
import D4.Stage2.Proofs.NG03b_cells
import D4.Stage2.Proofs.NG04_gradient
import D4.Stage2.Proofs.NG05_basisTail
import D4.Stage2.Proofs.NG06a_poincare
import D4.Stage2.Proofs.NG06b_deficit
import D4.Stage2.Proofs.NG06c_equality
import D4.Stage2.Proofs.NG07_precompact
import D4.Stage2.Proofs.NG08_identify
import D4.Stage2.Proofs.NG09_shift
import D4.Stage2.Proofs.NG10_nonGaussian
import D4.Stage2.Proofs.Q10_diagonal
import D4.Stage2.Proofs.Q10_proj
import D4.Stage2.Proofs.Q1_potential
import D4.Stage2.Proofs.Q1_unique
import D4.Stage2.Proofs.Q2_noise
import D4.Stage2.Proofs.Q2_variance
import D4.Stage2.Proofs.Q3_mean
import D4.Stage2.Proofs.Q3_sameG
import D4.Stage2.Proofs.Q4_kernel
import D4.Stage2.Proofs.Q4_scenery
import D4.Stage2.Proofs.Q4_stationary
import D4.Stage2.Proofs.Q5_fourth
import D4.Stage2.Proofs.Q6_age
import D4.Stage2.Proofs.Q6_pinned
import D4.Stage2.Proofs.Q6_sup
import D4.Stage2.Proofs.Q7_bound
import D4.Stage2.Proofs.Q7_cutoff
import D4.Stage2.Proofs.Q7_lattice
import D4.Stage2.Proofs.Q7_tested
import D4.Stage2.Proofs.Q8_tested
import D4.Stage2.Proofs.Q8_tight
import D4.Stage2.Proofs.Q9_field
import D4.Stage2.Proofs.Shared.DualField
import D4.Stage2.Proofs.Shared.FreqSplit
import D4.Stage2.Proofs.Shared.Q4Field
import D4.Stage2.Proofs.Shared.TestBasis
import D4.Stage2.Proofs.Shared.TestLaplacian

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem CT01_scaleEnergy_proved : CT01_scaleEnergy := CT01_scaleEnergy_holds S02_range_proved
    S03_origin_proved S08_variance_proved
theorem CT02_cellLaw_proved : CT02_cellLaw := CT02_cellLaw_holds
theorem CT03_fixedT_proved : CT03_fixedT := CT03_fixedT_holds
theorem CT04_timeLip_proved : CT04_timeLip := CT04_timeLip_holds S01_admissible_proved
theorem CT05_corTime_proved : CT05_corTime := CT05_corTime_holds
theorem CT06_sceneryLaw_proved : CT06_sceneryLaw := CT06_sceneryLaw_holds S03_origin_proved
    S05_decomp_proved S06_scalebounds_proved S08_variance_proved
theorem MT02_meanIntro_proved : MT02_meanIntro := MT02_meanIntro_holds
theorem MT03_meanIncrement_proved : MT03_meanIncrement := MT03_meanIncrement_holds
theorem NG01_latticeNoise_proved : NG01_latticeNoise := NG01_latticeNoise_holds S03_origin_proved
    S05_decomp_proved S06_scalebounds_proved S08_variance_proved S12_pinnedGrowthLattice_proved
theorem NG02_jointLaw_proved : NG02_jointLaw := NG02_jointLaw_holds R16_transfer_proved
    H07_measurable_proved M04_properties_proved S13_pinnedGrowth_proved
theorem NG03_noise_proved : NG03_noise := NG03_noise_holds
theorem NG03b_cells_proved : NG03b_cells := NG03b_cells_holds
theorem NG04_gradient_proved : NG04_gradient := NG04_gradient_holds
theorem NG05_basisTail_proved : NG05_basisTail := NG05_basisTail_holds
theorem NG06a_poincare_proved : NG06a_poincare := NG06a_poincare_holds
theorem NG06b_deficit_proved : NG06b_deficit := NG06b_deficit_holds
theorem NG06c_equality_proved : NG06c_equality := NG06c_equality_holds
theorem NG07_precompact_proved : NG07_precompact := NG07_precompact_holds
theorem NG08_identify_proved : NG08_identify := NG08_identify_holds
theorem NG09_shift_proved : NG09_shift := NG09_shift_holds
theorem NG10_nonGaussian_proved : NG10_nonGaussian := NG10_nonGaussian_holds
theorem Q10_proj_proved : Q10_proj := Q10_proj_holds
theorem Q1_potential_proved : Q1_potential := Q1_potential_holds
theorem Q1_unique_proved : Q1_unique := Q1_unique_holds
theorem Q2_variance_proved : Q2_variance := Q2_variance_holds S07_kappa_proved
    S13_pinnedGrowth_proved
theorem Q4_kernel_proved : Q4_kernel := Q4_kernel_holds
theorem Q4_scenery_proved : Q4_scenery := Q4_scenery_holds S03_origin_proved S06_scalebounds_proved
    S08_variance_proved
theorem Q4_stationary_proved : Q4_stationary := Q4_stationary_holds S03_origin_proved
    S06_scalebounds_proved S08_variance_proved
theorem Q5_fourth_proved : Q5_fourth := Q5_fourth_holds L01_hit_proved S02_range_proved
    S03_origin_proved S08_variance_proved S09_latticeInput_proved
theorem Q6_pinned_proved : Q6_pinned := Q6_pinned_holds S06_scalebounds_proved
theorem Q6_sup_proved : Q6_sup := Q6_sup_holds Q5_fourth_proved W07_walkmax_proved
    S12_pinnedGrowthLattice_proved
theorem Q8_tested_proved : Q8_tested := Q8_tested_holds S12_pinnedGrowthLattice_proved
    S14_coupling_proved Q2_variance_proved
theorem Q9_field_proved : Q9_field := Q9_field_holds S02_range_proved S07_kappa_proved
    S13_pinnedGrowth_proved
theorem TimeLipschitz_proved : TimeLipschitz := CT04_timeLip_proved S09_latticeInput_proved
    S15_representation_proved L03_moments_proved CT06_sceneryLaw_proved
theorem CellLimit_proved : CellLimit := NG03b_cells_proved
theorem Precompact_proved : Precompact := NG07_precompact_proved NG04_gradient_proved
    NG06a_poincare_proved CT02_cellLaw_proved
theorem ShiftBounds_proved : ShiftBounds := NG09_shift_proved S01_admissible_proved
    L03_moments_proved S15_representation_proved CT02_cellLaw_proved
theorem ConstructionExists_proved : ConstructionExists := by
  intro χ hχ Ω _ P _ X F hin
  exact construction_of_pieces S11_scaleLimit_proved S13_pinnedGrowth_proved M03_limit_proved
      M04_properties_proved H01_finitePoints_proved H02_finiteContinuous_proved H04_unique_proved
      H07_measurable_proved C21_coefficients_proved C26_chargeLimit_proved E12_evolutionLimit_proved
      R04_finite_proved R05_pinned_proved R10_limits_proved R17_lawBounds_proved χ hχ Ω P X F hin
theorem MainTheorem_proved : MainTheorem := main_of_pieces S01_admissible_proved S10_input_proved
    S11_scaleLimit_proved S13_pinnedGrowth_proved M03_limit_proved M04_properties_proved
    H01_finitePoints_proved H02_finiteContinuous_proved H04_unique_proved H07_measurable_proved
    C21_coefficients_proved C26_chargeLimit_proved E12_evolutionLimit_proved R04_finite_proved
    R05_pinned_proved R10_limits_proved R17_lawBounds_proved R14_finiteDim_proved R15_gluing_proved
theorem MT01_meanLimit_proved : MT01_meanLimit := MT01_meanLimit_holds S11_scaleLimit_proved
    S13_pinnedGrowth_proved S14_coupling_proved M03_limit_proved M04_properties_proved
    H01_finitePoints_proved H02_finiteContinuous_proved H04_unique_proved H07_measurable_proved
    C21_coefficients_proved C26_chargeLimit_proved E12_evolutionLimit_proved R04_finite_proved
    R05_pinned_proved R10_limits_proved R12_tested_proved R13_centre_proved R17_lawBounds_proved
    NG02_jointLaw_proved
theorem NG02b_coupled_proved : NG02b_coupled := NG02b_coupled_holds S14_coupling_proved
    ConstructionExists_proved M04_properties_proved R12_tested_proved R13_centre_proved
    NG01_latticeNoise_proved
theorem Q2_noise_proved : Q2_noise := Q2_noise_holds Q1_potential_proved Q1_unique_proved
    Q2_variance_proved
theorem Q3_mean_proved : Q3_mean := Q3_mean_holds MainTheorem_proved M04_properties_proved
    S14_coupling_proved R12_tested_proved R13_centre_proved NG02_jointLaw_proved
theorem Q3_sameG_proved : Q3_sameG := Q3_sameG_holds Q3_mean_proved
theorem Q6_age_proved : Q6_age := Q6_age_holds Q6_sup_proved Q4_stationary_proved Q6_pinned_proved
    S15_representation_proved L03_moments_proved
theorem Q7_lattice_proved : Q7_lattice := Q7_lattice_holds S09_latticeInput_proved Q4_scenery_proved
    Q4_stationary_proved Q4_kernel_proved Q6_sup_proved Q6_age_proved Q6_pinned_proved
theorem Q7_tested_proved : Q7_tested := Q7_tested_holds MainTheorem_proved M04_properties_proved
    S14_coupling_proved R12_tested_proved NG02_jointLaw_proved Q7_lattice_proved
theorem Q8_tight_proved : Q8_tight := Q8_tight_holds MainTheorem_proved S15_representation_proved
    L03_moments_proved
theorem MeanIntro_proved : MeanIntro := MT02_meanIntro_proved MT01_meanLimit_proved
    S01_admissible_proved S08_variance_proved S09_latticeInput_proved S15_representation_proved
theorem MeanIncrement_proved : MeanIncrement := MT03_meanIncrement_proved MeanIntro_proved
theorem NoiseExists_proved : NoiseExists := NG03_noise_proved NG01_latticeNoise_proved
    NG02_jointLaw_proved S14_coupling_proved ConstructionExists_proved
theorem CoupledL2_proved : CoupledL2 := (NG08_identify_proved NG01_latticeNoise_proved
    NG02_jointLaw_proved NG02b_coupled_proved CellLimit_proved CT02_cellLaw_proved
    NG05_basisTail_proved Precompact_proved ConstructionExists_proved).1
theorem NoiseMeasurable_proved : NoiseMeasurable := (NG08_identify_proved NG01_latticeNoise_proved
    NG02_jointLaw_proved NG02b_coupled_proved CellLimit_proved CT02_cellLaw_proved
    NG05_basisTail_proved Precompact_proved ConstructionExists_proved).2
theorem NonGaussian_proved : NonGaussian := NG10_nonGaussian_proved NoiseExists_proved
    NG05_basisTail_proved NG06b_deficit_proved NG06c_equality_proved Precompact_proved
    ShiftBounds_proved CoupledL2_proved
theorem SameG_proved : SameG := Q3_sameG_proved
theorem MembraneIdentified_proved : MembraneIdentified := large_membrane Q1_potential_proved
    Q2_variance_proved Q2_noise_proved
theorem CorTime_proved : CorTime := corTime_of_pieces CT01_scaleEnergy_proved CT02_cellLaw_proved
    CT03_fixedT_proved CT04_timeLip_proved CT05_corTime_proved CT06_sceneryLaw_proved
    S09_latticeInput_proved S12_pinnedGrowthLattice_proved S15_representation_proved
    L03_moments_proved CoupledL2_proved
theorem Q10_diagonal_proved : Q10_diagonal := Q10_diagonal_holds S09_latticeInput_proved
    S15_representation_proved Q7_lattice_proved Q8_tight_proved Q8_tested_proved Q10_proj_proved
theorem Q7_cutoff_proved : Q7_cutoff := Q7_cutoff_holds H07_measurable_proved M04_properties_proved
    NoiseExists_proved CoupledL2_proved CT02_cellLaw_proved Q1_potential_proved Q2_noise_proved
    Q3_mean_proved
theorem FixedTimeL2_proved : FixedTimeL2 := CT03_fixedT_proved CT01_scaleEnergy_proved
    CT02_cellLaw_proved S09_latticeInput_proved S12_pinnedGrowthLattice_proved
    S15_representation_proved L03_moments_proved CoupledL2_proved
theorem LargeDiagonal_proved : LargeDiagonal := large_diagonal Q9_field_proved Q10_proj_proved
    Q10_diagonal_proved
theorem Q7_bound_proved : Q7_bound := Q7_bound_holds MainTheorem_proved Q7_tested_proved
    Q7_cutoff_proved
theorem LargeBound_proved : LargeBound := Q7_bound_proved

end D4
