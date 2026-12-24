/- All proofs together. -/
import D4.Proofs.C01_charge
import D4.Proofs.C02_bounds
import D4.Proofs.C03_total
import D4.Proofs.C04_partition
import D4.Proofs.C11_replacedVariance
import D4.Proofs.C12_chaining
import D4.Proofs.C13_collapse
import D4.Proofs.C14_lastUnits
import D4.Proofs.C15_scalar
import D4.Proofs.C16_conditionalFormula
import D4.Proofs.C17_slope
import D4.Proofs.C18_conditional
import D4.Proofs.C19_mean
import D4.Proofs.C20_lipschitz
import D4.Proofs.C21_coefficients
import D4.Proofs.C23_coarseLimit
import D4.Proofs.C24_farCubes
import D4.Proofs.C25_variance
import D4.Proofs.C26_chargeLimit
import D4.Proofs.C27_ageFamily
import D4.Proofs.E01_duhamel
import D4.Proofs.E02_oneSite
import D4.Proofs.E03_domination
import D4.Proofs.E04_macroTimes
import D4.Proofs.E05_shortDistance
import D4.Proofs.E06_finiteCompare
import D4.Proofs.E07_replaceSum
import D4.Proofs.E08_sourceApprox
import D4.Proofs.E09_represent
import D4.Proofs.E10_identify
import D4.Proofs.E11_terminal
import D4.Proofs.E12_evolutionLimit
import D4.Proofs.E13_massBounds
import D4.Proofs.H01_finitePoints
import D4.Proofs.H02_finiteContinuous
import D4.Proofs.H03_comparison
import D4.Proofs.H04_unique
import D4.Proofs.H05_exists
import D4.Proofs.H06_stable
import D4.Proofs.H07_measurable
import D4.Proofs.H08_uniqueUpTo
import D4.Proofs.L01_hit
import D4.Proofs.L02_rule
import D4.Proofs.L03_moments
import D4.Proofs.M01_martingale
import D4.Proofs.M02_energy
import D4.Proofs.M03_limit
import D4.Proofs.M04_properties
import D4.Proofs.P01_normalization
import D4.Proofs.P02_brownian
import D4.Proofs.P03_killed
import D4.Proofs.P04_onePoint
import D4.Proofs.P05_pairPoint
import D4.Proofs.P06_meso
import D4.Proofs.P07_kernelSums
import D4.Proofs.P08_tilt
import D4.Proofs.P09_killedBound
import D4.Proofs.R01_meanRate
import D4.Proofs.R02_positive
import D4.Proofs.R03_potential
import D4.Proofs.R04_finite
import D4.Proofs.R05_pinned
import D4.Proofs.R06_removeBarrier
import D4.Proofs.R07_shift
import D4.Proofs.R08_default
import D4.Proofs.R09_lower
import D4.Proofs.R10_limits
import D4.Proofs.R11_transfer
import D4.Proofs.R12_tested
import D4.Proofs.R13_centre
import D4.Proofs.R14_finiteDim
import D4.Proofs.R15_gluing
import D4.Proofs.R16_transfer
import D4.Proofs.R17_lawBounds
import D4.Proofs.S01_admissible
import D4.Proofs.S02_range
import D4.Proofs.S03_origin
import D4.Proofs.S04_lower
import D4.Proofs.S05_decomp
import D4.Proofs.S06_scalebounds
import D4.Proofs.S07_kappa
import D4.Proofs.S08_variance
import D4.Proofs.S09_latticeInput
import D4.Proofs.S10_input
import D4.Proofs.S11_scaleLimit
import D4.Proofs.S12_pinnedGrowthLattice
import D4.Proofs.S13_pinnedGrowth
import D4.Proofs.S14_coupling
import D4.Proofs.S15_representation
import D4.Proofs.Shared.Barrier
import D4.Proofs.Shared.ChargeTotal
import D4.Proofs.Shared.CouplingData
import D4.Proofs.Shared.E09_tools
import D4.Proofs.Shared.E09_transfer
import D4.Proofs.Shared.FieldShift
import D4.Proofs.Shared.GaussCov
import D4.Proofs.Shared.Green4
import D4.Proofs.Shared.H03a
import D4.Proofs.Shared.H03b
import D4.Proofs.Shared.H03c
import D4.Proofs.Shared.H03d
import D4.Proofs.Shared.HeatLimit
import D4.Proofs.Shared.HeatPot
import D4.Proofs.Shared.HeatSemigroup
import D4.Proofs.Shared.HeatSteps
import D4.Proofs.Shared.KernelBasic
import D4.Proofs.Shared.L02Stages
import D4.Proofs.Shared.LatticeLaw
import D4.Proofs.Shared.MaxMoment
import D4.Proofs.Shared.MeanCoupling
import D4.Proofs.Shared.Pairing
import D4.Proofs.Shared.PathLaw
import D4.Proofs.Shared.Payoff
import D4.Proofs.Shared.Potential
import D4.Proofs.Shared.S14_coupling_Cov
import D4.Proofs.Shared.S14_coupling_Fields
import D4.Proofs.Shared.S14_coupling_Fine
import D4.Proofs.Shared.S14_coupling_Gauss
import D4.Proofs.Shared.S14_coupling_Kernel
import D4.Proofs.Shared.S14_coupling_Law
import D4.Proofs.Shared.S14_coupling_Lim
import D4.Proofs.Shared.S14_coupling_Mod
import D4.Proofs.Shared.S14_coupling_Rec
import D4.Proofs.Shared.S14_coupling_Space
import D4.Proofs.Shared.S15Scenery
import D4.Proofs.Shared.ScaleFacts
import D4.Proofs.Shared.SvalRec
import D4.Proofs.Shared.Transfer
import D4.Proofs.Shared.WalkKernel
import D4.Proofs.Shared.WeakSubseq
import D4.Proofs.W01_curveSurvival
import D4.Proofs.W02_curveSurvivalSharp
import D4.Proofs.W03_curveDensity
import D4.Proofs.W04_edge
import D4.Proofs.W05_jointosc
import D4.Proofs.W06_cube
import D4.Proofs.W07_walkmax
import D4.Proofs.W08_return
import D4.Proofs.W09_walkcut

namespace D4

example : C01_charge := C01_charge_holds
example : C01_charge → C02_bounds := C02_bounds_holds
example : C01_charge → C03_total := C03_total_holds
example : C01_charge → C03_total → C04_partition := C04_partition_holds
example : S06_scalebounds → S08_variance → C11_replacedVariance := C11_replacedVariance_holds
example :
    C11_replacedVariance → P01_normalization → P02_brownian → P03_killed → P08_tilt →
    S08_variance → C12_chaining := C12_chaining_holds
example :
    C12_chaining → P04_onePoint → C02_bounds → S08_variance → C13_collapse := C13_collapse_holds
example : S08_variance → C14_lastUnits := C14_lastUnits_holds
example : C03_total → C02_bounds → C15_scalar := C15_scalar_holds
example :
    P03_killed → C14_lastUnits → S08_variance → C02_bounds → C16_conditionalFormula :=
      C16_conditionalFormula_holds
example : P03_killed → S08_variance → C02_bounds → C17_slope := C17_slope_holds
example :
    C16_conditionalFormula → C17_slope → P01_normalization → P09_killedBound → S08_variance →
    C01_charge → C02_bounds → C18_conditional := C18_conditional_holds
example :
    C13_collapse → C18_conditional → C15_scalar → C27_ageFamily → S08_variance → C02_bounds →
    C19_mean := C19_mean_holds
example : C03_total → P04_onePoint → C20_lipschitz := C20_lipschitz_holds
example :
    C03_total → C04_partition → S08_variance → C15_scalar → C19_mean → C20_lipschitz →
    C27_ageFamily → C21_coefficients := C21_coefficients_holds
example :
    C13_collapse → C18_conditional → C27_ageFamily → S07_kappa → S08_variance → C02_bounds →
    C15_scalar → C23_coarseLimit := C23_coarseLimit_holds
example : S02_range → C24_farCubes := C24_farCubes_holds
example : C24_farCubes → P06_meso → C02_bounds → S08_variance → C25_variance := C25_variance_holds
example : C23_coarseLimit → C25_variance → C02_bounds → C26_chargeLimit := C26_chargeLimit_holds
example : S09_latticeInput → C27_ageFamily := C27_ageFamily_holds
example : E01_duhamel := E01_duhamel_holds
example : C01_charge → E02_oneSite := E02_oneSite_holds
example : E03_domination := E03_domination_holds
example : E04_macroTimes := E04_macroTimes_holds
example : E01_duhamel → P04_onePoint → P07_kernelSums → E05_shortDistance := E05_shortDistance_holds
example : C01_charge → C03_total → E06_finiteCompare := E06_finiteCompare_holds
example : E01_duhamel → E06_finiteCompare → E07_replaceSum := E07_replaceSum_holds
example : C03_total → E08_sourceApprox := E08_sourceApprox_holds
example :
    E03_domination → E10_identify → H07_measurable → H08_uniqueUpTo → H01_finitePoints →
    E02_oneSite → E01_duhamel → S08_variance → M03_limit → M04_properties → E09_represent :=
      E09_represent_holds
example :
    E01_duhamel → E02_oneSite → E03_domination → E04_macroTimes → E05_shortDistance →
    E07_replaceSum → E08_sourceApprox → E13_massBounds → H01_finitePoints → E10_identify :=
      E10_identify_holds
example : E11_terminal := E11_terminal_holds
example :
    E01_duhamel → E09_represent → E10_identify → E11_terminal → E13_massBounds →
    H01_finitePoints → H07_measurable → H08_uniqueUpTo → M03_limit → M04_properties →
    E12_evolutionLimit := E12_evolutionLimit_holds
example : P04_onePoint → E02_oneSite → E13_massBounds := E13_massBounds_holds
example : H01_finitePoints := H01_finitePoints_holds
example : H02_finiteContinuous := H02_finiteContinuous_holds
example : H01_finitePoints → H03_comparison := H03_comparison_holds
example : H03_comparison → H01_finitePoints → H04_unique := H04_unique_holds
example : H01_finitePoints → H05_exists := H05_exists_holds
example : H01_finitePoints → H04_unique → H06_stable := H06_stable_holds
example : H01_finitePoints → H04_unique → H07_measurable := H07_measurable_holds
example : H03_comparison → H01_finitePoints → H08_uniqueUpTo := H08_uniqueUpTo_holds
example : P01_normalization → P03_killed → P06_meso → S08_variance → L01_hit := L01_hit_holds
example :
    L01_hit → S02_range → S08_variance → S09_latticeInput → S03_origin → L02_rule := L02_rule_holds
example :
    L02_rule → W07_walkmax → S09_latticeInput → S12_pinnedGrowthLattice → S15_representation →
    L03_moments := L03_moments_holds
example : P03_killed → S07_kappa → P08_tilt → M01_martingale := M01_martingale_holds
example :
    P03_killed → S02_range → P08_tilt → S07_kappa → P09_killedBound → M02_energy := M02_energy_holds
example : M01_martingale → M02_energy → M03_limit := M03_limit_holds
example : M01_martingale → M02_energy → M04_properties := M04_properties_holds
example : S08_variance → P01_normalization := P01_normalization_holds
example : S08_variance → P02_brownian := P02_brownian_holds
example : P03_killed := P03_killed_holds
example :
    P01_normalization → P02_brownian → P03_killed → P09_killedBound → S08_variance →
    P04_onePoint := P04_onePoint_holds
example :
    P03_killed → S06_scalebounds → P08_tilt → P09_killedBound → S03_origin → S08_variance →
    P05_pairPoint := P05_pairPoint_holds
example :
    P05_pairPoint → P01_normalization → P04_onePoint → S02_range → S08_variance → P06_meso :=
      P06_meso_holds
example : P04_onePoint → P06_meso → P07_kernelSums := P07_kernelSums_holds
example : P08_tilt := P08_tilt_holds
example : P09_killedBound := P09_killedBound_holds
example :
    W07_walkmax → H04_unique → H01_finitePoints → H02_finiteContinuous → R01_meanRate :=
      R01_meanRate_holds
example : L01_hit → S14_coupling → M03_limit → M04_properties → R02_positive := R02_positive_holds
example : R03_potential := R03_potential_holds
example :
    R01_meanRate → R02_positive → R03_potential → M04_properties → S14_coupling → M03_limit →
    H07_measurable → R04_finite := R04_finite_holds
example :
    S12_pinnedGrowthLattice → S13_pinnedGrowth → H01_finitePoints → H06_stable → R05_pinned :=
      R05_pinned_holds
example :
    W07_walkmax → W09_walkcut → S12_pinnedGrowthLattice → S13_pinnedGrowth → H03_comparison →
    H01_finitePoints → R04_finite → E12_evolutionLimit → C26_chargeLimit → R06_removeBarrier :=
      R06_removeBarrier_holds
example :
    H01_finitePoints → H02_finiteContinuous → H03_comparison → H05_exists → H06_stable →
    S13_pinnedGrowth → R07_shift := R07_shift_holds
example :
    L02_rule → L03_moments → S12_pinnedGrowthLattice → S15_representation → R08_default :=
      R08_default_holds
example : L03_moments → R06_removeBarrier → R09_lower := R09_lower_holds
example : R10_limits := R10_limits_holds
example :
    H07_measurable → R16_transfer → M04_properties → S13_pinnedGrowth → R11_transfer :=
      R11_transfer_holds
example :
    R06_removeBarrier → R07_shift → R08_default → C21_coefficients → C26_chargeLimit →
    E12_evolutionLimit → R04_finite → R05_pinned → H03_comparison → H07_measurable →
    S13_pinnedGrowth → H01_finitePoints → R12_tested := R12_tested_holds
example : S15_representation → R13_centre := R13_centre_holds
example :
    S11_scaleLimit → S13_pinnedGrowth → S14_coupling → S15_representation → M03_limit →
    M04_properties → H01_finitePoints → H02_finiteContinuous → H04_unique → H07_measurable →
    C21_coefficients → C26_chargeLimit → E12_evolutionLimit → R04_finite → R05_pinned →
    R10_limits → R11_transfer → R12_tested → R13_centre → R17_lawBounds → R14_finiteDim :=
      R14_finiteDim_holds
example : R15_gluing := R15_gluing_holds
example :
    H04_unique → H07_measurable → M03_limit → M04_properties → S13_pinnedGrowth → R16_transfer :=
      R16_transfer_holds
example :
    H01_finitePoints → H03_comparison → H07_measurable → M03_limit → M04_properties →
    R06_removeBarrier → R07_shift → R09_lower → R16_transfer → S14_coupling → S11_scaleLimit →
    S13_pinnedGrowth → R17_lawBounds := R17_lawBounds_holds
example : S01_admissible := S01_admissible_holds
example : S06_scalebounds → S07_kappa → S02_range := S02_range_holds
example : S03_origin := S03_origin_holds
example : S03_origin → S04_lower := S04_lower_holds
example : S05_decomp := S05_decomp_holds
example : S06_scalebounds := S06_scalebounds_holds
example : S07_kappa := S07_kappa_holds
example : S06_scalebounds → S07_kappa → S08_variance := S08_variance_holds
example : S05_decomp → S09_latticeInput := S09_latticeInput_holds
example : S07_kappa → S10_input := S10_input_holds
example : S02_range → S07_kappa → S11_scaleLimit := S11_scaleLimit_holds
example : S06_scalebounds → S12_pinnedGrowthLattice := S12_pinnedGrowthLattice_holds
example : S07_kappa → S13_pinnedGrowth := S13_pinnedGrowth_holds
example :
    S02_range → S03_origin → S06_scalebounds → S07_kappa → S08_variance → S09_latticeInput →
    S10_input → S11_scaleLimit → S14_coupling := S14_coupling_holds
example :
    S03_origin → S05_decomp → S06_scalebounds → S08_variance → S15_representation :=
      S15_representation_holds
example : W01_curveSurvival := W01_curveSurvival_holds
example : W01_curveSurvival → W02_curveSurvivalSharp := W02_curveSurvivalSharp_holds
example : W02_curveSurvivalSharp → W03_curveDensity := W03_curveDensity_holds
example : S03_origin → S06_scalebounds → S04_lower → S07_kappa → W04_edge := W04_edge_holds
example :
    S03_origin → S04_lower → S06_scalebounds → S07_kappa → W03_curveDensity → W04_edge →
    P08_tilt → W05_jointosc := W05_jointosc_holds
example : W05_jointosc → S08_variance → W06_cube := W06_cube_holds
example : W06_cube → S08_variance → W07_walkmax := W07_walkmax_holds
example : W03_curveDensity → P08_tilt → P02_brownian → W08_return := W08_return_holds
example :
    W07_walkmax → W08_return → P01_normalization → S08_variance → W09_walkcut := W09_walkcut_holds

theorem C01_charge_proved : C01_charge := C01_charge_holds
theorem C02_bounds_proved : C02_bounds := C02_bounds_holds C01_charge_proved
theorem C03_total_proved : C03_total := C03_total_holds C01_charge_proved
theorem C04_partition_proved : C04_partition := C04_partition_holds C01_charge_proved
    C03_total_proved
theorem S06_scalebounds_proved : S06_scalebounds := S06_scalebounds_holds
theorem S07_kappa_proved : S07_kappa := S07_kappa_holds
theorem S08_variance_proved : S08_variance := S08_variance_holds S06_scalebounds_proved
    S07_kappa_proved
theorem C11_replacedVariance_proved : C11_replacedVariance :=
    C11_replacedVariance_holds S06_scalebounds_proved S08_variance_proved
theorem P01_normalization_proved : P01_normalization := P01_normalization_holds S08_variance_proved
theorem P02_brownian_proved : P02_brownian := P02_brownian_holds S08_variance_proved
theorem P03_killed_proved : P03_killed := P03_killed_holds
theorem P08_tilt_proved : P08_tilt := P08_tilt_holds
theorem C12_chaining_proved : C12_chaining := C12_chaining_holds C11_replacedVariance_proved
    P01_normalization_proved P02_brownian_proved P03_killed_proved P08_tilt_proved
        S08_variance_proved
theorem P09_killedBound_proved : P09_killedBound := P09_killedBound_holds
theorem P04_onePoint_proved : P04_onePoint := P04_onePoint_holds P01_normalization_proved
    P02_brownian_proved P03_killed_proved P09_killedBound_proved S08_variance_proved
theorem C13_collapse_proved : C13_collapse := C13_collapse_holds C12_chaining_proved
    P04_onePoint_proved C02_bounds_proved S08_variance_proved
theorem C14_lastUnits_proved : C14_lastUnits := C14_lastUnits_holds S08_variance_proved
theorem C15_scalar_proved : C15_scalar := C15_scalar_holds C03_total_proved C02_bounds_proved
theorem C16_conditionalFormula_proved : C16_conditionalFormula := C16_conditionalFormula_holds
    P03_killed_proved C14_lastUnits_proved S08_variance_proved C02_bounds_proved
theorem C17_slope_proved : C17_slope := C17_slope_holds P03_killed_proved S08_variance_proved
    C02_bounds_proved
theorem C18_conditional_proved : C18_conditional := C18_conditional_holds
    C16_conditionalFormula_proved C17_slope_proved P01_normalization_proved P09_killedBound_proved
        S08_variance_proved C01_charge_proved C02_bounds_proved
theorem S05_decomp_proved : S05_decomp := S05_decomp_holds
theorem S09_latticeInput_proved : S09_latticeInput := S09_latticeInput_holds S05_decomp_proved
theorem C27_ageFamily_proved : C27_ageFamily := C27_ageFamily_holds S09_latticeInput_proved
theorem C19_mean_proved : C19_mean := C19_mean_holds C13_collapse_proved C18_conditional_proved
    C15_scalar_proved C27_ageFamily_proved S08_variance_proved C02_bounds_proved
theorem C20_lipschitz_proved : C20_lipschitz := C20_lipschitz_holds C03_total_proved
    P04_onePoint_proved
theorem C21_coefficients_proved : C21_coefficients := C21_coefficients_holds C03_total_proved
    C04_partition_proved S08_variance_proved C15_scalar_proved C19_mean_proved C20_lipschitz_proved
        C27_ageFamily_proved
theorem C23_coarseLimit_proved : C23_coarseLimit := C23_coarseLimit_holds C13_collapse_proved
    C18_conditional_proved C27_ageFamily_proved S07_kappa_proved S08_variance_proved
        C02_bounds_proved C15_scalar_proved
theorem S02_range_proved : S02_range := S02_range_holds S06_scalebounds_proved S07_kappa_proved
theorem C24_farCubes_proved : C24_farCubes := C24_farCubes_holds S02_range_proved
theorem S03_origin_proved : S03_origin := S03_origin_holds
theorem P05_pairPoint_proved : P05_pairPoint := P05_pairPoint_holds P03_killed_proved
    S06_scalebounds_proved P08_tilt_proved P09_killedBound_proved S03_origin_proved
        S08_variance_proved
theorem P06_meso_proved : P06_meso := P06_meso_holds P05_pairPoint_proved P01_normalization_proved
    P04_onePoint_proved S02_range_proved S08_variance_proved
theorem C25_variance_proved : C25_variance := C25_variance_holds C24_farCubes_proved P06_meso_proved
    C02_bounds_proved S08_variance_proved
theorem C26_chargeLimit_proved : C26_chargeLimit := C26_chargeLimit_holds C23_coarseLimit_proved
    C25_variance_proved C02_bounds_proved
theorem E01_duhamel_proved : E01_duhamel := E01_duhamel_holds
theorem E02_oneSite_proved : E02_oneSite := E02_oneSite_holds C01_charge_proved
theorem E03_domination_proved : E03_domination := E03_domination_holds
theorem E04_macroTimes_proved : E04_macroTimes := E04_macroTimes_holds
theorem P07_kernelSums_proved : P07_kernelSums := P07_kernelSums_holds P04_onePoint_proved
    P06_meso_proved
theorem E05_shortDistance_proved : E05_shortDistance :=
    E05_shortDistance_holds E01_duhamel_proved P04_onePoint_proved P07_kernelSums_proved
theorem E06_finiteCompare_proved : E06_finiteCompare :=
    E06_finiteCompare_holds C01_charge_proved C03_total_proved
theorem E07_replaceSum_proved : E07_replaceSum := E07_replaceSum_holds E01_duhamel_proved
    E06_finiteCompare_proved
theorem E08_sourceApprox_proved : E08_sourceApprox := E08_sourceApprox_holds C03_total_proved
theorem E13_massBounds_proved : E13_massBounds := E13_massBounds_holds P04_onePoint_proved
    E02_oneSite_proved
theorem H01_finitePoints_proved : H01_finitePoints := H01_finitePoints_holds
theorem E10_identify_proved : E10_identify := E10_identify_holds E01_duhamel_proved
    E02_oneSite_proved E03_domination_proved E04_macroTimes_proved E05_shortDistance_proved
        E07_replaceSum_proved E08_sourceApprox_proved E13_massBounds_proved H01_finitePoints_proved
theorem H03_comparison_proved : H03_comparison := H03_comparison_holds H01_finitePoints_proved
theorem H04_unique_proved : H04_unique := H04_unique_holds H03_comparison_proved
    H01_finitePoints_proved
theorem H07_measurable_proved : H07_measurable := H07_measurable_holds H01_finitePoints_proved
    H04_unique_proved
theorem H08_uniqueUpTo_proved : H08_uniqueUpTo := H08_uniqueUpTo_holds H03_comparison_proved
    H01_finitePoints_proved
theorem M01_martingale_proved : M01_martingale := M01_martingale_holds P03_killed_proved
    S07_kappa_proved P08_tilt_proved
theorem M02_energy_proved : M02_energy := M02_energy_holds P03_killed_proved S02_range_proved
    P08_tilt_proved S07_kappa_proved P09_killedBound_proved
theorem M03_limit_proved : M03_limit := M03_limit_holds M01_martingale_proved M02_energy_proved
theorem M04_properties_proved : M04_properties := M04_properties_holds M01_martingale_proved
    M02_energy_proved
theorem E09_represent_proved : E09_represent := E09_represent_holds E03_domination_proved
    E10_identify_proved H07_measurable_proved H08_uniqueUpTo_proved H01_finitePoints_proved
        E02_oneSite_proved E01_duhamel_proved S08_variance_proved M03_limit_proved
            M04_properties_proved
theorem E11_terminal_proved : E11_terminal := E11_terminal_holds
theorem E12_evolutionLimit_proved : E12_evolutionLimit := E12_evolutionLimit_holds
    E01_duhamel_proved E09_represent_proved E10_identify_proved E11_terminal_proved
        E13_massBounds_proved H01_finitePoints_proved H07_measurable_proved H08_uniqueUpTo_proved
            M03_limit_proved M04_properties_proved
theorem H02_finiteContinuous_proved : H02_finiteContinuous := H02_finiteContinuous_holds
theorem H05_exists_proved : H05_exists := H05_exists_holds H01_finitePoints_proved
theorem H06_stable_proved : H06_stable := H06_stable_holds H01_finitePoints_proved H04_unique_proved
theorem L01_hit_proved : L01_hit := L01_hit_holds P01_normalization_proved P03_killed_proved
    P06_meso_proved S08_variance_proved
theorem L02_rule_proved : L02_rule := L02_rule_holds L01_hit_proved S02_range_proved
    S08_variance_proved S09_latticeInput_proved S03_origin_proved
theorem S04_lower_proved : S04_lower := S04_lower_holds S03_origin_proved
theorem W01_curveSurvival_proved : W01_curveSurvival := W01_curveSurvival_holds
theorem W02_curveSurvivalSharp_proved : W02_curveSurvivalSharp :=
    W02_curveSurvivalSharp_holds W01_curveSurvival_proved
theorem W03_curveDensity_proved : W03_curveDensity := W03_curveDensity_holds
    W02_curveSurvivalSharp_proved
theorem W04_edge_proved : W04_edge := W04_edge_holds S03_origin_proved S06_scalebounds_proved
    S04_lower_proved S07_kappa_proved
theorem W05_jointosc_proved : W05_jointosc := W05_jointosc_holds S03_origin_proved S04_lower_proved
    S06_scalebounds_proved S07_kappa_proved W03_curveDensity_proved W04_edge_proved P08_tilt_proved
theorem W06_cube_proved : W06_cube := W06_cube_holds W05_jointosc_proved S08_variance_proved
theorem W07_walkmax_proved : W07_walkmax := W07_walkmax_holds W06_cube_proved S08_variance_proved
theorem S12_pinnedGrowthLattice_proved : S12_pinnedGrowthLattice :=
    S12_pinnedGrowthLattice_holds S06_scalebounds_proved
theorem S15_representation_proved : S15_representation := S15_representation_holds S03_origin_proved
    S05_decomp_proved S06_scalebounds_proved S08_variance_proved
theorem L03_moments_proved : L03_moments := L03_moments_holds L02_rule_proved W07_walkmax_proved
    S09_latticeInput_proved S12_pinnedGrowthLattice_proved S15_representation_proved
theorem R01_meanRate_proved : R01_meanRate := R01_meanRate_holds W07_walkmax_proved
    H04_unique_proved H01_finitePoints_proved H02_finiteContinuous_proved
theorem S10_input_proved : S10_input := S10_input_holds S07_kappa_proved
theorem S11_scaleLimit_proved : S11_scaleLimit := S11_scaleLimit_holds S02_range_proved
    S07_kappa_proved
theorem S14_coupling_proved : S14_coupling := S14_coupling_holds S02_range_proved S03_origin_proved
    S06_scalebounds_proved S07_kappa_proved S08_variance_proved S09_latticeInput_proved
        S10_input_proved S11_scaleLimit_proved
theorem R02_positive_proved : R02_positive := R02_positive_holds L01_hit_proved S14_coupling_proved
    M03_limit_proved M04_properties_proved
theorem R03_potential_proved : R03_potential := R03_potential_holds
theorem R04_finite_proved : R04_finite := R04_finite_holds R01_meanRate_proved R02_positive_proved
    R03_potential_proved M04_properties_proved S14_coupling_proved M03_limit_proved
        H07_measurable_proved
theorem S13_pinnedGrowth_proved : S13_pinnedGrowth := S13_pinnedGrowth_holds S07_kappa_proved
theorem R05_pinned_proved : R05_pinned := R05_pinned_holds S12_pinnedGrowthLattice_proved
    S13_pinnedGrowth_proved H01_finitePoints_proved H06_stable_proved
theorem W08_return_proved : W08_return := W08_return_holds W03_curveDensity_proved P08_tilt_proved
    P02_brownian_proved
theorem W09_walkcut_proved : W09_walkcut := W09_walkcut_holds W07_walkmax_proved W08_return_proved
    P01_normalization_proved S08_variance_proved
theorem R06_removeBarrier_proved : R06_removeBarrier := R06_removeBarrier_holds W07_walkmax_proved
    W09_walkcut_proved S12_pinnedGrowthLattice_proved S13_pinnedGrowth_proved H03_comparison_proved
        H01_finitePoints_proved R04_finite_proved E12_evolutionLimit_proved C26_chargeLimit_proved
theorem R07_shift_proved : R07_shift := R07_shift_holds H01_finitePoints_proved
    H02_finiteContinuous_proved H03_comparison_proved H05_exists_proved H06_stable_proved
        S13_pinnedGrowth_proved
theorem R08_default_proved : R08_default := R08_default_holds L02_rule_proved L03_moments_proved
    S12_pinnedGrowthLattice_proved S15_representation_proved
theorem R09_lower_proved : R09_lower := R09_lower_holds L03_moments_proved R06_removeBarrier_proved
theorem R10_limits_proved : R10_limits := R10_limits_holds
theorem R16_transfer_proved : R16_transfer := R16_transfer_holds H04_unique_proved
    H07_measurable_proved M03_limit_proved M04_properties_proved S13_pinnedGrowth_proved
theorem R11_transfer_proved : R11_transfer := R11_transfer_holds H07_measurable_proved
    R16_transfer_proved M04_properties_proved S13_pinnedGrowth_proved
theorem R12_tested_proved : R12_tested := R12_tested_holds R06_removeBarrier_proved R07_shift_proved
    R08_default_proved C21_coefficients_proved C26_chargeLimit_proved E12_evolutionLimit_proved
        R04_finite_proved R05_pinned_proved H03_comparison_proved H07_measurable_proved
            S13_pinnedGrowth_proved H01_finitePoints_proved
theorem R13_centre_proved : R13_centre := R13_centre_holds S15_representation_proved
theorem R17_lawBounds_proved : R17_lawBounds := R17_lawBounds_holds H01_finitePoints_proved
    H03_comparison_proved H07_measurable_proved M03_limit_proved M04_properties_proved
        R06_removeBarrier_proved R07_shift_proved R09_lower_proved R16_transfer_proved
            S14_coupling_proved S11_scaleLimit_proved S13_pinnedGrowth_proved
theorem R14_finiteDim_proved : R14_finiteDim := R14_finiteDim_holds S11_scaleLimit_proved
    S13_pinnedGrowth_proved S14_coupling_proved S15_representation_proved M03_limit_proved
        M04_properties_proved H01_finitePoints_proved H02_finiteContinuous_proved H04_unique_proved
            H07_measurable_proved C21_coefficients_proved C26_chargeLimit_proved
                E12_evolutionLimit_proved R04_finite_proved R05_pinned_proved R10_limits_proved
                    R11_transfer_proved R12_tested_proved R13_centre_proved R17_lawBounds_proved
theorem R15_gluing_proved : R15_gluing := R15_gluing_holds
theorem S01_admissible_proved : S01_admissible := S01_admissible_holds

end D4
