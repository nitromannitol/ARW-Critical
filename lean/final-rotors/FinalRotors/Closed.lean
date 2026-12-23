/-
Symmetry in final rotors: statements that were proved from other named statements, with
those hypotheses discharged.
-/
import AlignedRotor.Circularity
import AlignedRotor.Process
import FinalRotors.C
import FinalRotors.CenExpand
import FinalRotors.CenHarm
import FinalRotors.CenLower
import FinalRotors.CenPair
import FinalRotors.CenStrip
import FinalRotors.CenTest
import FinalRotors.D2
import FinalRotors.D4
import FinalRotors.E1Sync
import FinalRotors.E2a
import FinalRotors.E2bMeans
import FinalRotors.E3
import FinalRotors.E3Abs
import FinalRotors.E3Rows
import FinalRotors.E3Sup
import FinalRotors.F
import FinalRotors.F3
import FinalRotors.F4aFormula
import FinalRotors.F4bHeight
import FinalRotors.F4bRotor
import FinalRotors.F5K
import FinalRotors.F5O
import FinalRotors.FlowStep
import FinalRotors.G1a0
import FinalRotors.G1a1
import FinalRotors.G1a2
import FinalRotors.G1a3
import FinalRotors.G1b
import FinalRotors.G1c1
import FinalRotors.G1c2
import FinalRotors.G1c3
import FinalRotors.G1d0
import FinalRotors.G1d1
import FinalRotors.G1d2
import FinalRotors.G5a
import FinalRotors.G5b
import FinalRotors.G5bHeat
import FinalRotors.G5bLow
import FinalRotors.G5bShift
import FinalRotors.G9aApprox
import FinalRotors.G9aShift
import FinalRotors.G9b
import FinalRotors.G9bCond
import FinalRotors.G9bGreedy
import FinalRotors.G9bList
import FinalRotors.G9bProd
import FinalRotors.G9cCentral
import FinalRotors.G9cDisk
import FinalRotors.G9d
import FinalRotors.G9dExp
import FinalRotors.G9dFacts
import FinalRotors.G9dRange
import FinalRotors.G9dTrials
import FinalRotors.G9dWin
import FinalRotors.H2
import FinalRotors.H2Grad
import FinalRotors.H2Radial
import FinalRotors.H2Sys
import FinalRotors.H3
import FinalRotors.I1
import FinalRotors.I1Ortho
import FinalRotors.I1a
import FinalRotors.I1b
import FinalRotors.I2
import FinalRotors.I2Absorb
import FinalRotors.I2Eta
import FinalRotors.I2Init
import FinalRotors.I2Moments
import FinalRotors.Interfaces
import FinalRotors.J1c
import FinalRotors.J1d
import FinalRotors.J1f
import FinalRotors.J2
import FinalRotors.J20
import FinalRotors.J2Holds
import FinalRotors.J3
import FinalRotors.J3Cross
import FinalRotors.J3Disk
import FinalRotors.J3Lines
import FinalRotors.J3Place
import FinalRotors.J4
import FinalRotors.J4Cost
import FinalRotors.J4CostTrue
import FinalRotors.J4Cover
import FinalRotors.J4Finite
import FinalRotors.J4Good
import FinalRotors.J4Period
import FinalRotors.J4Tiles
import FinalRotors.K1Alg
import FinalRotors.K1Forms
import FinalRotors.K1Tail
import FinalRotors.K2
import FinalRotors.K2Discard
import FinalRotors.K2Group
import FinalRotors.K2Near
import FinalRotors.K2Out
import FinalRotors.K2Pair
import FinalRotors.K2Sum
import FinalRotors.K2Vertex
import FinalRotors.K3
import FinalRotors.K3Assembly
import FinalRotors.K3Identity
import FinalRotors.M0
import FinalRotors.M1
import FinalRotors.M1Grid
import FinalRotors.M1Main
import FinalRotors.M1Phi
import FinalRotors.M1Tile
import FinalRotors.M1Upper
import FinalRotors.M1Wall
import FinalRotors.M1Wtail
import FinalRotors.M2
import FinalRotors.M2Int
import FinalRotors.M3
import FinalRotors.M3Assembly
import FinalRotors.M3Both
import FinalRotors.M3Cross
import FinalRotors.M3Trial
import FinalRotors.M3Vertex
import FinalRotors.Pairs
import FinalRotors.PairsHalf
import FinalRotors.PairsMean
import FinalRotors.PlanarObservation
import FinalRotors.R0
import FinalRotors.R12
import FinalRotors.R1Avg
import FinalRotors.R2Period
import FinalRotors.R2Rim
import FinalRotors.R3
import FinalRotors.S2
import FinalRotors.S3
import FinalRotors.S4
import FinalRotors.S6
import FinalRotors.Sc
import FinalRotors.Statements
import FinalRotors.U1
import FinalRotors.U1Field
import FinalRotors.U1L
import FinalRotors.UniLong
import FinalRotors.UniStrip
import FinalRotors.W1
import FinalRotors.W1Cover
import FinalRotors.W1Sum
import FinalRotors.W1Weight
import FinalRotors.W2
import FinalRotors.X13
import FinalRotors.X14a
import FinalRotors.X14b
import FinalRotors.X14m
import FinalRotors.X15a
import FinalRotors.X15b
import FinalRotors.X16
import FinalRotors.X17
import FinalRotors.X23Flow
import FinalRotors.X23Grid
import FinalRotors.X24
import FinalRotors.X24a
import FinalRotors.X24b
import FinalRotors.X24c
import FinalRotors.X24d
import FinalRotors.X24e
import FinalRotors.X25
import FinalRotors.X4a
import FinalRotors.X4b
import FinalRotors.X5
import FinalRotors.X6a
import FinalRotors.X6b
import FinalRotors.X7
import FinalRotors.X8
import FinalRotors.X8Count

namespace FinalRotors

/-- The optimality inequality. -/
theorem optIneq_closed : optIneq := optIneq_of torusBasics_holds minExists_holds

/-- The cycle bound. -/
theorem cycleBound_closed : cycleBound := cycleBound_of optIneq_closed flowFacts_holds

/-- There is a compatible potential. -/
theorem compatPotential_closed : compatPotential := compatPotential_of cycleBound_closed

/-- A compatible potential takes only half values. -/
theorem compatHalf_closed : compatHalf := compatHalf_of minExists_holds flowFacts_holds

/-- The energy bound for the two fields. -/
theorem etaEnergy_closed : etaEnergy := etaEnergy_of torusBasics_holds

/-- The crossing lemma, the count of the common edges. -/
theorem crossCount_closed : CrossCount := CrossCount_holds torusBasics_holds

/-- The crossing lemma, the alternation. -/
theorem alternateLines_closed : AlternateLines := AlternateLines_holds torusBasics_holds

/-- The last and first meeting of the transverse line with the sides. -/
theorem meeting_closed : meeting := meeting_of crossOnce_holds

/-- One disk from a lift of the current change. -/
theorem oneDisk_closed : oneDisk := oneDisk_holds crossOnce_holds levelLines_holds meeting_closed

/-- The averaged shift estimate for the heat kernel. -/
theorem shiftAverage_closed : shiftAverage := shiftAverage_of heatKernelFacts_holds heatDiff_holds

/-- The heat identity for the gradient. -/
theorem heatIdentity_closed : heatIdentity := heatIdentity_of heatKernelFacts_holds

/-- The bound for the second differences of the heat flow. -/
theorem heatSecond_closed : heatSecond := heatSecond_of heatKernelFacts_holds heatDiff_holds

/-- The low frequency bound for the heat flow. -/
theorem lowFreq_closed : lowFreq := lowFreq_of heatKernelFacts_holds heatDiff_holds

/-- The decay of the heat flow. -/
theorem heatDecay_closed : heatDecay := heatDecay_of shiftAverage_closed pigeonholeApprox_holds heatKernelFacts_holds

/-- The heat kernel lemma. -/
theorem lemHeat_closed : lemHeat :=
  lemHeat_of heatDecay_closed lowFreq_closed heatIdentity_closed heatSecond_closed heatKernelFacts_holds

/-- The two pairings on a torus. -/
theorem torusPairings_closed : torusPairings := torusPairings_of halfPairing_holds meanPairing_holds

/-- The canonical minimiser reaches the grid. -/
theorem canonReach_closed : canonReach := canonReach_of torusBasics_holds etaEnergy_closed

/-- -/
theorem odometerGradient_closed : odometerGradient := odometerGradient_of kernelGradient_holds radialFacts_holds

/-- -/
theorem bulkBound_closed : bulkBound := bulkBound_of odometerGradient_closed inflow_rotCount_holds

/-- The payment inequality on the edges, from the bound at one edge. -/
theorem edgeFacts_closed : edgeFacts := edgeFacts_of edgeInt_holds

/-- The same for the arrows of a system. -/
theorem stackFacts_closed : stackFacts := stackFacts_of edgeInt_holds lemVertex_holds

/-- The same for the references. -/
theorem refFacts_closed : refFacts := refFacts_of refInt_holds lemVertex_holds

/-- -/
theorem pairFacts_closed : pairFacts := k2_pair_holds k1_vertex_holds e1_true_holds e1_corr_holds lemVertex_holds

/-- The squares of lines that a passage bounds. -/
theorem facesOfLines_closed : facesOfLines :=
  facesOfLines_of cycleLine_holds lineSides_holds (fun _ => linesMeet_holds) (fun _ _ => fourLines_holds)

/-- The square is shifted by a constant. -/
theorem squareShift_closed : squareShift := squareShift_of facesOfLines_closed eq_of_faces_holds

/-- The grid of essential dual cycles. -/
theorem gridCycles_closed : gridCycles :=
  gridCycles_of torusBasics_holds cycleDecomp_holds flowFacts_holds cycleBound_closed compatPotential_closed
    compatHalf_closed etaEnergy_closed dualSwap_holds minExists_holds

/-- The torus proposition, for all primitive periods at once. -/
theorem torusCovariant_closed : torusCovariant :=
  torusCovariant_of torusBasics_holds classExists_holds minExists_holds compatPotential_closed compatHalf_closed
    etaEnergy_closed gridCycles_closed cycleGrid_holds trapCircuit_holds escapeNoCcw_holds canonReach_closed
    canonUnique_holds unitCycle_holds flowFacts_holds dualSwap_holds

/-- The midpoint construction exists. -/
theorem midpointExists_closed : midpointExists :=
  midpointExists_of torusBasics_holds flowOnStep_holds medialFormula_holds latticeLoopTurn_holds
    medialTurning_holds medialCcw_holds essentialTurning_holds heightExists_holds rotorsOfHeight_holds
    zeroWalk_holds walksMeet_holds rotorAcyclic_holds

/-- The bad-site bound. -/
theorem corBad_closed : corBad :=
  corBad_of j4_diskGood_holds j4_costNat_holds j4_pay_holds j4_costTrue_holds j4_costRef_holds
    j4_periodCost_holds j4_torStack_holds j4_periodic_holds j4_cover_holds j4_tiles_holds j4_lossFinite_holds
    diskCount_holds placement_holds j1_true_holds j1_ref_holds j1_marks_holds disk_inside_holds
    disk_crossed_holds lemVertex_holds weightLower_holds weightUpper_holds

/-- The slopes whose periods are not good have small area. -/
theorem badAreaOfGood_closed (c0 Cs : ℝ) : BadAreaOfGood c0 Cs :=
  badAreaOfGood_of r2_rim_holds r2_period_holds r2_density_holds c0 Cs

/-- The average over the centres. -/
theorem averageCentres_closed : AverageCentres :=
  averageCentres_of r1_average_holds r1_rim_holds AlignedRotor.alignedRelease_holds
    AlignedRotor.alignedCircularity_holds

/-- The last sentence of the midpoint construction. -/
theorem midpointBounds_closed : midpointBounds :=
  midpointBounds_of torusBasics_holds flowOnStep_holds medialFormula_holds essentialTurning_holds zeroWalk_holds
    incK_holds walkOsc_holds walkBound_holds

/-- The bad set of the scales in the good periods lemma. -/
theorem badMeasure_closed : badMeasure := badMeasure_of condProb_holds prodProb_holds greedy_holds listSum_holds

/-- The cost average lemma. -/
theorem costAverage_closed : costAverage :=
  costAverage_of tileAverage_holds wtailSum_holds phiPiece_holds gridSum_holds upperPiece_holds mainPiece_holds
    wallPiece_holds weightUpper_holds covIdentity_holds j4_periodCost_holds j4_torStack_holds j4_periodic_holds
    refFacts_closed

/-- The trial potential lemma. -/
theorem trialExists_closed (c0 Cu : ℝ) (hc0 : 0 < c0) : TrialExists c0 Cu :=
  trialExists_of e3_contract_holds e3_lip_holds (fun _ _ => e3_abstract_holds) e3_sup_holds weightUpper_holds
    weightMeans_holds e3_rowS_of e3_rowP_of e3_rowM_of c0 Cu hc0

/-- The uniform bounds. -/
theorem uniformBounds_closed : uniformBounds :=
  uniformBounds_of torusBasics_holds (uni_field_holds torusBasics_holds uni_strips_holds) lemHeat_closed
    uni_levelE_holds uni_longE_holds uni_levelAl_holds uni_longAl_holds

/-- The good periods lemma: good periods exist. -/
theorem goodPeriods_closed : ∃ c0 Cs : ℝ, GoodPeriods c0 Cs :=
  goodPeriods_of (goodAssembly_of diskTrials_holds fewSuccesses_holds scaleRange_holds shiftAtS0_holds)
    badMeasure_closed centralMany_holds diskFromCentral_holds subdisk_holds winArea_holds successExp_holds
    trialFacts_holds shiftArea_holds

/-- The bound of the half errors. -/
theorem halfError_closed : halfError :=
  halfError_of k1_exist_holds k1_forms_holds k1_vertex_holds k1_groups_holds k1_crude_holds k1_base_holds
    k1_tail_holds k2_near_holds k2_discard_holds k2_pair_holds k2_out_holds k2_group_holds k2_vertex_holds
    k2_sum_holds weightUpper_holds weightLower_holds corBad_closed lemVertex_holds e1_true_holds e1_corr_holds

/-- The first cost estimate. -/
theorem cost1_closed : cost1 :=
  cost1_of m3_vertex_holds m3_trial_holds m3_cross_holds m3_both_holds cost1Assembly_holds k1_exist_holds
    k1_vertex_holds costAverage_closed weightUpper_holds weightLower_holds edgeFacts_closed refInt_holds

/-- The second cost estimate. -/
theorem cost2_closed : cost2 :=
  cost2_of k3_identity_holds k3_assembly_holds stackFacts_closed refFacts_closed k1_vertex_holds weightUpper_holds
    weightLower_holds e1_corr_holds halfError_closed

/-- The centre lemma. -/
theorem lemCenter_closed : lemCenter :=
  lemCenter_of cen_strip_holds cen_lower_holds cen_expand_holds cen_test_of cen_harm_holds cen_pair_holds
    trueSysSystem_holds bulkBound_closed rotCount_bounds_holds

/-- **Main theorem.** The number of exceptional sites is `o(n)`, for the aggregate of every `n`. -/
theorem finalRotorDensity_holds : finalRotorDensity := by
  have ortho : orthoBound := orthoBound_of i1_dot_holds i1_stack_holds i1_ortho_holds lemCenter_closed bulkBound_closed trueSysSystem_holds
  have init : initAll := initAll_of i2_moments_holds i2_absorb_holds i2_eta_holds i2_mono_holds i2_init_holds
    sumsFinite_holds costAverage_closed cost1_closed cost2_closed ortho trialExists_closed
    planarObservation_holds trueSysSystem_holds
  exact root_closed goodPeriods_closed badAreaOfGood_closed
    (refsExist_of torusCovariant_closed midpointExists_closed uniformBounds_closed midpointBounds_closed) init
    (fun Cst c0 Cs Cu hc hCst => windowBound_of Cst c0 Cs Cu hc hCst w1_weight_holds w1_cover_holds w1_sum_holds
      x23_grid_holds x23_flow_holds costAverage_closed edgeFacts_closed stackFacts_closed trueSysSystem_holds
      j1_true_holds rotCount_bounds_holds mem_exceptional_iff_holds wPassage_holds unitPass_holds squareShift_closed)
    region_of_large_holds Scales_holds averageCentres_closed

/-- The same for the process that releases one particle after another. -/
theorem finalRotorDensityProcess_holds : finalRotorDensityProcess :=
  finalRotorDensityProcess_of finalRotorDensity_holds

end FinalRotors

#print axioms FinalRotors.optIneq_closed
#print axioms FinalRotors.cycleBound_closed
#print axioms FinalRotors.compatPotential_closed
#print axioms FinalRotors.compatHalf_closed
#print axioms FinalRotors.etaEnergy_closed
#print axioms FinalRotors.crossCount_closed
#print axioms FinalRotors.alternateLines_closed
#print axioms FinalRotors.meeting_closed
#print axioms FinalRotors.oneDisk_closed
#print axioms FinalRotors.shiftAverage_closed
#print axioms FinalRotors.heatIdentity_closed
#print axioms FinalRotors.heatSecond_closed
#print axioms FinalRotors.lowFreq_closed
#print axioms FinalRotors.heatDecay_closed
#print axioms FinalRotors.lemHeat_closed
#print axioms FinalRotors.torusPairings_closed
#print axioms FinalRotors.canonReach_closed
#print axioms FinalRotors.odometerGradient_closed
#print axioms FinalRotors.bulkBound_closed
#print axioms FinalRotors.edgeFacts_closed
#print axioms FinalRotors.stackFacts_closed
#print axioms FinalRotors.refFacts_closed
#print axioms FinalRotors.pairFacts_closed
#print axioms FinalRotors.facesOfLines_closed
#print axioms FinalRotors.squareShift_closed
#print axioms FinalRotors.gridCycles_closed
#print axioms FinalRotors.torusCovariant_closed
#print axioms FinalRotors.midpointExists_closed
#print axioms FinalRotors.corBad_closed
#print axioms FinalRotors.badAreaOfGood_closed
#print axioms FinalRotors.averageCentres_closed
#print axioms FinalRotors.midpointBounds_closed
#print axioms FinalRotors.badMeasure_closed
#print axioms FinalRotors.costAverage_closed
#print axioms FinalRotors.cost1_closed
#print axioms FinalRotors.cost2_closed
#print axioms FinalRotors.halfError_closed
#print axioms FinalRotors.goodPeriods_closed
#print axioms FinalRotors.trialExists_closed
#print axioms FinalRotors.uniformBounds_closed
#print axioms FinalRotors.lemCenter_closed
#print axioms FinalRotors.finalRotorDensity_holds
#print axioms FinalRotors.finalRotorDensityProcess_holds
