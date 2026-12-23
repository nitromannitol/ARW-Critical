import ArwDensity.Defs
import ArwDensity.Statements
import ArwDensity.FamilyWired
import ArwDensity.OneSite
import ArwDensity.Means
import ArwDensity.DensityExists
import ArwDensity.PoissonInput
import ArwDensity.SquareEffect
import ArwDensity.StabRelabel
import ArwDensity.Miss
import ArwDensity.Driven
import ArwDensity.AlmostHarmonic
import ArwDensity.Effect
import ArwDensity.FamilyPoisson
import ArwDensity.Counting
import ArwDensity.Invisible
import ArwDensity.StabApart
import ArwDensity.Packing
import ArwDensity.Apart
import ArwDensity.Tails
import ArwDensity.DensityProb
import ArwDensity.AboveThreshold
import ArwDensity.DensityConjecture
import ArwDensity.DensityConjectureProb
import ArwDensity.DensityConjectureMiss
import ArwDensity.DensityConjectureFinal
import ArwDensity.StationaryDensity
import ArwDensity.CubeProb
/-
The axioms used by the results of the library.
-/

#print axioms ArwDensity.density_exists
#print axioms ArwDensity.driven_stationary
#print axioms ArwDensity.density_exists_prob
#print axioms ArwDensity.density_conjecture_of_rolla
#print axioms ArwDensity.density_conjecture_prob_of_rolla
#print axioms ArwDensity.densLeOfMiss
#print axioms ArwDensity.leDensOfLoss
#print axioms ArwDensity.mu_limit_of_miss
#print axioms ArwDensity.boxFluct_tendsto
#print axioms ArwDensity.invisible_many
#print axioms ArwDensity.stab_apart
#print axioms ArwDensity.arrive_ne_zero
#print axioms ArwDensity.stab_missInd_le
#print axioms ArwDensity.stab_missInd_mono_set
#print axioms ArwDensity.stab_missInd_addParticle_le
#print axioms ArwDensity.stab_missInd_relabel
#print axioms ArwDensity.missAt_mem
#print axioms ArwDensity.missAt_add_le
#print axioms ArwDensity.missAt_le_sub
#print axioms ArwDensity.missProb_le_missBox
#print axioms ArwDensity.stab_relabel
#print axioms ArwDensity.box_attempt
#print axioms ArwDensity.box_leave
#print axioms ArwDensity.box_jump_in
#print axioms ArwDensity.box_jump_out
#print axioms ArwDensity.stab_box
#print axioms ArwDensity.mem_shift_box
#print axioms ArwDensity.card_centres
#print axioms ArwDensity.boxes_apart
#print axioms ArwDensity.packing_subset
#print axioms ArwDensity.card_packing
#print axioms ArwDensity.occ_packing
#print axioms ArwDensity.boxCount_le
#print axioms ArwDensity.chebyshev_pairs
#print axioms ArwDensity.upper_of_lower
#print axioms ArwDensity.greenBox_holds
#print axioms ArwDensity.muDensity_holds
#print axioms ArwDensity.reachMono_holds
#print axioms ArwDensity.fixBelow_holds
#print axioms ArwDensity.keyBound_holds
#print axioms ArwDensity.lossOfFixates_holds
#print axioms ArwDensity.lossBelow_holds
#print axioms ArwDensity.density_conjecture_of_missAbove
#print axioms ArwDensity.density_conjecture_prob_of_missAbove
#print axioms ArwDensity.odoExchange_holds
#print axioms ArwDensity.odoMeas_holds
#print axioms ArwDensity.moveLawSpec_holds
#print axioms ArwDensity.firstStep_holds
#print axioms ArwDensity.reachStep_holds
#print axioms ArwDensity.boxOdo_holds
#print axioms ArwDensity.boxPush_holds
#print axioms ArwDensity.stackProb_holds
#print axioms ArwDensity.missReach_holds
#print axioms ArwDensity.odoVMeas_holds
#print axioms ArwDensity.odoShift_holds
#print axioms ArwDensity.zeroOne_holds
#print axioms ArwDensity.jumpsOften_holds
#print axioms ArwDensity.conservation_holds
#print axioms ArwDensity.propagateStep_holds
#print axioms ArwDensity.nbrGen_holds
#print axioms ArwDensity.missAbove_holds
#print axioms ArwDensity.density_conjecture_holds
#print axioms ArwDensity.density_conjecture_prob_holds
#print axioms ArwDensity.density_of_stationary
#print axioms ArwDensity.fixates_iff_odometer_lt_top
#print axioms ArwDensity.odometer_eq_top_of_rhoC_lt
#print axioms ArwDensity.density_exists_prob_cube
#print axioms ArwDensity.density_conjecture_prob_cube
#print axioms LatticeProb.measure_zero_or_one_of_translationInvariant
