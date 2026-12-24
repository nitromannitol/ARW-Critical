/- The axioms of the final theorems and of every lemma on the way. -/
import DirectedSandpile.Proofs.Comparison
import DirectedSandpile.Proofs.Fbar_props
import DirectedSandpile.Proofs.FinalBounds
import DirectedSandpile.Proofs.MuBasics
import DirectedSandpile.Proofs.MuTranslate
import DirectedSandpile.Proofs.Phi_continuousOn
import DirectedSandpile.Proofs.Phi_conv
import DirectedSandpile.Proofs.Quadratics
import DirectedSandpile.Proofs.Shared.BoxCount
import DirectedSandpile.Proofs.Shared.OdometerLimit
import DirectedSandpile.Proofs.Shared.WithLpTransfer
import DirectedSandpile.Proofs.StepProfiles
import DirectedSandpile.Proofs.Threshold
import DirectedSandpile.Proofs.WalkBasics
import DirectedSandpile.Proofs.WalkExit
import DirectedSandpile.Proofs.WeakCompactness
import DirectedSandpile.Proofs.WeakStarTests
import DirectedSandpile.Proofs.abp
import DirectedSandpile.Proofs.all_boxes
import DirectedSandpile.Proofs.box_covering
import DirectedSandpile.Proofs.box_partition
import DirectedSandpile.Proofs.box_tendsto
import DirectedSandpile.Proofs.card_straddle_le
import DirectedSandpile.Proofs.compactness
import DirectedSandpile.Proofs.cone
import DirectedSandpile.Proofs.contact
import DirectedSandpile.Proofs.contact_pos
import DirectedSandpile.Proofs.critical_barrier
import DirectedSandpile.Proofs.critical_lower
import DirectedSandpile.Proofs.ergodic
import DirectedSandpile.Proofs.eta_box_means
import DirectedSandpile.Proofs.etabar_weakStar
import DirectedSandpile.Proofs.field_of_sigma
import DirectedSandpile.Proofs.flat_of_tendsto_zero
import DirectedSandpile.Proofs.good_points
import DirectedSandpile.Proofs.good_points_of_contact
import DirectedSandpile.Proofs.good_setup
import DirectedSandpile.Proofs.inSet_mono
import DirectedSandpile.Proofs.jensen_contact
import DirectedSandpile.Proofs.killed_average_le
import DirectedSandpile.Proofs.killed_basic
import DirectedSandpile.Proofs.lawCritical_hyp
import DirectedSandpile.Proofs.limits_obstacle
import DirectedSandpile.Proofs.limits_viscosity
import DirectedSandpile.Proofs.local_clt
import DirectedSandpile.Proofs.mu_le_sum
import DirectedSandpile.Proofs.mu_mono
import DirectedSandpile.Proofs.mu_subaddFn
import DirectedSandpile.Proofs.mubar_mono
import DirectedSandpile.Proofs.mubar_shift
import DirectedSandpile.Proofs.mubar_zero
import DirectedSandpile.Proofs.notBoth_U1
import DirectedSandpile.Proofs.notBoth_boxes
import DirectedSandpile.Proofs.notBoth_overlap
import DirectedSandpile.Proofs.notBoth_step1
import DirectedSandpile.Proofs.not_both_zero
import DirectedSandpile.Proofs.one_event
import DirectedSandpile.Proofs.operator_limit
import DirectedSandpile.Proofs.regularized_convex
import DirectedSandpile.Proofs.sigma_of_barrier
import DirectedSandpile.Proofs.smaller_solution
import DirectedSandpile.Proofs.solves_unique
import DirectedSandpile.Proofs.sum_slopes_ge
import DirectedSandpile.Proofs.support
import DirectedSandpile.Proofs.volume_slopes_eq_sum
import DirectedSandpile.Proofs.walk_gauss
import DirectedSandpile.Proofs.walk_l1
import DirectedSandpile.Proofs.wn_bound
import DirectedSandpile.Proofs.wn_modulus
import DirectedSandpile.Root

#print axioms DirectedSandpile.notBoth
#print axioms DirectedSandpile.mainTheoremSigma
#print axioms DirectedSandpile.mainTheorem
#print axioms DirectedSandpile.mainTheoremField
#print axioms DirectedSandpile.criticalExample
#print axioms DirectedSandpile.T_quadP
#print axioms DirectedSandpile.T_quadQ
#print axioms DirectedSandpile.T_quadratic
#print axioms DirectedSandpile.abs_final_le
#print axioms DirectedSandpile.abs_final_sub_le
#print axioms DirectedSandpile.comparison
#print axioms DirectedSandpile.dirichlet
#print axioms DirectedSandpile.final_bounds
#print axioms DirectedSandpile.odo_le
#print axioms DirectedSandpile.all_boxes
#print axioms DirectedSandpile.box_covering
#print axioms DirectedSandpile.box_tendsto
#print axioms DirectedSandpile.card_straddle_le
#print axioms DirectedSandpile.ergodicAt_ae
#print axioms DirectedSandpile.ergodic_subadd
#print axioms DirectedSandpile.isoCube_L1
#print axioms DirectedSandpile.cone
#print axioms DirectedSandpile.critical_barrier
#print axioms DirectedSandpile.critical_lower
#print axioms DirectedSandpile.lawCritical_hyp
#print axioms DirectedSandpile.smaller_solution
#print axioms DirectedSandpile.step_down
#print axioms DirectedSandpile.step_up
#print axioms DirectedSandpile.Fbar_props
#print axioms DirectedSandpile.Fbar_threshold
#print axioms DirectedSandpile.SigmaBar_props
#print axioms DirectedSandpile.interior_of_strict
#print axioms DirectedSandpile.mubar_mono
#print axioms DirectedSandpile.mubar_shift
#print axioms DirectedSandpile.mubar_zero
#print axioms DirectedSandpile.not_both_zero
#print axioms DirectedSandpile.one_event
#print axioms DirectedSandpile.sigma_of_barrier
#print axioms DirectedSandpile.eta_box_means
#print axioms DirectedSandpile.etabar_weakStar
#print axioms DirectedSandpile.field_of_sigma
#print axioms DirectedSandpile.operator_limit
#print axioms DirectedSandpile.solves_unique
#print axioms DirectedSandpile.weakStar_of_tests
#print axioms DirectedSandpile.contact_pos
#print axioms DirectedSandpile.good_points
#print axioms DirectedSandpile.good_points_of_contact
#print axioms DirectedSandpile.good_setup
#print axioms DirectedSandpile.jensen_contact
#print axioms DirectedSandpile.regularized_convex
#print axioms DirectedSandpile.Phi_continuousOn
#print axioms DirectedSandpile.Phi_conv
#print axioms DirectedSandpile.compactness
#print axioms DirectedSandpile.limit_props
#print axioms DirectedSandpile.local_clt
#print axioms DirectedSandpile.subsequence_principle
#print axioms DirectedSandpile.walk_gauss
#print axioms DirectedSandpile.wn_bound
#print axioms DirectedSandpile.wn_modulus
#print axioms DirectedSandpile.inSet_mono
#print axioms DirectedSandpile.limits_obstacle
#print axioms DirectedSandpile.limits_viscosity
#print axioms DirectedSandpile.support
#print axioms DirectedSandpile.box_partition
#print axioms DirectedSandpile.contact_exists
#print axioms DirectedSandpile.contact_exists_star
#print axioms DirectedSandpile.contact_spread
#print axioms DirectedSandpile.contact_spread_star
#print axioms DirectedSandpile.killed_average_le
#print axioms DirectedSandpile.notBoth_U0
#print axioms DirectedSandpile.notBoth_U1
#print axioms DirectedSandpile.notBoth_boxes
#print axioms DirectedSandpile.notBoth_overlap
#print axioms DirectedSandpile.notBoth_step1
#print axioms DirectedSandpile.sum_slopes_ge
#print axioms DirectedSandpile.sum_slopes_ge_star
#print axioms DirectedSandpile.abp
#print axioms DirectedSandpile.flat_of_tendsto_zero
#print axioms DirectedSandpile.muStar_eq_mu
#print axioms DirectedSandpile.mu_eq_zero
#print axioms DirectedSandpile.mu_le_sum
#print axioms DirectedSandpile.mu_mono
#print axioms DirectedSandpile.mu_shift
#print axioms DirectedSandpile.mu_subaddFn
#print axioms DirectedSandpile.mu_translate
#print axioms DirectedSandpile.mu_union_le
#print axioms DirectedSandpile.slopeAt_add_affine
#print axioms DirectedSandpile.slopes_restrict
#print axioms DirectedSandpile.tendsto_card_lattice
#print axioms DirectedSandpile.volume_slopes_eq_sum
#print axioms DirectedSandpile.volume_slopes_ne_top
#print axioms DirectedSandpile.killed_basic
#print axioms DirectedSandpile.walk_add
#print axioms DirectedSandpile.walk_basic
#print axioms DirectedSandpile.walk_exit
#print axioms DirectedSandpile.walk_l1
#print axioms DirectedSandpile.walk_l1_space
#print axioms DirectedSandpile.walk_second_moment
#print axioms LatticeProb.exists_subseq_tendsto_integral_mul_of_bounded
#print axioms LatticeProb.exists_subseq_tendsto_integral_mul_of_mem_Icc
