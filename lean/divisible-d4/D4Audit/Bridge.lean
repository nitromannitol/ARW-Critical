import D4.Statements
import D4.Stage2.Further
import D4.Stage3.Statements3
import D4Audit.Vocabulary.Setting
import D4Audit.Vocabulary.Further
import D4Audit.Vocabulary.Third

/-!
# The vocabulary of the audit is that of the library

For every definition that the statements of the three theorems use, this file proves that
the copy in `D4Audit/Vocabulary` equals the definition of the library.  A structure and
its copy are two different types, so for those that are propositions the file proves
that the two predicates are equal.  The three results are
`D4Audit.MainTheorem ↔ D4.MainTheorem`,
`D4Audit.FurtherConclusions ↔ D4.FurtherConclusions` and
`D4Audit.ThirdStage ↔ D4.ThirdStage`.

In the equalities of definitions the two sides are the same term up to the names of the
constants.  The command `kernel_eq` adds such a theorem with the proof `Eq.refl` and leaves
the whole check to the kernel, which does it at once; the elaborator does not finish on the
statements of several of them.  `kernel_rfl` is the same for a goal inside a proof.
-/

open MeasureTheory
open scoped ENNReal NNReal SchwartzMap

/-- `kernel_eq n a b` adds the theorem `n : @a = @b`, proved by `Eq.refl`.  The kernel checks
the statement and the proof when the theorem is added. -/
local elab "kernel_eq " n:ident a:ident b:ident : command =>
  Lean.Elab.Command.liftTermElabM do
    let a ← Lean.realizeGlobalConstNoOverload a
    let b ← Lean.realizeGlobalConstNoOverload b
    let info ← Lean.getConstInfo a
    let us := info.levelParams.map Lean.Level.param
    let u ← Lean.Meta.getLevel info.type
    Lean.addDecl <| .thmDecl
      { name := (← Lean.getCurrNamespace) ++ n.getId
        levelParams := info.levelParams
        type := Lean.mkApp3 (.const ``Eq [u]) info.type (.const a us) (.const b us)
        value := Lean.mkApp2 (.const ``Eq.refl [u]) info.type (.const a us) }

/-- Closes `a = b` with `Eq.refl a`; the kernel checks that `a` and `b` agree. -/
local elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (α, a, _) := (← Lean.instantiateMVars (← g.getType)).eq?
    | Lean.throwError "kernel_rfl: the goal is not an equality"
  g.assign (Lean.mkApp2 (.const ``Eq.refl [← Lean.Meta.getLevel α]) α a)

namespace D4Audit.Bridge

/-! ### Lattice -/

kernel_eq site_eq D4Audit.LatticeProb.Site _root_.LatticeProb.Site
kernel_eq unit_eq D4Audit.LatticeProb.unit _root_.LatticeProb.unit
kernel_eq nbrSum_eq D4Audit.LatticeProb.nbrSum _root_.LatticeProb.nbrSum
kernel_eq iidLaw_eq D4Audit.LatticeProb.iidLaw _root_.LatticeProb.iidLaw

/-! ### The sandpile -/

kernel_eq relax_eq D4Audit.Sandpile.relax _root_.Sandpile.relax
kernel_eq odometer_eq D4Audit.Sandpile.odometer _root_.Sandpile.odometer
kernel_eq massLaw_eq D4Audit.Sandpile.massLaw _root_.Sandpile.massLaw
kernel_eq centeredMassLaw_eq D4Audit.Sandpile.centeredMassLaw _root_.Sandpile.centeredMassLaw
kernel_eq meanOdometer_eq D4Audit.Sandpile.meanOdometer _root_.Sandpile.meanOdometer
kernel_eq boxDist_eq D4Audit.Sandpile.boxDist _root_.Sandpile.boxDist
kernel_eq boxFinset_eq D4Audit.Sandpile.boxFinset _root_.Sandpile.boxFinset

/-! ### Test functions and Sobolev norms -/

kernel_eq space_eq D4Audit.LatticeProb.Sobolev.Space _root_.LatticeProb.Sobolev.Space
kernel_eq isTestFn_eq D4Audit.LatticeProb.Sobolev.IsTestFn _root_.LatticeProb.Sobolev.IsTestFn
kernel_eq sobolevNormSq_eq
  D4Audit.LatticeProb.Sobolev.sobolevNormSq
  _root_.LatticeProb.Sobolev.sobolevNormSq
kernel_eq isDomain_eq D4Audit.LatticeProb.Sobolev.IsDomain _root_.LatticeProb.Sobolev.IsDomain
kernel_eq sobolevWeight_eq
  D4Audit.LatticeProb.Sobolev.sobolevWeight
  _root_.LatticeProb.Sobolev.sobolevWeight

/-! ### Kernel and embedding -/

kernel_eq heatKernelBM_eq
  D4Audit.Sandpile.Continuum.heatKernelBM
  _root_.Sandpile.Continuum.heatKernelBM
kernel_eq embed_eq D4Audit.Sandpile.Continuum.embed _root_.Sandpile.Continuum.embed

/-! ### Weighted Fourier spaces -/

kernel_eq testFnSubmodule_eq
  D4Audit.Sandpile.Continuum.testFnSubmodule
  _root_.Sandpile.Continuum.testFnSubmodule
kernel_eq weightedFourierTestMap_eq
  D4Audit.Sandpile.Continuum.weightedFourierTestMap
  _root_.Sandpile.Continuum.weightedFourierTestMap
kernel_eq physicalL2_eq D4Audit.Sandpile.Continuum.physicalL2 _root_.Sandpile.Continuum.physicalL2
kernel_eq physicalIm_eq D4Audit.Sandpile.Continuum.physicalIm _root_.Sandpile.Continuum.physicalIm
kernel_eq realFourierSpace_eq
  D4Audit.Sandpile.Continuum.realFourierSpace
  _root_.Sandpile.Continuum.realFourierSpace
kernel_eq realFourierSpace_innerProductSpace_eq
  D4Audit.Sandpile.Continuum.realFourierSpace_innerProductSpace
  _root_.Sandpile.Continuum.realFourierSpace_innerProductSpace
kernel_eq realWeightedFourierTestMap_eq
  D4Audit.Sandpile.Continuum.realWeightedFourierTestMap
  _root_.Sandpile.Continuum.realWeightedFourierTestMap

/-! ### Sobolev spaces on a domain -/

kernel_eq realPhysicalL2_eq
  D4Audit.Sandpile.Continuum.realPhysicalL2
  _root_.Sandpile.Continuum.realPhysicalL2
kernel_eq domainRestriction_eq
  D4Audit.Sandpile.Continuum.domainRestriction
  _root_.Sandpile.Continuum.domainRestriction
kernel_eq domainKernel_eq
  D4Audit.Sandpile.Continuum.domainKernel
  _root_.Sandpile.Continuum.domainKernel
kernel_eq domainSobolev_eq
  D4Audit.Sandpile.Continuum.domainSobolev
  _root_.Sandpile.Continuum.domainSobolev
kernel_eq domainSobolev_normedAddCommGroup_eq
  D4Audit.Sandpile.Continuum.domainSobolev_normedAddCommGroup
  _root_.Sandpile.Continuum.domainSobolev_normedAddCommGroup
kernel_eq domainSobolev_normedSpace_eq
  D4Audit.Sandpile.Continuum.domainSobolev_normedSpace
  _root_.Sandpile.Continuum.domainSobolev_normedSpace
kernel_eq domainSobolev_innerProductSpace_eq
  D4Audit.Sandpile.Continuum.domainSobolev_innerProductSpace
  _root_.Sandpile.Continuum.domainSobolev_innerProductSpace
kernel_eq domainQuotientMap_eq
  D4Audit.Sandpile.Continuum.domainQuotientMap
  _root_.Sandpile.Continuum.domainQuotientMap
kernel_eq domainTestMap_eq
  D4Audit.Sandpile.Continuum.domainTestMap
  _root_.Sandpile.Continuum.domainTestMap
kernel_eq domainSobolevZero_eq
  D4Audit.Sandpile.Continuum.domainSobolevZero
  _root_.Sandpile.Continuum.domainSobolevZero
kernel_eq domainSobolevZero_innerProductSpace_eq
  D4Audit.Sandpile.Continuum.domainSobolevZero_innerProductSpace
  _root_.Sandpile.Continuum.domainSobolevZero_innerProductSpace
kernel_eq domainTestMapZero_eq
  D4Audit.Sandpile.Continuum.domainTestMapZero
  _root_.Sandpile.Continuum.domainTestMapZero
kernel_eq domainL2_eq D4Audit.Sandpile.Continuum.domainL2 _root_.Sandpile.Continuum.domainL2
kernel_eq latticeDomainDual_eq
  D4Audit.Sandpile.Continuum.latticeDomainDual
  _root_.Sandpile.Continuum.latticeDomainDual
kernel_eq rigidChart_eq D4Audit.Sandpile.Continuum.rigidChart _root_.Sandpile.Continuum.rigidChart

/-! ### The support box -/

kernel_eq supportBox_eq D4Audit.Sandpile.Support.supportBox _root_.Sandpile.Support.supportBox

/-! ### The objects of the theorem -/

kernel_eq e4_eq D4Audit.E4 _root_.D4.E4
kernel_eq nuStar_eq D4Audit.nuStar _root_.D4.nuStar
kernel_eq moment_eq D4Audit.moment _root_.D4.moment
kernel_eq kappa_eq D4Audit.kappa _root_.D4.kappa
kernel_eq pinnedCov_eq D4Audit.pinnedCov _root_.D4.pinnedCov
kernel_eq isScaleLimit_eq D4Audit.IsScaleLimit _root_.D4.IsScaleLimit
kernel_eq approxMeasure_eq D4Audit.approxMeasure _root_.D4.approxMeasure
kernel_eq reaction_eq D4Audit.reaction _root_.D4.reaction
kernel_eq heatSolves_eq D4Audit.HeatSolves _root_.D4.HeatSolves
kernel_eq limitPairing_eq D4Audit.limitPairing _root_.D4.limitPairing
kernel_eq massesLaw_eq D4Audit.massesLaw _root_.D4.massesLaw
kernel_eq latticeField_eq D4Audit.latticeField _root_.D4.latticeField

/-! ### The structures -/

theorem smoothBoundaryGraph_iff {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (D : Set E) (c : E) :
    Nonempty (D4Audit.Sandpile.Continuum.SmoothBoundaryGraph X E D c) ↔
      Nonempty (_root_.Sandpile.Continuum.SmoothBoundaryGraph X E D c) :=
  ⟨fun ⟨g⟩ => ⟨⟨g.coordinates, g.radius, g.radius_pos, g.height, g.height_zero, g.smooth,
      g.interior⟩⟩,
    fun ⟨g⟩ => ⟨⟨g.coordinates, g.radius, g.radius_pos, g.height, g.height_zero, g.smooth,
      g.interior⟩⟩⟩

theorem isSmoothDomain_eq : @D4Audit.IsSmoothDomain = @_root_.D4.IsSmoothDomain := by
  funext U
  exact propext (and_congr Iff.rfl (forall₂_congr fun p _ => smoothBoundaryGraph_iff U p))

theorem admissible_eq : @D4Audit.Admissible = @_root_.D4.Admissible := by
  funext χ
  exact propext ⟨fun h => ⟨h.ne_zero, h.even, h.nonneg, h.fourier_support⟩,
    fun h => ⟨h.ne_zero, h.even, h.nonneg, h.fourier_support⟩⟩

theorem isScaleField_eq : @D4Audit.IsScaleField = @_root_.D4.IsScaleField := by
  funext Ω _ χ P X
  exact propext ⟨fun h => ⟨h.measurable, h.continuous, h.gaussian, h.centred, h.covariance⟩,
    fun h => ⟨h.measurable, h.continuous, h.gaussian, h.centred, h.covariance⟩⟩

theorem isPinnedField_eq : @D4Audit.IsPinnedField = @_root_.D4.IsPinnedField := by
  funext Ω _ χ P F
  exact propext
    ⟨fun h => ⟨h.measurable, h.continuous, h.gaussian, h.centred, h.at_zero, h.covariance⟩,
      fun h => ⟨h.measurable, h.continuous, h.gaussian, h.centred, h.at_zero, h.covariance⟩⟩

theorem isInput_eq : @D4Audit.IsInput = @_root_.D4.IsInput := by
  funext Ω _ χ P X F
  refine propext ⟨fun h => ⟨?_, ?_, h.indep⟩, fun h => ⟨?_, ?_, h.indep⟩⟩
  · exact isScaleField_eq ▸ h.scale
  · exact isPinnedField_eq ▸ h.pinned
  · exact isScaleField_eq.symm ▸ h.scale
  · exact isPinnedField_eq.symm ▸ h.pinned

theorem isBarrierMeasure_eq : @D4Audit.IsBarrierMeasure = @_root_.D4.IsBarrierMeasure := by
  funext Ω _ P X b D
  exact propext ⟨fun h => ⟨h.measurable, h.locallyFinite, h.vague, h.l2⟩,
    fun h => ⟨h.measurable, h.locallyFinite, h.vague, h.l2⟩⟩

theorem isConstruction_eq : @D4Audit.IsConstruction = @_root_.D4.IsConstruction := by
  funext Ω _ P X F Xlim D v W
  refine propext
    ⟨fun h => ⟨h.scaleLimit, fun b hb => ?_, h.solves, h.unique, h.finite, h.limits⟩,
      fun h => ⟨h.scaleLimit, fun b hb => ?_, h.solves, h.unique, h.finite, h.limits⟩⟩
  · exact isBarrierMeasure_eq ▸ h.barrier b hb
  · exact isBarrierMeasure_eq.symm ▸ h.barrier b hb

/-! ### The convergence and the theorem -/

theorem convergesAt_eq : @D4Audit.ConvergesAt = @_root_.D4.ConvergesAt := by
  funext ν T s hs U hU
  unfold D4Audit.ConvergesAt _root_.D4.ConvergesAt
  simp only [← admissible_eq, ← isInput_eq, ← isConstruction_eq]
  kernel_rfl

/-- The statement of the audit is the statement of the library, in both directions. -/
theorem mainTheorem_iff : D4Audit.MainTheorem ↔ _root_.D4.MainTheorem := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← admissible_eq]
      exact h.admissible_exists
    · rw [← admissible_eq, ← isInput_eq]
      exact h.input_exists
    · rw [← admissible_eq, ← isInput_eq, ← isConstruction_eq]
      exact h.construction_exists
    · rw [← odometer_eq, ← massesLaw_eq]
      exact h.mean_integrable
    · intro ν hν T hT s hs U hU
      rw [← convergesAt_eq]
      exact h.converges ν hν T hT s hs U (isSmoothDomain_eq ▸ hU :)
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [admissible_eq]
      exact h.admissible_exists
    · rw [admissible_eq, isInput_eq]
      exact h.input_exists
    · rw [admissible_eq, isInput_eq, isConstruction_eq]
      exact h.construction_exists
    · rw [odometer_eq, massesLaw_eq]
      exact h.mean_integrable
    · intro ν hν T hT s hs U hU
      rw [convergesAt_eq]
      exact h.converges ν hν T hT s hs U (isSmoothDomain_eq ▸ hU :)

/-! ### The further conclusions: the definitions of the libraries and of the statements -/

kernel_eq latticePairing_eq
  D4Audit.Sandpile.Continuum.latticePairing
  _root_.Sandpile.Continuum.latticePairing
kernel_eq membraneCov4_eq
  D4Audit.Sandpile.Continuum.membraneCov4
  _root_.Sandpile.Continuum.membraneCov4
kernel_eq omegaRep_eq D4Audit.Sandpile.Continuum.omegaRep _root_.Sandpile.Continuum.omegaRep
kernel_eq isAveragingDensity_eq
  D4Audit.Sandpile.Continuum.IsAveragingDensity
  _root_.Sandpile.Continuum.IsAveragingDensity
kernel_eq meanIntro_eq D4Audit.MeanIntro _root_.D4.MeanIntro
kernel_eq meanIncrement_eq D4Audit.MeanIncrement _root_.D4.MeanIncrement
kernel_eq limitField_eq D4Audit.limitField _root_.D4.limitField
kernel_eq noiseSigma_eq D4Audit.noiseSigma _root_.D4.noiseSigma
kernel_eq cellSet_eq D4Audit.cellSet _root_.D4.cellSet
kernel_eq coupledMasses_eq D4Audit.coupledMasses _root_.D4.coupledMasses
kernel_eq centredOdometer_eq D4Audit.centredOdometer _root_.D4.centredOdometer
kernel_eq stepField_eq D4Audit.stepField _root_.D4.stepField
kernel_eq interpField_eq D4Audit.interpField _root_.D4.interpField
kernel_eq membraneField_eq D4Audit.membraneField _root_.D4.membraneField
kernel_eq isPotential_eq D4Audit.IsPotential _root_.D4.IsPotential

/-! ### The further conclusions: the structures and the statements -/

theorem isWhiteNoise_eq : @D4Audit.IsWhiteNoise = @_root_.D4.IsWhiteNoise := by
  funext Ω _ P Wn
  exact propext ⟨fun h => ⟨h.measurable, h.gaussian, h.centred, h.covariance⟩,
    fun h => ⟨h.measurable, h.gaussian, h.centred, h.covariance⟩⟩

theorem isNoise_eq : @D4Audit.IsNoise = @_root_.D4.IsNoise := by
  funext Ω _ P F Xlim Wn
  refine propext ⟨fun h => ⟨?_, h.laplacian⟩, fun h => ⟨?_, h.laplacian⟩⟩
  · exact isWhiteNoise_eq ▸ h.white
  · exact isWhiteNoise_eq.symm ▸ h.white

theorem forData_eq : @D4Audit.ForData = @_root_.D4.ForData := by
  funext Q
  unfold D4Audit.ForData _root_.D4.ForData
  simp only [← admissible_eq, ← isInput_eq, ← isConstruction_eq]

theorem noiseExists_eq : @D4Audit.NoiseExists = @_root_.D4.NoiseExists := by
  unfold D4Audit.NoiseExists _root_.D4.NoiseExists
  simp only [← forData_eq, ← isNoise_eq]

theorem noiseMeasurable_eq : @D4Audit.NoiseMeasurable = @_root_.D4.NoiseMeasurable := by
  unfold D4Audit.NoiseMeasurable _root_.D4.NoiseMeasurable
  simp only [← forData_eq, ← isNoise_eq]
  kernel_rfl

theorem coupledL2_eq : @D4Audit.CoupledL2 = @_root_.D4.CoupledL2 := by
  unfold D4Audit.CoupledL2 _root_.D4.CoupledL2
  simp only [← forData_eq, ← isNoise_eq]
  kernel_rfl

theorem nonGaussian_eq : @D4Audit.NonGaussian = @_root_.D4.NonGaussian := by
  unfold D4Audit.NonGaussian _root_.D4.NonGaussian
  simp only [← forData_eq]
  kernel_rfl

theorem corTimeAt_eq : @D4Audit.CorTimeAt = @_root_.D4.CorTimeAt := by
  funext ν s hs U hU
  unfold D4Audit.CorTimeAt _root_.D4.CorTimeAt
  simp only [← forData_eq, ← isNoise_eq]
  kernel_rfl

theorem corTime_eq : @D4Audit.CorTime = @_root_.D4.CorTime := by
  refine propext ⟨fun h ν hν s hs U hU => ?_, fun h ν hν s hs U hU => ?_⟩
  · rw [← corTimeAt_eq]
    exact h ν hν s hs U (isSmoothDomain_eq.symm ▸ hU :)
  · rw [corTimeAt_eq]
    exact h ν hν s hs U (isSmoothDomain_eq ▸ hU :)

theorem membraneIdentified_eq : @D4Audit.MembraneIdentified = @_root_.D4.MembraneIdentified := by
  unfold D4Audit.MembraneIdentified _root_.D4.MembraneIdentified
  simp only [← forData_eq, ← isNoise_eq]
  kernel_rfl

theorem sameG_eq : @D4Audit.SameG = @_root_.D4.SameG := by
  unfold D4Audit.SameG _root_.D4.SameG
  simp only [← forData_eq, ← isSmoothDomain_eq]
  kernel_rfl

theorem largeBound_eq : @D4Audit.LargeBound = @_root_.D4.LargeBound := by
  unfold D4Audit.LargeBound _root_.D4.LargeBound
  simp only [← isSmoothDomain_eq, ← admissible_eq, ← isInput_eq, ← isConstruction_eq]
  kernel_rfl

theorem largeDiagonalAt_eq : @D4Audit.LargeDiagonalAt = @_root_.D4.LargeDiagonalAt := by
  funext ν s hs U hU w
  unfold D4Audit.LargeDiagonalAt _root_.D4.LargeDiagonalAt
  simp only [← forData_eq]
  kernel_rfl

theorem largeDiagonal_eq : @D4Audit.LargeDiagonal = @_root_.D4.LargeDiagonal := by
  refine propext ⟨fun h ν hν s hs U hU w hw => ?_, fun h ν hν s hs U hU w hw => ?_⟩
  · rw [← largeDiagonalAt_eq]
    exact h ν hν s hs U (isSmoothDomain_eq.symm ▸ hU :) w hw
  · rw [largeDiagonalAt_eq]
    exact h ν hν s hs U (isSmoothDomain_eq ▸ hU :) w hw

/-- The further conclusions of the audit are those of the library, in both directions. -/
theorem furtherConclusions_iff :
    D4Audit.FurtherConclusions ↔ _root_.D4.FurtherConclusions := by
  refine ⟨fun h => ⟨meanIntro_eq.mp h.mean_intro,
      meanIncrement_eq.mp h.mean_increment,
      noiseExists_eq.mp h.noise_exists,
      noiseMeasurable_eq.mp h.noise_measurable,
      coupledL2_eq.mp h.coupled_l2,
      nonGaussian_eq.mp h.non_gaussian,
      corTime_eq.mp h.cor_time,
      membraneIdentified_eq.mp h.membrane_identified,
      sameG_eq.mp h.same_g,
      largeBound_eq.mp h.large_bound,
      largeDiagonal_eq.mp h.large_diagonal⟩,
    fun h => ⟨meanIntro_eq.mpr h.mean_intro,
      meanIncrement_eq.mpr h.mean_increment,
      noiseExists_eq.mpr h.noise_exists,
      noiseMeasurable_eq.mpr h.noise_measurable,
      coupledL2_eq.mpr h.coupled_l2,
      nonGaussian_eq.mpr h.non_gaussian,
      corTime_eq.mpr h.cor_time,
      membraneIdentified_eq.mpr h.membrane_identified,
      sameG_eq.mpr h.same_g,
      largeBound_eq.mpr h.large_bound,
      largeDiagonal_eq.mpr h.large_diagonal⟩⟩

/-! ### The third stage: the walk -/

kernel_eq instructionLaw_eq D4Audit.LatticeProb.instructionLaw _root_.LatticeProb.instructionLaw
kernel_eq localHeatKernel_eq
  D4Audit.LatticeProb.LocalCLT.heatKernel
  _root_.LatticeProb.LocalCLT.heatKernel
kernel_eq heatKernel_eq D4Audit.Sandpile.heatKernel _root_.Sandpile.heatKernel
kernel_eq green_eq D4Audit.Sandpile.green _root_.Sandpile.green
kernel_eq stepLaw_eq D4Audit.Sandpile.stepLaw _root_.Sandpile.stepLaw
kernel_eq walkPath_eq D4Audit.Sandpile.walkPath _root_.Sandpile.walkPath
kernel_eq walkLaw_eq D4Audit.Sandpile.walkLaw _root_.Sandpile.walkLaw
kernel_eq isWalkStopping_eq D4Audit.Sandpile.IsWalkStopping _root_.Sandpile.IsWalkStopping
kernel_eq stoppingSup_eq D4Audit.Sandpile.stoppingSup _root_.Sandpile.stoppingSup

/-! ### The third stage: the lattice kernels and the finite-set problem -/

kernel_eq z4_eq D4Audit.Z4 _root_.D4.Z4
kernel_eq toE_eq D4Audit.toE _root_.D4.toE
kernel_eq lam_eq D4Audit.lam _root_.D4.lam
kernel_eq theta_eq D4Audit.theta _root_.D4.theta
kernel_eq khat_eq D4Audit.Khat _root_.D4.Khat
kernel_eq torusBox_eq D4Audit.torusBox _root_.D4.torusBox
kernel_eq klat_eq D4Audit.Klat _root_.D4.Klat
kernel_eq vsc_eq D4Audit.Vsc _root_.D4.Vsc
kernel_eq tau_eq D4Audit.tau _root_.D4.tau
kernel_eq cstar_eq D4Audit.cstar _root_.D4.cstar
kernel_eq covH_eq D4Audit.covH _root_.D4.covH
kernel_eq covF_eq D4Audit.covF _root_.D4.covF
kernel_eq yn_eq D4Audit.YN _root_.D4.YN
kernel_eq sval_eq D4Audit.Sval _root_.D4.Sval
kernel_eq pk_eq D4Audit.pk _root_.D4.pk
kernel_eq greenM_eq D4Audit.greenM _root_.D4.greenM
kernel_eq greenOn_eq D4Audit.greenOn _root_.D4.greenOn
kernel_eq isCharge_eq D4Audit.IsCharge _root_.D4.IsCharge
kernel_eq charge_eq D4Audit.charge _root_.D4.charge
kernel_eq total_eq D4Audit.total _root_.D4.total
kernel_eq cube_eq D4Audit.cube _root_.D4.cube
kernel_eq rpay_eq D4Audit.Rpay _root_.D4.Rpay
kernel_eq jint_eq D4Audit.Jint _root_.D4.Jint
kernel_eq jml_eq D4Audit.JML _root_.D4.JML
kernel_eq shrink_eq D4Audit.shrink _root_.D4.shrink
kernel_eq greenSum_eq D4Audit.greenSum _root_.D4.greenSum

/-! ### The third stage: the structures -/

theorem isLatticeInput_eq : @D4Audit.IsLatticeInput = @_root_.D4.IsLatticeInput := by
  funext Ω _ χ N P h Fl
  exact propext
    ⟨fun h => ⟨h.measurable_h, h.measurable_F, h.continuous, h.clamp, h.gaussian, h.centred_h,
        h.centred_F, h.cov_h, h.cov_F, h.cov_hF, h.F_zero⟩,
      fun h => ⟨h.measurable_h, h.measurable_F, h.continuous, h.clamp, h.gaussian, h.centred_h,
        h.centred_F, h.cov_h, h.cov_F, h.cov_hF, h.F_zero⟩⟩

theorem isAgeFamily_eq : @D4Audit.IsAgeFamily = @_root_.D4.IsAgeFamily := by
  funext Ω _ χ P Ψ Fl
  unfold D4Audit.IsAgeFamily _root_.D4.IsAgeFamily
  simp only [← isLatticeInput_eq]
  kernel_rfl

theorem isCoeff_eq : @D4Audit.IsCoeff = @_root_.D4.IsCoeff := by
  funext χ J Jlim
  refine propext
    ⟨fun h => ⟨?_, h.continuous, h.monotone, h.zero, h.nonneg, h.double, h.lim_continuous,
        h.lim_monotone, h.lim_uniform⟩,
      fun h => ⟨?_, h.continuous, h.monotone, h.zero, h.nonneg, h.double, h.lim_continuous,
        h.lim_monotone, h.lim_uniform⟩⟩
  · simp only [← isAgeFamily_eq, ← jml_eq]
    exact h.limit
  · simp only [isAgeFamily_eq, jml_eq]
    exact h.limit

/-! ### The third stage: the statements -/

theorem latticeConstant_eq : @D4Audit.LatticeConstant = @_root_.D4.LatticeConstant := by
  unfold D4Audit.LatticeConstant _root_.D4.LatticeConstant
  simp only [← admissible_eq, ← isCoeff_eq, ← isInput_eq, ← isConstruction_eq]
  kernel_rfl

theorem meanShift_eq : @D4Audit.MeanShift = @_root_.D4.MeanShift := by
  unfold D4Audit.MeanShift _root_.D4.MeanShift
  simp only [← forData_eq]

theorem pointRepresentation_eq : @D4Audit.PointRepresentation = @_root_.D4.PointRepresentation := by
  unfold D4Audit.PointRepresentation _root_.D4.PointRepresentation
  simp only [← admissible_eq, ← isLatticeInput_eq]
  kernel_rfl

theorem smallTestVariance_eq : @D4Audit.SmallTestVariance = @_root_.D4.SmallTestVariance := by
  unfold D4Audit.SmallTestVariance _root_.D4.SmallTestVariance
  simp only [← admissible_eq, ← isInput_eq]
  kernel_rfl

theorem smallTests_eq : @D4Audit.SmallTests = @_root_.D4.SmallTests := by
  unfold D4Audit.SmallTests _root_.D4.SmallTests
  simp only [← forData_eq]
  kernel_rfl

theorem timeScaling_eq : @D4Audit.TimeScaling = @_root_.D4.TimeScaling := by
  unfold D4Audit.TimeScaling _root_.D4.TimeScaling
  simp only [← forData_eq]
  kernel_rfl

theorem largeTimeGaussian_eq : @D4Audit.LargeTimeGaussian = @_root_.D4.LargeTimeGaussian := by
  unfold D4Audit.LargeTimeGaussian _root_.D4.LargeTimeGaussian
  simp only [← forData_eq]
  kernel_rfl

kernel_eq pointGaussian_eq D4Audit.PointGaussian _root_.D4.PointGaussian
kernel_eq uniformMeanBounds_eq D4Audit.UniformMeanBounds _root_.D4.UniformMeanBounds
kernel_eq odometerLipschitz_eq D4Audit.OdometerLipschitz _root_.D4.OdometerLipschitz
kernel_eq exponentialMoment_eq D4Audit.ExponentialMoment _root_.D4.ExponentialMoment
kernel_eq gaussianTail_eq D4Audit.GaussianTail _root_.D4.GaussianTail
kernel_eq twoRegimeBound_eq D4Audit.TwoRegimeBound _root_.D4.TwoRegimeBound
kernel_eq ratioToOne_eq D4Audit.RatioToOne _root_.D4.RatioToOne

/-- The third stage of the audit is that of the library, in both directions. -/
theorem thirdStage_iff : D4Audit.ThirdStage ↔ _root_.D4.ThirdStage := by
  refine ⟨fun h => ⟨latticeConstant_eq.mp h.latticeConstant,
      meanShift_eq.mp h.meanShift,
      pointRepresentation_eq.mp h.pointRepresentation,
      pointGaussian_eq.mp h.pointGaussian,
      smallTestVariance_eq.mp h.smallTestVariance,
      smallTests_eq.mp h.smallTests,
      timeScaling_eq.mp h.timeScaling,
      largeTimeGaussian_eq.mp h.largeTimeGaussian,
      uniformMeanBounds_eq.mp h.uniformMeanBounds,
      odometerLipschitz_eq.mp h.odometerLipschitz,
      exponentialMoment_eq.mp h.exponentialMoment,
      gaussianTail_eq.mp h.gaussianTail,
      twoRegimeBound_eq.mp h.twoRegimeBound,
      ratioToOne_eq.mp h.ratioToOne⟩,
    fun h => ⟨latticeConstant_eq.mpr h.latticeConstant,
      meanShift_eq.mpr h.meanShift,
      pointRepresentation_eq.mpr h.pointRepresentation,
      pointGaussian_eq.mpr h.pointGaussian,
      smallTestVariance_eq.mpr h.smallTestVariance,
      smallTests_eq.mpr h.smallTests,
      timeScaling_eq.mpr h.timeScaling,
      largeTimeGaussian_eq.mpr h.largeTimeGaussian,
      uniformMeanBounds_eq.mpr h.uniformMeanBounds,
      odometerLipschitz_eq.mpr h.odometerLipschitz,
      exponentialMoment_eq.mpr h.exponentialMoment,
      gaussianTail_eq.mpr h.gaussianTail,
      twoRegimeBound_eq.mpr h.twoRegimeBound,
      ratioToOne_eq.mpr h.ratioToOne⟩⟩

end D4Audit.Bridge
