import D4.Statements
import D4Audit.Vocabulary.Setting

/-!
# The vocabulary of the audit is that of the library

For every definition that the statement of the main theorem uses, this file proves that
the copy in `D4Audit/Vocabulary` equals the definition of the library.  A structure and
its copy are two different types, so for those that are propositions the file proves
that the two predicates are equal.  The last theorem is
`D4Audit.MainTheorem ↔ D4.MainTheorem`.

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

end D4Audit.Bridge
