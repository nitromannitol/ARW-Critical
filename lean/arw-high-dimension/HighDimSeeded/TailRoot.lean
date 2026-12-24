/-
The reading of the walk and the tail laws follow from the pieces of `TailPieces`. Every piece is a
hypothesis here; nothing else is assumed.

Compiled as the module `HighDimSeeded.TailRoot`.
-/
import HighDimSeeded.TailPieces

set_option autoImplicit false

open MeasureTheory

namespace ArwHighDim.Seeded

/-- The pieces, one field each. -/
structure TailOpen : Prop where
  -- the weak stabilization
  leastW : LeastWStmt
  measW : MeasWStmt
  -- the reading of the walk
  adaptiveRead : AdaptiveReadStmt
  gapLaw : GapLawStmt
  walkMarkLaw : WalkMarkLawStmt
  walkMatch : WalkMatchStmt
  odoTree : OdoTreeStmt
  odoStack : OdoStackStmt
  walkRange : WalkRangeStmt
  measRK : MeasRKStmt
  measTree : MeasTreeStmt
  walkReadingAsm : WalkReadingAsmStmt
  walkTree : WalkTreeStmt
  -- states
  vstep : VStepStmt
  vlaw : VLawStmt
  initLaw : InitLawStmt
  stateTreeAsm : StateTreeAsmStmt
  treeChain : TreeChainPieceStmt
  stateRank : StateRankStmt
  -- the eigenvalue
  perronZero : PerronZeroStmt
  perronSolve : PerronSolveStmt
  perronUnique : PerronUniqueStmt
  perronAsm : PerronAsmStmt
  rhRoot : RhRootStmt
  -- the coupling
  pointBound : PointBoundStmt
  coupleDet : CoupleDetStmt
  cutCover : CutCoverStmt
  cutProb : CutProbStmt
  -- the projected equation
  gwFix : GWFixStmt
  gwMax : GWMaxStmt
  leftSolve : LeftSolveStmt
  critDies : CritDiesStmt
  quadId : QuadIdStmt
  projectedAsm : ProjectedAsmStmt
  -- the tails
  branchLaplace : BranchLaplaceStmt
  continuity : ContinuityStmt
  tailJ : TailJStmt
  tailR : TailRStmt

/-- What the pieces give, step by step. -/
structure TailChain : Prop where
  walkReading : WalkReadingStmt
  walkTree : WalkTreeGoal
  stateTree : StateTreeStmt
  treeChain : TreeChainStmt
  perron : PerronGoal
  rhRoot : RhRootGoal
  couple : CoupleGoal
  projected : ProjectedGoal
  branchLaplace : BranchLaplaceGoal
  tailJ : TailJGoal
  tail : TailStatement

theorem tail_chain (o : TailOpen) : TailChain := by
  have odoTree : OdoTreeGoal := o.odoTree o.walkMatch
  have odoStack : OdoStackGoal := o.odoStack o.leastW
  have walkJump : WalkJumpStmt := fun d seed κ ω' _ hinf =>
    (odoTree d seed κ ω').1.trans (odoStack d seed κ hinf).1.symm
  have walkReading : WalkReadingStmt :=
    o.walkReadingAsm (o.walkMarkLaw o.adaptiveRead o.gapLaw) o.adaptiveRead o.gapLaw walkJump
      (o.walkRange odoTree odoStack) (o.measRK o.measW) o.measTree
  have walkTree : WalkTreeGoal := o.walkTree walkReading
  have stateTree : StateTreeStmt := o.stateTreeAsm o.vstep o.vlaw o.initLaw
  have treeChain : TreeChainStmt := o.treeChain stateTree
  have perron : PerronGoal :=
    o.perronAsm o.perronZero o.perronSolve o.perronUnique o.stateRank
  have rhRoot : RhRootGoal := o.rhRoot perron treeChain o.stateRank
  have cut : CutProbGoal := o.cutProb o.pointBound o.cutCover
  have couple : CoupleGoal := by
    intro lam hlam k h hk h4 hh
    refine ⟨1, one_pos, (cut lam hlam k h hk h4 hh).mono fun d hd r _ seed => ?_⟩
    have : IsProbabilityMeasure (marksLaw d lam r 1) := by
      unfold marksLaw; infer_instance
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hd r seed)
    rintro ω ⟨v, hv, hr, hne⟩
    by_contra hbad
    obtain ⟨h1, h2⟩ := o.coupleDet d seed h _ ω hbad v hv hr
    rcases hne with hne | hne
    · exact hne h1
    · exact hne h2
  have critDies : CritDiesGoal := o.critDies stateTree o.stateRank
  have projected : ProjectedGoal :=
    o.projectedAsm o.perronZero o.gwFix o.gwMax o.leftSolve critDies o.quadId o.stateRank
      stateTree perron
  have branchLaplace : BranchLaplaceGoal :=
    o.branchLaplace projected perron rhRoot stateTree o.stateRank
  have tailJ : TailJGoal := o.tailJ branchLaplace couple o.continuity walkTree rhRoot
  have tail : TailStatement := o.tailR tailJ branchLaplace couple o.continuity walkTree rhRoot
  exact ⟨walkReading, walkTree, stateTree, treeChain, perron, rhRoot, couple, projected,
    branchLaplace, tailJ, tail⟩

/-- The reading of the walk and the tail laws, from the pieces. -/
theorem tail_of_pieces (o : TailOpen) : WalkReadingStmt ∧ TailStatement :=
  ⟨(tail_chain o).walkReading, (tail_chain o).tail⟩

#print axioms tail_of_pieces

end ArwHighDim.Seeded
