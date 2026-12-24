/-
Activated random walk in dimension one, the driven odometer: the final theorem from named statements.

The statements are the fields of four structures and are hypotheses of `mainTheorem_of`; this file
proves that they are enough. The only input is `ArwHyper.Fluctuations`.

Proved here: the mean from facts F0 and F4; the `L^p` bounds of `t:rem` from fact F8; that the
exponent of the input exists; and the order in which the statements are used.
-/
import ArwInterface.Statements
import ArwInterface.ConsPieces
import ArwInterface.VarModel
import ArwInterface.SpatialModel

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ArwInterface

/-! ### The statement -/

/-- The limit of the whole profile for the model (`t:main`). -/
def ProfileStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ h : ∀ n, IsProbabilityMeasure (sampleLaw lam n),
    haveI := h
    SpatialLimit (sampleLaw lam) (fun n ω i => (modelU n i ω : ℝ))

/-- The final theorem: the scalar statements, the limit of the profile, and the existence of the
exponent in the statements which take one. -/
def mainTheorem : Prop :=
  MeanStatement ∧ VarStatement ∧ CLTStatement ∧ FixedSiteStatement ∧ RemStatement ∧
    ProfileStatement ∧
    (ArwHyper.Fluctuations → ∀ lam : ℝ, 0 < lam → ∃ β : ℝ, Exponent lam β)

/-! ### The kernels of the two files -/

theorem meanOdo_eq : meanOdo = m := rfl

theorem sinkDist_eq : sinkDist = s := rfl

theorem greenK_eq : greenK = G := rfl

theorem signCoef_eq : signCoef = a := by
  funext n i j
  unfold signCoef a
  split_ifs <;> ring

/-! ### The statements -/

/-- The statements which give the facts F0 to F5 and F8 about the model. -/
structure ConsRows : Prop where
  infiniteJumps : InfiniteJumps
  usedSigns : UsedSigns
  walkDom : WalkDom
  walkLaw : WalkLaw
  visitMoments : VisitMoments
  freshSigns : FreshSigns
  freshMoments : FreshMoments
  uncurryLaw : UncurryLaw
  signMean : SignMean
  readOrder : ReadOrder
  terminates : TerminatesPiece
  basic : BasicPiece
  balance1 : Balance1Piece
  balance : BalancePiece
  lawStates : LawStatesPiece
  momentsU : MomentsUPiece
  centered : CenteredPiece
  signMoments : SignMomentsPiece
  huTail : HuTail
  lp : LpPiece

/-- The statements on the variances, the facts F6 and F7, and the scalar limit. -/
structure VarRows : Prop where
  varSums : VarSums
  varBounds : VarBounds
  inputVar : InputVar
  boundedCLT : BoundedCLT
  slutsky : SlutskyAcross
  exactVar : ExactVar
  varAsymp : VarAsymp
  signReplace : SignReplace
  signReplaceSmall : SignReplaceSmall
  signsIndep : SignsIndep
  scalarCLT : ScalarCLT

/-- The statements on the spatial limit which speak of a process. -/
structure SpatialRows : Prop where
  closed : LittleHolderClosed
  compact : HolderCompact
  snIncrement : SnIncrement
  bnIncrement : BnIncrement
  nodeReplacement : NodeReplacement
  fddLimit : FddLimit
  lawFromTightAndFdd : LawFromTightAndFdd
  nodeIdentities : NodeIdentities
  errorsVanish : ErrorsVanish
  inputIntegral : InputIntegral
  assembly : SpatialAssembly

/-- The statements about the limit object and the space, which speak of no model. -/
structure LimitRows : Prop where
  driver : DriverExists
  interpHolder : InterpLittleHolder
  closure : LittleHolderIsClosure
  variance : LimitVariance
  rough : LimitRough

/-! ### These statements are enough -/

theorem exponent_exists (input : ArwHyper.Fluctuations) (lam : ℝ) (hlam : 0 < lam) :
    ∃ β : ℝ, Exponent lam β := by
  obtain ⟨β, c, C, h⟩ := input lam hlam
  exact ⟨β, c, C, h⟩

theorem mean_of (facts : ModelFacts) : MeanStatement := by
  intro lam hlam n i hi
  obtain ⟨-, h⟩ := facts
  obtain ⟨hbasic, -, -, -, hc, -⟩ := h lam hlam
  by_cases hmem : i ∈ Finset.Icc 1 n
  · obtain ⟨h1, h2, -⟩ := (hc n).1 i hmem
    exact ⟨h1, h2⟩
  · have hzero : (fun ω => (modelU n i ω : ℝ)) =ᵐ[sampleLaw lam n] 0 := by
      filter_upwards [(hbasic n).2.2.2] with ω hω
      have h0 : modelU n i ω = 0 := (hω.1 i hmem).1
      simp [h0]
    have hm : m n i = 0 := by
      rw [Finset.mem_Icc] at hmem
      obtain h0 | h1 : i = 0 ∨ i = n + 1 := by omega
      · simp [m, h0]
      · simp [m, h1]
    exact ⟨(integrable_zero _ _ _).congr hzero.symm, by rw [integral_congr_ae hzero, hm]; simp⟩

theorem rem_of (facts : ModelFacts) (lp : LpBoundsOfFacts) : RemStatement := by
  intro lam β hlam hβ p hp
  obtain ⟨-, h⟩ := facts
  obtain ⟨hbasic, hbal, hlaw, -⟩ := h lam hlam
  obtain ⟨C, hC⟩ := lp lam β hlam hβ (modelProcess lam) hbasic hbal hlaw p hp
  exact ⟨C, fun n => ⟨(hC n).1, (hC n).2.2⟩⟩

/-- The facts F0 to F7 from these statements. -/
theorem modelFacts_of (cons : ConsRows) (var : VarRows) : ModelFacts := by
  have hT : Terminates := cons.terminates cons.infiniteJumps cons.walkDom cons.walkLaw
  have h0 : ∀ lam : ℝ, 0 < lam → Basic (modelProcess lam) :=
    cons.basic cons.infiniteJumps hT
  refine modelFacts_of_pieces cons.infiniteJumps cons.usedSigns cons.walkDom cons.walkLaw
    cons.visitMoments cons.freshSigns cons.freshMoments cons.uncurryLaw cons.signMean
    cons.readOrder cons.terminates cons.basic cons.balance1 cons.balance cons.lawStates
    cons.momentsU cons.centered cons.signMoments
    (fun lam hlam => var.signsIndep lam hlam (h0 lam hlam))
    (fun lam hlam => var.signReplace cons.freshSigns cons.uncurryLaw cons.signMean cons.readOrder
      lam hlam (h0 lam hlam) fun n j hj => ?_)
  have h3 := cons.momentsU cons.infiniteJumps cons.walkDom cons.walkLaw cons.visitMoments lam
    hlam (h0 lam hlam)
  obtain ⟨C, hC⟩ := h3 1 le_rfl
  have h1 := (hC n j hj).1
  rw [ENNReal.ofReal_one] at h1
  exact memLp_one_iff_integrable.1 h1

/-- The final theorem from these statements. -/
theorem mainTheorem_of (input : ArwHyper.Fluctuations) (cons : ConsRows) (var : VarRows)
    (spatial : SpatialRows) (limit : LimitRows) : mainTheorem := by
  have facts : ModelFacts := modelFacts_of cons var
  have lp : LpBoundsOfFacts := lpBounds_of_pieces cons.huTail cons.lp
  -- the statements on variances, for the model at a given exponent
  have main : ∀ lam β : ℝ, 0 < lam → Exponent lam β →
      VarError (modelProcess lam) β ∧ FixedSite (modelProcess lam) ∧
        ScalarLimit (modelProcess lam) ∧
        ∀ h : ∀ n, IsProbabilityMeasure (sampleLaw lam n),
          haveI := h
          ConvUniform (sampleLaw lam) (modelProcess lam).uR ∧
            ConvHolder (sampleLaw lam) (modelProcess lam).uR := by
    intro lam β hlam hβ
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := facts.2 lam hlam
    have hβ0 : 0 < β := by
      obtain ⟨c, C, h, -⟩ := hβ
      exact h
    have hβ1 : β < 1 / 2 := by
      obtain ⟨c, C, -, h, -⟩ := hβ
      exact h
    have hlp : LpBounds (modelProcess lam) β := lp lam β hlam hβ _ h0 h1 h2
    have exact_ := var.exactVar var.varSums var.inputVar _ h0 h4 h5 h6
    obtain ⟨herr, hdev, hfix⟩ := var.varAsymp var.varBounds _ β hβ0 hβ1 h0 h4 hlp exact_
    have hclose := var.signReplaceSmall _ h7 hdev
    refine ⟨herr, hfix, var.scalarCLT var.varSums var.varBounds var.inputVar var.boundedCLT
      var.slutsky _ β hβ0 hβ1 h0 h4 h6 hlp herr hclose, fun h => ?_⟩
    have : ∀ n, IsProbabilityMeasure ((modelProcess lam).P n) := h
    exact conv_of_rows var.boundedCLT var.slutsky spatial.closed spatial.compact
      spatial.snIncrement spatial.bnIncrement spatial.nodeReplacement spatial.fddLimit
      spatial.lawFromTightAndFdd spatial.nodeIdentities spatial.errorsVanish
      spatial.inputIntegral spatial.assembly (modelProcess lam) β hβ0 hβ1 h0 h5 h6 h7 hdev hlp
  refine ⟨mean_of facts, fun lam β hlam hβ => (main lam β hlam hβ).1, ?_, ?_, rem_of facts lp,
    ?_, fun h lam hlam => exponent_exists h lam hlam⟩
  · intro lam hlam i hi
    obtain ⟨β, hβ⟩ := exponent_exists input lam hlam
    exact (main lam β hlam hβ).2.2.1 i hi
  · intro lam hlam i hi
    obtain ⟨β, hβ⟩ := exponent_exists input lam hlam
    exact (main lam β hlam hβ).2.1 i hi
  · intro lam hlam
    obtain ⟨β, hβ⟩ := exponent_exists input lam hlam
    have hP : ∀ n, IsProbabilityMeasure (sampleLaw lam n) := fun n =>
      (((facts.2 lam hlam).1) n).1
    have h := (main lam β hlam hβ).2.2.2 hP
    exact ⟨hP, limit.driver, limit.interpHolder, limit.closure, h.1, h.2, limit.variance,
      limit.rough⟩

end ArwInterface
