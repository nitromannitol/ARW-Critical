/-
Lower half of the seeded theorem, every order: the statements
of `HighDimSeeded.Lower.Statements` follow from the
pieces. Every piece is a hypothesis of this file, which composes them; they are proved in
`Cuts/` and `Proofs/` and filled in by `LowerClosed`.

Module `HighDimSeeded.Lower.Root`.
-/
import HighDimSeeded.Lower.Pieces3

open ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower

/-- The pieces of the lower half. The first group gives `JointPiece`, the second the lower
bound, the third the consequences. -/
structure LowerOpen : Prop where
  -- weak stabilization on the torus
  leastW : LeastWStmt
  measW : MeasWStmt
  stabEx : StabExistsStmt
  least : LeastPiece
  meas : MeasPiece
  abel : AbelStmt
  fresh : FreshStmt
  -- used by several rows
  heldRead : LowerCut.HeldReadStmt
  unread : LowerCut.UnreadStmt
  -- signed first release
  stay : StayStmt
  holdLate : HoldLateStmt
  treeRead : TreeReadStmt
  hitMono : HitMonoStmt
  redirectTree : RedirectTreePiece
  redirect : RedirectPiece
  signFrom : SignFromPiece
  -- release expansion
  sHeld : SHeldStmt
  shell : ShellStmt
  zbar : ZbarStmt
  r1Exact : R1ExactPiece
  interp1 : Interp1Piece
  interp2 : Interp2Piece
  conv : ConvStmt
  rules : RulesPiece
  treeStep : TreeStepStmt
  expand : ExpandPiece
  -- coefficients
  symInv : SymInvStmt
  poly : PolyStmt
  patFin : PatFinStmt
  patCount : PatCountStmt
  adj : AdjStmt
  path : PathStmt
  kern : KernPiece
  pat : PatPiece
  -- deferred arrivals and local mean
  explo : ExploStmt
  exploMeas : ExploMeasStmt
  propag : PropagPiece
  ancestor : AncestorStmt
  defer : DeferStmt
  singleFar : SingleFarStmt
  distant : DistantPiece
  split : SplitPiece
  rank : StateRankStmt
  poisson : PoissonPiece
  localMean : LocalPiece
  sandwich : SandwichPiece
  wBound : WBoundStmt
  -- calibration and passage to `ℤ^d`
  conserve : ConserveStmt
  walkReading : WalkReadingStmt
  limit : LimitPiece
  extrap : ExtrapStmt
  calib : CalibPiece
  torusSus : TorusSusPiece
  box : BoxStmt
  exhaust : ExhaustStmt
  measRA : MeasRAStmt
  sus : SusPiece
  -- consequences
  seed : SeedStmt
  thetaMono : ThetaMonoStmt
  lowerBound : LowerBoundPiece
  expansion : ExpansionPiece
  gap : GapPiece
  near : NearPiece

namespace LowerOpen

variable (O : LowerOpen)

include O

theorem jointPiece : JointPiece := by
  have hleast := O.least O.leastW O.stabEx
  have hmeas := O.meas O.measW O.leastW hleast
  have htree := O.redirectTree O.hitMono
  have hred := O.redirect htree O.treeRead hleast O.abel O.fresh hmeas
  have hsign : SignPiece := O.signFrom O.stay O.holdLate hred hmeas
  have hr1 := O.r1Exact O.abel hmeas O.unread
  have hi1 := O.interp1 hleast hmeas O.fresh O.unread
  have hi2 := O.interp2 hleast hmeas O.fresh O.unread
  have hrules := O.rules O.abel O.fresh hmeas O.sHeld hr1 hi1 hi2 O.conv
  have hexp := O.expand O.abel hmeas hrules hsign hr1 hi1 O.treeStep O.sHeld O.shell
  have hkern := O.kern O.adj O.path O.treeStep O.symInv
  have hpat := O.pat O.symInv O.poly O.patFin O.patCount hkern
  intro lam hlam q hq
  obtain ⟨A₀, Ps, L₀, h⟩ := hpat lam hlam q hq
  refine ⟨A₀, Ps, L₀, fun p₀ hp₀ => ?_⟩
  obtain ⟨_, _, d₁, h₁⟩ := h p₀ hp₀
  obtain ⟨C₂, c, hC₂, hc, d₂, h₂⟩ := hexp lam hlam q hq p₀ hp₀
  obtain ⟨C₁, hC₁, d₃, h₃⟩ := h p₀ hp₀
  refine ⟨max C₁ C₂, c, lt_of_lt_of_le hC₁ (le_max_left _ _), hc, max d₂ (max d₃ 1), fun d hd => ?_⟩
  obtain ⟨n₂, hn₂⟩ := h₂ d (le_trans (le_max_left _ _) hd)
  obtain ⟨n₃, hn₃⟩ := h₃ d (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd)
  refine ⟨max n₂ n₃, fun n hn z p hz hp α => ?_⟩
  have e := hn₂ n (le_trans (le_max_left _ _) hn) z p hz hp α
  have k := hn₃ n (le_trans (le_max_right _ _) hn) z p hz hp
  dsimp only at e k ⊢
  rw [k.1 α] at e
  have hτ : (0 : ℝ) ≤ tauOf d := by
    unfold tauOf
    positivity
  have hT : 0 ≤ Tsum (d := d) (n := n) lam (sOf lam + z * tauOf d) p α := by
    unfold Tsum Qf Lf
    refine Finset.sum_nonneg fun v _ => MeasureTheory.integral_nonneg fun κ => ?_
    simp only [Finset.prod_empty, mul_one]
    exact Finset.prod_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hZ : 0 ≤ Zbar (d := d) (n := n) lam (sOf lam + z * tauOf d) p α (2 * q) :=
    Finset.sum_nonneg fun j _ => MeasureTheory.measureReal_nonneg
  have hmono : C₂ * tauOf d ^ q * Tsum lam (sOf lam + z * tauOf d) p α
      ≤ max C₁ C₂ * tauOf d ^ q * Tsum lam (sOf lam + z * tauOf d) p α :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hτ q)) hT
  refine ⟨?_, ?_, fun v w hvw => ?_⟩
  · exact le_trans (by linarith) e.1
  · exact le_trans e.2 (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hZ) hmono)
  · refine le_trans (k.2 v w hvw) ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hτ 3))
      (Finset.sum_nonneg fun ℓ _ => ?_)
    have hP : ∀ m : ℕ, ∀ a b : Torus d n, 0 ≤ (walkT d n ^ m) a b := by
      intro m
      induction m with
      | zero =>
        intro a b
        rw [pow_zero, Matrix.one_apply]
        split <;> norm_num
      | succ m ih =>
        intro a b
        rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) ?_
        unfold walkT
        positivity
    exact hP ℓ v w

theorem susceptibility (hmod : ModelRationalStatement) (hrh : RhExpansionStatement)
    (hfull : FullHistoryStatement) : SusceptibilityStatement := by
  have hprop := O.propag O.explo O.exploMeas
  have hdist := O.distant hprop O.ancestor O.defer O.exploMeas
  have hsplit := O.split O.explo O.exploMeas
  have hloc := O.localMean O.explo O.exploMeas O.rank (O.poisson O.rank)
  have hsand := O.sandwich O.jointPiece hdist hsplit hloc
  have hlim := O.limit O.walkReading
  have hcal := O.calib O.conserve hlim O.zbar O.singleFar O.extrap hmod hfull
  have htorus := O.torusSus hsand hcal O.conserve O.wBound hmod hrh
  exact O.sus htorus O.box O.exhaust O.measRA

theorem lowerStatement (hmod : ModelRationalStatement) (hrh : RhExpansionStatement)
    (hfull : FullHistoryStatement) (hsurv : SurvivalStatement) : LowerStatement := by
  have hs := O.susceptibility hmod hrh hfull
  exact ⟨hs, O.lowerBound hs O.seed O.thetaMono hrh hsurv⟩

theorem seededStatement (hmod : ModelRationalStatement) (hrh : RhExpansionStatement)
    (hfull : FullHistoryStatement) (hsurv : SurvivalStatement) (htail : TailStatement)
    (hup : UpperBoundStatement) (hdriven : ArwSecondOrderStatement) : SeededStatement := by
  have hlb := (O.lowerStatement hmod hrh hfull hsurv).2
  obtain ⟨hloc, hexp, hsec⟩ := O.expansion hlb hup hrh
  obtain ⟨h1, h2, h3, h4⟩ := O.near hloc hsurv htail O.thetaMono
  exact ⟨hloc, hexp, h1, h2, h3, h4, hsec, O.gap hsec hdriven⟩

end LowerOpen

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.LowerOpen.seededStatement
#print axioms ArwHighDim.Seeded.Lower.LowerOpen.lowerStatement
