/-
Sections 3 and 4: what they hand to the later sections follows from the steps of
`FirstBound/Steps.lean`, the facts on least solutions (`LeastOnLine`) and the statements on the
shift of the two stacks.
-/

import PairedD1.FirstBound.Steps
import PairedD1.Common.ModelMeasure

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- A least solution for every source of the form `srcAt` is a least solution for every
source. -/
theorem solEnv_of_goodEnv {ω : LineEnv} (hω : GoodEnv ω) : SolEnv ω := by
  intro u m t
  let h : ℤ → ℤ := fun s =>
    if hs : (s - u - 1).toNat < m then t ⟨(s - u - 1).toNat, hs⟩ else 0
  have e : srcAt h u m 0 0 = t := by
    funext i
    have hlt : (u + 1 + (i.1 : ℤ) - u - 1).toNat < m := by have := i.2; omega
    have hi : (⟨(u + 1 + (i.1 : ℤ) - u - 1).toNat, hlt⟩ : Fin m) = i :=
      Fin.ext (show (u + 1 + (i.1 : ℤ) - u - 1).toNat = i.1 by omega)
    have key : h (u + 1 + i.1) = t i := by
      show dite _ _ _ = t i
      rw [dite_eq_left hlt, hi]
    simp [srcAt, key]
  have := hω.2.2 h u m 0 0
  rwa [e] at this

/-- What sections 3 and 4 hand to the rest of the proof. -/
def Row1Out (𝓜 : Set Model) : Prop :=
  (GoodAE 𝓜 ∧ MeasOut ∧ MonoInputs ∧ Restriction ∧ GlueLe ∧ Translate 𝓜 ∧ ZeroBound) ∧
  (TreeProb 𝓜 ∧ TreeSelected 𝓜 ∧ SamplerPi 𝓜 ∧ ZeroJoint 𝓜 ∧ WalkPreserve 𝓜 ∧ WalkAdd 𝓜 ∧ WalkChange 𝓜 ∧ WalkHoeffding 𝓜 ∧ WalkBernstein 𝓜) ∧
  (Coarse 𝓜 ∧ CoarseTree 𝓜 ∧ CoarseLeft 𝓜 ∧ NeedZeroBound 𝓜 ∧ NeedSourceChange 𝓜 ∧ NeedCoarse 𝓜) ∧
  (OneSide ∧ Uniform 𝓜 ∧ Boxes 𝓜 ∧ GlueLinear ∧ StrongMoment 𝓜 ∧ RevealVar ∧ StepRight ∧ StepLeft ∧
    VarBound 𝓜 ∧ FinalNorm 𝓜) ∧
  (ReturnIneq 𝓜 ∧ CountBound 𝓜)

theorem row1_root {𝓜 : Set Model} (least : LeastOnLine 𝓜) (shiftId : ShiftId) (shiftLaw : ShiftLaw 𝓜)
    (shiftTail : ShiftTail 𝓜)
    (pSolAE : P1_SolAE 𝓜) (pPinned : P1_Pinned 𝓜) (pMeas : P1_Meas) (pMono : P1_Mono 𝓜)
    (pRestr : P1_Restriction 𝓜) (pGlue : P1_Glue 𝓜) (pTrans : P1_Translate 𝓜) (pZero : P1_Zero 𝓜)
    (pTreeProb : P1_TreeProb 𝓜) (pSelected : P1_TreeSelected 𝓜)
    (pSampler : P1_Sampler 𝓜) (pJoint : P1_ZeroJoint 𝓜) (pWalkMaps : P1_WalkMaps 𝓜)
    (pWalkChange : P1_WalkChange 𝓜) (pMGF : P1_WalkMGF 𝓜) (pHoeff : P1_Hoeffding 𝓜)
    (pBern : P1_Bernstein 𝓜) (pCoarseTree : P1_CoarseTree 𝓜) (pCoarseLeft : P1_CoarseLeft 𝓜)
    (pCoarse : P1_Coarse 𝓜) (pSource : P1_SourceChange 𝓜)
    (pOneSide : P1_OneSide) (pMove : P1_MoveBox 𝓜) (pSmall : P1_SmallLengths 𝓜)
    (pAnchors : P1_Anchors 𝓜) (pDet : P1_DetStep) (pStep : P1_OriginStep 𝓜) (pUniform : P1_Uniform 𝓜)
    (pRecords : P1_Records 𝓜) (pLoc : P1_BoxesLocated 𝓜) (pSup : P1_BoxesSup 𝓜) (pLinear : P1_Linear) (pStrong : P1_Strong 𝓜)
    (pSand : P1_AvgSandwich 𝓜) (pAverage : P1_Average 𝓜)
    (pReveal : P1_Reveal) (pRight : P1_StepRight) (pLeft : P1_StepLeft) (pVarR : P1_VarRight 𝓜) (pVarL : P1_VarLeft 𝓜)
    (pVarS : P1_VarSmall 𝓜) (pNoRec : P1_NoRecord 𝓜)
    (pBack : P1_BackArrow 𝓜) (hEmpty : EmptyHalf 𝓜) (pCount : P1_Count 𝓜) : Row1Out 𝓜 := by
  -- the line
  have solAE := pSolAE least
  have pinned : PinnedAE 𝓜 := pPinned
  obtain ⟨meas, _⟩ := pMeas
  have mono := pMono least
  have restr' := pRestr least
  have glue := pGlue least
  have trans' : Translate 𝓜 := pTrans
  have zero := pZero least
  have goodAE : GoodAE 𝓜 := by
    intro lam hlam
    filter_upwards [pinned lam hlam, (solAE lam hlam).1] with ω h1 h2
    exact ⟨h1.1, h1.2, fun h u m a c => h2 u m _⟩
  have measOut : MeasOut := fun h u m a c => ⟨(meas h u m a c).1, (meas h u m a c).2.1⟩
  have monoIn : MonoInputs := fun ω hω => mono ω (solEnv_of_goodEnv hω)
  have restrOut : Restriction := fun ω hω => restr' ω (solEnv_of_goodEnv hω)
  have glueOut : GlueLe := fun ω hω => glue ω (solEnv_of_goodEnv hω)
  have zeroBound : ZeroBound := by
    intro ω hω u n
    obtain ⟨h1, h2, h3, h4⟩ := zero ω (solEnv_of_goodEnv hω) u n
    exact ⟨h1, by linarith, h2, by linarith, h4⟩
  -- the tree law and the walks
  have treeProb : TreeProb 𝓜 := pTreeProb
  have selected : TreeSelected 𝓜 := pSelected
  have sampler := pSampler least solAE selected
  obtain ⟨walkP, walkA⟩ := pWalkMaps least solAE
  have walkC := pWalkChange least solAE walkA
  have mgf := pMGF least solAE
  have joint := pJoint least solAE meas zero selected sampler mgf
  have hoeff := pHoeff walkP mgf
  have bern := pBern mgf
  have coarseTree := pCoarseTree solAE meas zero walkP walkA walkC hoeff bern
  obtain ⟨coarseLeft, needCoarse⟩ := pCoarseLeft treeProb coarseTree
  have coarse := pCoarse solAE meas zero walkP walkA walkC bern treeProb
  have source := pSource least solAE walkP walkA walkC hoeff
  have needZero : NeedZeroBound 𝓜 := by
    intro lam hlam n _
    filter_upwards [(solAE lam hlam).2 n] with ω hω
    obtain ⟨h1, h2, h3, _⟩ := zero ω hω 0 n
    exact ⟨h1, h2, h3⟩
  -- the induction about the origin
  have oneSide := pOneSide mono restr'
  have move := pMove solAE pinned meas zero trans' shiftId shiftLaw shiftTail
  have small := pSmall meas coarse
  have anchors := pAnchors solAE pinned meas zero shiftId shiftLaw shiftTail
  have det := pDet restr' mono oneSide
  have step := pStep solAE meas zero trans' move anchors det
  have uniform := pUniform small step move
  -- records and the norm
  have records := pRecords solAE meas zero
  have located := pLoc solAE meas zero trans' mono restr' uniform
  have sup := pSup solAE meas zero trans' uniform
  have boxes : Boxes 𝓜 := by
    intro lam hlam β hβ hβ1
    obtain ⟨C, hC, hloc⟩ := located lam hlam β hβ hβ1
    exact ⟨C, hC, hloc, sup lam hlam β hβ hβ1 C hC⟩
  have linear : GlueLinear := pLinear
  have strong := pStrong solAE meas zero trans' restr' boxes linear
  have sand := pSand solAE pinned zero oneSide shiftId shiftTail uniform located sup
  have average := pAverage solAE pinned meas zero shiftId shiftLaw uniform sand
  have reveal : RevealVar := pReveal
  have right := pRight mono restr' glue
  have left := pLeft mono restr' glue
  have varB : VarBound 𝓜 := by
    have hR := pVarR solAE pinned meas trans' restr' shiftId shiftLaw shiftTail reveal right
    have hL := pVarL solAE pinned meas trans' restr' shiftId shiftLaw shiftTail reveal left
    obtain ⟨C1, hC1, hR⟩ := hR
    obtain ⟨C2, _, hL⟩ := hL
    refine ⟨max C1 C2, lt_max_of_lt_left hC1, ?_⟩
    intro lam hlam h n K s hs0 hsK hs E hE W D t ht p r e h0 q M hq hM hbig hD hbad hfour
    have hX : ∀ i, 1 ≤ E i → 0 ≤ (n + 1 : ℝ) * Real.sqrt (30 * t * E i) + n * t := by
      intro i _
      have : (0 : ℝ) ≤ t := le_trans zero_le_one ht
      positivity
    have h1 := hR lam hlam h n K s hs0 hsK hs E hE W D t ht p r e h0 q M hq hM
      (fun i hi => le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hX i (hE i hi)))
        (hbig i hi)) hD hbad hfour
    have h2 := hL lam hlam h n K s hs0 hsK hs E hE W D t ht p r e h0 q M hq hM
      (fun i hi => le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hX i (hE i hi)))
        (hbig i hi)) hD hbad hfour
    refine le_trans (add_le_add h2 h1) (le_of_eq ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have varS := pVarS solAE meas zero uniform boxes varB
  have noRec := pNoRec solAE meas zero strong average varS
  have final : FinalNorm 𝓜 := by
    intro lam hlam β hβ hβ1
    by_contra hcon
    obtain ⟨A1, hA1⟩ := noRec lam hlam β hβ hβ1
    obtain ⟨A, hA, N, hN, hrec, heq⟩ := records lam hlam β hβ hβ1 hcon A1
    have := hA1 A hA N hN hrec
    rw [heq] at this
    exact lt_irrefl _ this
  -- the return and restriction
  have back := pBack least solAE pinned selected
  have empty := hEmpty
  have ret : ReturnIneq 𝓜 := by
    intro lam hlam n _ A
    have : IsProbabilityMeasure (lawLeft lam) := by unfold lawLeft; infer_instance
    let D : Set (Fin n → Bool) := {x | ∃ i : Fin n, x i = true ∧ n ≤ 2 * (i.1 + 1)}
    have h1 : piFin lam n A
        ≤ (lawTree lam n).real {ω | termBits ω n ∈ A ∩ D} + piFin lam n Dᶜ := by
      rw [sampler lam hlam n (A ∩ D)]
      classical
      unfold piFin
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      have hw : 0 ≤ lineStat lam n y := measureReal_nonneg
      by_cases hA : (fun i => y (segSite n i)) ∈ A
      · by_cases hD : (fun i => y (segSite n i)) ∈ D
        · simp [hA, hD]
        · simp [hA, hD]
      · by_cases hD : (fun i => y (segSite n i)) ∈ D
        · simp [hA, hD]
        · simp [hA, hD, hw]
    have h2 : (lawTree lam n).real {ω | termBits ω n ∈ A ∩ D}
        ≤ 2 * (lawLeft lam).real {ω | termBits ω n ∈ A ∩ D} :=
      back lam hlam n (A ∩ D) fun x hx => hx.2
    have h3 : (lawLeft lam).real {ω | termBits ω n ∈ A ∩ D}
        ≤ (lawLeft lam).real {ω | termBits ω n ∈ A} :=
      measureReal_mono fun ω hω => hω.1
    have h4 : piFin lam n Dᶜ ≤ (lam.bits.real {s | s 0 = false}) ^ (n / 2) := by
      have : Dᶜ = {x : Fin n → Bool | ∀ i : Fin n, n ≤ 2 * (i.1 + 1) → x i = false} := by
        ext x
        simp only [D, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and]
        constructor
        · intro h i hi
          cases hx : x i
          · rfl
          · exact absurd hi (h i hx)
        · intro h i hx hi
          rw [h i hi] at hx
          exact Bool.false_ne_true hx
      rw [this]
      exact empty lam hlam n
    linarith
  have count := pCount solAE pinned meas zero sampler ret final
  exact ⟨⟨goodAE, measOut, monoIn, restrOut, glueOut, trans', zeroBound⟩,
    ⟨treeProb, selected, sampler, joint, walkP, walkA, walkC, hoeff, bern⟩,
    ⟨coarse, coarseTree, coarseLeft, needZero, source, needCoarse⟩,
    ⟨oneSide, uniform, boxes, linear, strong, reveal, right, left, varB, final⟩,
    ⟨ret, count⟩⟩

end ArwHyper
