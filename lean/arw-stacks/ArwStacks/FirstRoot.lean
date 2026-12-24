/-
`FirstARW` and `FirstSSM` from the steps of `FirstCut.lean`.
-/
import ArwStacks.FirstCut
import ArwStacks.BitLawsStationary

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Fi

/-- `p:first` for one law of the bits. -/
theorem first_of {d : ℕ} [NeZero d] (hd : 1 ≤ d) (hGood : GoodScale) (ν : Bitlaw d) {C : ℝ}
    (hC : 0 < C) (hTest : TestFrom d C ν) (hInv : Inv d ν)
    (hProb : ∀ V, IsProbabilityMeasure (law d ν V))
    (hBM : BadMoved) (hScale : ScaleBound) (hNum : Numbers) (hLim : Limit) :
    FirstFrom d ν := by
  refine hLim d hd ν hProb fun b p hb hb1 hp hp1 r1 => ?_
  by_contra hcon
  have hbad : Bad d ν b p r1 := fun r hr c => not_lt.1 fun h => hcon ⟨r, hr, c, h⟩
  have hbadAll := hBM d ν hInv b p r1 hbad
  -- the accuracy of `e:two`
  obtain ⟨ε, hε0, hε1, hεb, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε ≤ b ∧ C * ε / b ≤ p / 4 := by
    have h1 : 0 < p * b / (4 * C) := by positivity
    refine ⟨min b (p * b / (4 * C)), lt_min hb h1, (min_le_left _ _).trans_lt hb1,
      min_le_left _ _, ?_⟩
    rw [div_le_iff₀ hb]
    calc C * min b (p * b / (4 * C)) ≤ C * (p * b / (4 * C)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = p / 4 * b := by field_simp
  obtain ⟨C4, hC4, hsc⟩ := hScale d hd
  obtain ⟨κ, hκ, hsum⟩ := hNum d hd C4 ε p hC4 hε0 hε1 hp
  have hτ : 0 < ε / (16 * ((2 : ℝ) ^ κ) ^ 2) := by positivity
  obtain ⟨J, N0, -, hgood⟩ := hGood d hd _ hτ
  obtain ⟨n0, hn0⟩ := hsc C ν hC hTest ε b p hε0 hε1 hεb hb1.le hp hp1 hεC r1 hbadAll κ hκ J
  obtain ⟨n, hnn0, hnN⟩ : ∃ n : ℕ, n0 ≤ n ∧ N0 ≤ 2 ^ n :=
    ⟨max n0 N0, le_max_left _ _, (le_max_right n0 N0).trans Nat.lt_two_pow_self.le⟩
  set F : ℕ → ℝ := fun j => 2 * Real.exp
    ((C4 * (1 + Real.log ((2 : ℝ) ^ κ / ε)) - p * ((2 : ℝ) ^ κ / 4) ^ d / 4)
      * ((2 : ℝ) ^ j) ^ d) with hF
  set S := (Finset.range J).filter (· ≤ n) with hS
  have hcover : (Set.univ : Set (cube d (2 ^ n) → Bool))
      ⊆ ⋃ j ∈ S, Good d n j (ε / (16 * ((2 : ℝ) ^ κ) ^ 2)) := by
    intro η _
    obtain ⟨j, hj, hjn, hη⟩ := hgood n hnN η
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hjn⟩) hη
  have := hProb (cube d (2 ^ n))
  have hlt : (1 : ℝ≥0∞) < 1 :=
    calc (1 : ℝ≥0∞) = law d ν (cube d (2 ^ n)) Set.univ := measure_univ.symm
      _ ≤ law d ν (cube d (2 ^ n))
            (⋃ j ∈ S, Good d n j (ε / (16 * ((2 : ℝ) ^ κ) ^ 2))) := measure_mono hcover
      _ ≤ ∑ j ∈ S, law d ν (cube d (2 ^ n))
            (Good d n j (ε / (16 * ((2 : ℝ) ^ κ) ^ 2))) := measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ S, ENNReal.ofReal (F j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨hjJ, hjn⟩ := Finset.mem_filter.1 hj
          exact hn0 n hnn0 j (Finset.mem_range.1 hjJ) hjn
      _ = ENNReal.ofReal (∑ j ∈ S, F j) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity).symm
      _ ≤ ENNReal.ofReal (∑ j ∈ Finset.range J, F j) :=
          ENNReal.ofReal_le_ofReal
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun j _ _ => by positivity)
      _ < 1 := ENNReal.ofReal_lt_one.2 (hsum J)
  exact lt_irrefl _ hlt

/-- `p:first` for activated random walk and the stochastic sandpile from the steps. -/
theorem First_of
    (hGood : GoodScale) (hARW : TestARW) (hSSM : TestSSM) (hNet : PotentialNet)
    (hRel : StatRelabel.{0, 0}) (hTr : GridTranslate)
    (pProb : StatProb) (pMoved : StatRelabel.{0, 0} → GridTranslate → LawMoved)
    (pBadMoved : BadMoved) (pCover : PolyCover) (pFit : SubFit) (pTiles : Tiles)
    (pClass : ClassBound)
    (pScale : PotentialNet → PolyCover → SubFit → Tiles → ClassBound → ScaleBound)
    (pNum : Numbers) (pMass : MassBounds) (pLim : MassBounds → Limit) :
    FirstARWAll ∧ FirstSSM := by
  have hScale := pScale hNet pCover pFit pTiles pClass
  have hLim := pLim pMass
  constructor
  · intro d _ hd lam hlam
    obtain ⟨C, hC, hT⟩ := hARW d hd
    refine first_of hd hGood _ hC (hT lam hlam) ((pMoved hRel hTr d).1 _) (fun V => ?_)
      pBadMoved hScale pNum hLim
    exact pProb d V _ ((BitLawsStationary_holds V).1 _)
  · intro d _ hd
    obtain ⟨C, hC, hT⟩ := hSSM d hd
    refine first_of hd hGood _ hC hT (pMoved hRel hTr d).2 (fun V => ?_) pBadMoved hScale pNum hLim
    exact pProb d V _ (BitLawsStationary_holds V).2

end Fi

end ArwStacks
