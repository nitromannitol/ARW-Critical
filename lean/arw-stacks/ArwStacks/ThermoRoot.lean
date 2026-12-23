/-
`ThermoARW` and `ThermoSSM` from the steps of `ThermoCut.lean`.
-/
import ArwStacks.ThermoCut

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Th

/-- The bound of every copy, from the bound on the cube at the origin. -/
lemma copy_le (hM : Moved) {d : ℕ} [NeZero d] {β : Option ℝ} {ρ t : ℝ} {R : ℕ} {q : ℝ≥0∞} (k : Site d)
    (h : law d β (cube d R) {η | t < |dev d (cube d R) ρ η|} ≤ q) :
    law d β (copy d R k) {η | t < |dev d (copy d R k) ρ η|} ≤ q := by
  obtain ⟨e, -, he⟩ := hM d β (cube d R) (fun i => ((R : ℤ) + 1) * k i + 1)
  unfold copy
  rw [he, Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
  refine le_of_eq_of_le (congrArg _ ?_) h
  ext η
  have hsum : ∑ x, bitReal (relabel e η x) = ∑ x, bitReal (η x) :=
    Equiv.sum_comp e.symm fun x => bitReal (η x)
  have hcard : (ArwDensity.shift d (fun i => ((R : ℤ) + 1) * k i + 1) (cube d R)).card
      = (cube d R).card := Finset.card_map _
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, dev, hsum, hcard]

lemma card_cube (d n : ℕ) : (cube d n).card = n ^ d := by
  simp [cube, Fintype.card_piFinset]

/-- `t:thermo` from the steps, for a law of the bits for which `p:test` holds. -/
theorem thermo_of (β : Option ℝ) (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (hTest : ∃ C : ℝ, 0 < C ∧ TestFrom d C fun _ => bits β)
    (hNet : PotentialNet) (hDet : Detect)
    (hRel : StatRelabel.{0, 0}) (hRes : GridRestrict) (hTr : GridTranslate)
    (hProd : StatProduct.{0, 0})
    (pMoved : StatRelabel.{0, 0} → GridTranslate → Moved)
    (pDelete : StatRelabel.{0, 0} → GridRestrict → Delete)
    (pRatio : GridRestrict → DetRatio)
    (pSep : StatRelabel.{0, 0} → GridRestrict → StatProduct.{0, 0} → Separated)
    (pGrid : GridFacts) (pBad : BadCubes) (pMany : Many) (pOne : Many → OneConfig)
    (pAmp : PotentialNet → Detect → Moved → OneConfig → Amplify)
    (pBound : Delete → DetRatio → Separated → GridFacts → BadCubes → GridBound)
    (pRate : Rate) : ThermoFrom d fun _ => bits β := by
  intro ρ hρ r hr hyp δ hδ
  have hMoved := pMoved hRel hTr
  have hAmp := pAmp hNet hDet hMoved (pOne pMany) d hd β hTest ρ hρ r hr hyp
  have hBound := pBound (pDelete hRel hRes) (pRatio hRes) (pSep hRel hRes hProd) pGrid pBad
  obtain ⟨t, ht0, ht1, htδ⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ≤ δ :=
    ⟨min δ (1 / 2), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      min_le_left _ _⟩
  obtain ⟨r2, hr2, hrate⟩ := pRate d hd t ht0 ht1
  obtain ⟨r', hr', hcube⟩ := hAmp (t / 2) (by linarith) (by linarith) r2
  obtain ⟨c, hc, n0, hn⟩ := hrate r' hr'
  refine ⟨c, hc, n0, fun n hnn => ?_⟩
  have hR : 1 ≤ r' ^ (d + 2) := Nat.one_le_pow _ _ (hr2.trans hr')
  obtain ⟨hB, hexp⟩ := hn n hnn
  have hcard := (pGrid d hd (r' ^ (d + 2)) n hR).2.2.2
  set R := r' ^ (d + 2) with hRdef
  set q := ENNReal.ofReal (Real.exp (-((r' ^ (d * (d + 1)) : ℕ) : ℝ))) with hqdef
  have hq : q ≤ 1 := by
    refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg _)))
  have hsmall : ((cube d n \ copies d R (n / (R + 1))).card : ℝ) ≤ t / 4 * (n : ℝ) ^ d :=
    le_trans (Nat.cast_le.2 hcard) hB
  have hb := hBound d hd β ρ hρ t ht0 ht1 R n hR hsmall q hq
    fun k _ => copy_le hMoved k hcube
  have h2d : (1 : ℝ≥0∞) ≤ 2 * (d : ℝ≥0∞) :=
    one_le_mul one_le_two (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)))
  have hsub : {η : cube d n → Bool | δ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ|}
      ⊆ {η | t < |dev d (cube d n) ρ η|} := by
    intro η hη
    have : dev d (cube d n) ρ η = (∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ := by
      simp only [dev, card_cube, Nat.cast_pow]
    rw [Set.mem_ofPred_eq, this]
    exact htδ.trans_lt hη
  refine (measure_mono hsub).trans (hb.trans (le_trans ?_ hexp))
  gcongr

/-- `t:thermo` for activated random walk from the steps. -/
theorem ThermoARW_of
    (hTest : TestARW) (hNet : PotentialNet) (hDet : Detect)
    (hRel : StatRelabel.{0, 0}) (hRes : GridRestrict) (hTr : GridTranslate)
    (hProd : StatProduct.{0, 0})
    (pMoved : StatRelabel.{0, 0} → GridTranslate → Moved)
    (pDelete : StatRelabel.{0, 0} → GridRestrict → Delete)
    (pRatio : GridRestrict → DetRatio)
    (pSep : StatRelabel.{0, 0} → GridRestrict → StatProduct.{0, 0} → Separated)
    (pGrid : GridFacts) (pBad : BadCubes) (pMany : Many) (pOne : Many → OneConfig)
    (pAmp : PotentialNet → Detect → Moved → OneConfig → Amplify)
    (pBound : Delete → DetRatio → Separated → GridFacts → BadCubes → GridBound)
    (pRate : Rate) : ThermoARW := by
  intro d _ hd lam hlam
  obtain ⟨C, hC, htest⟩ := hTest d hd
  exact thermo_of (some (lam / (1 + lam))) d hd ⟨C, hC, htest lam hlam⟩ hNet hDet hRel hRes hTr
    hProd pMoved pDelete pRatio pSep pGrid pBad pMany pOne pAmp pBound pRate

/-- `t:thermo` for the stochastic sandpile from the steps. -/
theorem ThermoSSM_of
    (hTest : TestSSM) (hNet : PotentialNet) (hDet : Detect)
    (hRel : StatRelabel.{0, 0}) (hRes : GridRestrict) (hTr : GridTranslate)
    (hProd : StatProduct.{0, 0})
    (pMoved : StatRelabel.{0, 0} → GridTranslate → Moved)
    (pDelete : StatRelabel.{0, 0} → GridRestrict → Delete)
    (pRatio : GridRestrict → DetRatio)
    (pSep : StatRelabel.{0, 0} → GridRestrict → StatProduct.{0, 0} → Separated)
    (pGrid : GridFacts) (pBad : BadCubes) (pMany : Many) (pOne : Many → OneConfig)
    (pAmp : PotentialNet → Detect → Moved → OneConfig → Amplify)
    (pBound : Delete → DetRatio → Separated → GridFacts → BadCubes → GridBound)
    (pRate : Rate) : ThermoSSM := by
  intro d _ hd
  exact thermo_of none d hd (hTest d hd) hNet hDet hRel hRes hTr hProd pMoved pDelete pRatio pSep
    pGrid pBad pMany pOne pAmp pBound pRate

end Th

end ArwStacks
