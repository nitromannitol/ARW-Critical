import StoredChips.Network
import ArwStacks.ThermoRoot
import StoredChips.ConcentrationSteps
import StoredChips.Claims.DeletionAndGridBound
import StoredChips.Claims.RestrictionAndIndependence
import ArwStacks.GridRestrict
import ArwStacks.ThermoGridFacts
import ArwStacks.ThermoRate
import ArwStacks.ThermoDetRatio
import ArwStacks.ThermoDetRatioLine
import ArwStacks.ThermoLineRows

/-
Taken from `lean/arw-stacks/ArwStacks/ThermoRoot.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
`ThermoARW` and `ThermoSSM` from the steps of `ThermoCut.lean`.
-/

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

open ArwStacks

namespace HeightStacks

namespace Th

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

/-- The bound of every copy, from the bound on the cube at the origin. -/
lemma copy_le {β : Measure (Seq Ht)} (hM : Moved β) {d : ℕ} [NeZero d] {ρ t : ℝ} {R : ℕ}
    {q : ℝ≥0∞} (k : Site d)
    (h : law d β (cube d R) {η | t < |dev d (cube d R) ρ η|} ≤ q) :
    law d β (copy d R k) {η | t < |dev d (copy d R k) ρ η|} ≤ q := by
  obtain ⟨e, -, he⟩ := hM d (cube d R) (fun i => ((R : ℤ) + 1) * k i + 1)
  have he' : law d β (ArwDensity.shift d (fun i => ((R : ℤ) + 1) * k i + 1) (cube d R))
      = Measure.map (relabel e) (law d β (cube d R)) := he
  unfold copy
  rw [he', Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
  refine le_of_eq_of_le (congrArg _ ?_) h
  ext η
  have hsum : ∑ x, bitReal (relabel e η x) = ∑ x, bitReal (η x) :=
    Equiv.sum_comp e.symm fun x => bitReal (η x)
  have hcard : (ArwDensity.shift d (fun i => ((R : ℤ) + 1) * k i + 1) (cube d R)).card
      = (cube d R).card := Finset.card_map _
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, dev, hsum, hcard]

/-- Concentration on all large cubes from the amplified bound on arbitrarily large ones. Dimension one
and higher dimensions differ in the bound for the ratio of the determinants and in the numbers. -/
theorem thermo_of {β : Measure (Seq Ht)} (hβ : SiteStationary β) (hB : 1 ≤ topHgt Ht) (d : ℕ)
    [NeZero d] (hd : 1 ≤ d) (hTest : ∃ C : ℝ, 0 < C ∧ TestFrom d C fun V => prodLaw β V)
    (hMoved : Moved β) (hAmpl : Amplify β) (hBound : GridBound) :
    ThermoFrom d fun V => prodLaw β V := by
  intro ρ hρ r hr hyp δ hδ
  have hAmp := hAmpl d hd hTest ρ hρ r hr hyp
  have hB0 : (0 : ℝ) < topHgt Ht := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ topHgt Ht := by exact_mod_cast hB
  obtain ⟨t, ht0, ht1, htδ⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ≤ δ :=
    ⟨min δ (1 / 2), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      min_le_left _ _⟩
  have hs0 : 0 < t / topHgt Ht := div_pos ht0 hB0
  have hs1 : t / topHgt Ht < 1 := (div_lt_one hB0).2 (ht1.trans_le hB1)
  have hs4 : t / topHgt Ht / 4 = t / (4 * topHgt Ht) := by rw [div_div, mul_comm]
  have hsub : ∀ n : ℕ, {η : cube d n → Ht | δ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ|}
      ⊆ {η | t < |dev d (cube d n) ρ η|} := by
    intro n η hη
    have : dev d (cube d n) ρ η = (∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ := by
      simp only [dev, ArwStacks.Th.card_cube, Nat.cast_pow]
    rw [Set.mem_ofPred_eq, this]
    exact htδ.trans_lt hη
  suffices H : ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      law d β (cube d n) {η | t < |dev d (cube d n) ρ η|}
        ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ d)) by
    obtain ⟨c, hc, n0, hn⟩ := H
    exact ⟨c, hc, n0, fun n hnn => (measure_mono (hsub n)).trans (hn n hnn)⟩
  have hq : ∀ N : ℕ, ENNReal.ofReal (Real.exp (-(N : ℝ))) ≤ 1 := fun N =>
    ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg _)))
  by_cases hd1 : d = 1
  · subst hd1
    obtain ⟨r2, hr2, hrate⟩ := ArwStacks.Th.RateLine_holds (t / topHgt Ht) hs0 hs1
    obtain ⟨r', hr', hcube⟩ := hAmp (t / 2) (by linarith) (by linarith) r2
    obtain ⟨c, hc, n0, hn⟩ := hrate r' hr'
    refine ⟨c, hc, n0, fun n hnn => ?_⟩
    have hr1 : 1 ≤ r' := hr2.trans hr'
    have hR : 1 ≤ bigSide 1 r' := hr1.trans (le_bigSide 1 hr1)
    obtain ⟨hBn, hexp⟩ := hn n hnn
    rw [hs4] at hBn hexp
    have hcard := (ArwStacks.Th.GridFactsAll_of 1 le_rfl (bigSide 1 r') n hR).2.2
    rw [Nat.sub_self, pow_zero, mul_one, one_mul] at hcard
    have hsmall : ((cube 1 n \ copies 1 (bigSide 1 r') (n / (bigSide 1 r' + 1))).card : ℝ)
        ≤ t / (4 * topHgt Ht) * (n : ℝ) ^ 1 := by
      rw [pow_one]
      exact le_trans (Nat.cast_le.2 hcard) hBn
    have hb := hBound Ht β hβ hB 1 ρ hρ t ht0 ht1 (bigSide 1 r') n hR hsmall _
      (ENNReal.ofReal_le_ofReal (ArwStacks.Th.DetRatioLine_holds (bigSide 1 r') n hR)) _
      (hq (manyCount 1 r'))
      fun k _ => copy_le hMoved k hcube
    rw [pow_one]
    refine hb.trans (le_trans (le_of_eq ?_) hexp)
    simp only [pow_one]
  have hd2 : 2 ≤ d := by omega
  obtain ⟨r2, hr2, hrate⟩ := ArwStacks.Th.Rate_of d hd2 (t / topHgt Ht) hs0 hs1
  obtain ⟨r', hr', hcube⟩ := hAmp (t / 2) (by linarith) (by linarith) r2
  rw [bigSide_of_two_le hd2, manyCount_of_two_le hd2] at hcube
  obtain ⟨c, hc, n0, hn⟩ := hrate r' hr'
  refine ⟨c, hc, n0, fun n hnn => ?_⟩
  have hR : 1 ≤ r' ^ (d + 2) := Nat.one_le_pow _ _ (hr2.trans hr')
  obtain ⟨hBn, hexp⟩ := hn n hnn
  rw [hs4] at hBn hexp
  have hfacts := ArwStacks.Th.GridFactsAll_of d hd (r' ^ (d + 2)) n hR
  have hcard := hfacts.2.2
  have hpeel := ArwStacks.Th.GridPeel_of d hd2 (r' ^ (d + 2)) n hR
  set R := r' ^ (d + 2) with hRdef
  set q := ENNReal.ofReal (Real.exp (-((r' ^ (d * (d + 1)) : ℕ) : ℝ))) with hqdef
  have hsmall : ((cube d n \ copies d R (n / (R + 1))).card : ℝ)
      ≤ t / (4 * topHgt Ht) * (n : ℝ) ^ d :=
    le_trans (Nat.cast_le.2 hcard) hBn
  have hQ : ENNReal.ofReal ((1 - walk d (copies d R (n / (R + 1)))).det / (1 - walk d (cube d n)).det)
      ≤ (2 * (d : ℝ≥0∞)) ^ (cube d n \ copies d R (n / (R + 1))).card := by
    refine (ENNReal.ofReal_le_ofReal
      (ArwStacks.Th.DetRatio_of ArwStacks.GridRestrict_holds d (cube d n)
        (copies d R (n / (R + 1))) (Finset.biUnion_subset.2 hfacts.1) hpeel)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast]
  have hb := hBound Ht β hβ hB d ρ hρ t ht0 ht1 R n hR hsmall _ hQ q (hq _)
    fun k _ => copy_le hMoved k hcube
  have h2d : (1 : ℝ≥0∞) ≤ 2 * (d : ℝ≥0∞) :=
    one_le_mul one_le_two (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)))
  refine hb.trans (le_trans ?_ hexp)
  gcongr
  exact hcard

end Th

end HeightStacks
