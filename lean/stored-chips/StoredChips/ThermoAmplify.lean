import StoredChips.Network
import ArwStacks.ThermoAmplify
import StoredChips.ConcentrationSteps

/-
Taken from `lean/arw-stacks/ArwStacks/ThermoAmplify.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
Step 2 of `t:thermo` (l.633-642): the union over the net.  Arbitrarily large sides `r` for which
the density on the cube of side `bigSide d r` deviates with probability at most
`exp (-manyCount d r)`.
-/

open MeasureTheory Filter
open ArwMonotonicity ArwDensity
open scoped Matrix ENNReal Topology Classical

open ArwStacks

namespace HeightStacks

namespace Th

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

namespace AmpAux

open ArwStacks.Th.AmpAux

variable {d : ℕ}

/-- `p_r` on a translate is at most the probability on the cube at the origin. -/
lemma moved_le [NeZero d] {β : Measure (Seq Ht)} (hMov : Moved β) (ρ c : ℝ) (hc : 0 < c)
    (r : ℕ) (z : Site d) :
    law d β (ArwDensity.shift d z (cube d r))
        {ζ | c / 4 ≤ dAbs r (ArwDensity.shift d z (cube d r)) (fun x => bitReal (ζ x) - ρ)}
      ≤ law d β (cube d r) {ζ | c / 8 < meanPot d r ρ ζ} := by
  obtain ⟨e, he, hlaw⟩ := hMov d (cube d r) z
  have hlaw' : law d β (ArwDensity.shift d z (cube d r))
      = Measure.map (relabel e) (law d β (cube d r)) := hlaw
  rw [hlaw', Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
  refine measure_mono fun ζ hζ => ?_
  have h : dAbs r (ArwDensity.shift d z (cube d r)) (fun x => bitReal (relabel e ζ x) - ρ)
      = meanPot d r ρ ζ := by
    unfold dAbs meanPot
    congr 1
    refine Fintype.sum_equiv e.symm _ _ fun x => ?_
    rw [pot_moved e he]
    have hfun : (fun x => bitReal (relabel e ζ x) - ρ) ∘ e = fun y => bitReal (ζ y) - ρ := by
      funext y
      simp [relabel]
    rw [hfun]
  rw [Set.mem_preimage, Set.mem_ofPred_eq, h] at hζ
  rw [Set.mem_ofPred_eq]
  linarith

end AmpAux

open AmpAux ArwStacks.Th.AmpAux in
/-- `Amplify` from the net, the detection and `OneConfig`. -/
theorem Amplify_of {β : Measure (Seq Ht)} (hB : 1 ≤ topHgt Ht) (hNet : PotentialNet Ht)
    (hDet : Detect) (hMov : Moved β) (hOne : OneConfig β) : Amplify β := by
  intro d _ hd hTest ρ hρ r hr hmean δ hδ hδ1 r2
  have hB0 : (0 : ℝ) < topHgt Ht := by exact_mod_cast hB
  obtain ⟨C, hC, htest⟩ := hTest
  obtain ⟨c, hc, r1, Hdet⟩ := detectAt_of hDet hd hB0 (half_pos hδ)
  set ε : ℝ := min (min (c / 4) (c / (4 * C))) (1 / 2) with hεdef
  have hε : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h2ε : 2 * ε ≤ c / 2 := by
    have : ε ≤ c / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hCε : C * ε ≤ c / 4 := by
    have h : ε ≤ c / (4 * C) := (min_le_left _ _).trans (min_le_right _ _)
    refine (mul_le_mul_of_nonneg_left h hC.le).trans_eq ?_
    field_simp
  obtain ⟨Cn, hCn, rn, -, Hnet⟩ := hNet d hd ε hε
  have H := fun (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) =>
    hOne d hd C hC htest ρ hρ δ c ε σ hδ hc hε hε1 h2ε hCε hσ
  obtain ⟨δ1, hδ1t, r01, H1⟩ := H 1 (Or.inl rfl)
  obtain ⟨δ2, hδ2t, r02, H2⟩ := H (-1) (Or.inr rfl)
  set q : ℝ := Real.exp (-2 * (Cn + 1 + Real.log 4) / (δ / topHgt Ht)) with hqdef
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : ENNReal.ofReal q ≤ 1 := by
    refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_
      (div_pos hδ hB0).le))
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  -- a side at which the probability of a detection is small
  have hlim : Tendsto (fun j =>
      law d β (cube d (r j)) {η | c / 8 < meanPot d (r j) ρ η}
        + ENNReal.ofReal (δ1 (r j)) + ENNReal.ofReal (δ2 (r j))) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal (hδ1t.comp hr)
    have h2 := ENNReal.tendsto_ofReal (hδ2t.comp hr)
    rw [ENNReal.ofReal_zero] at h1 h2
    have h := ((hmean (c / 8) (by positivity)).add h1).add h2
    simpa only [add_zero, Function.comp_def] using h
  obtain ⟨j, hp, hj⟩ := ((hlim.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hq0))).and
    (hr.eventually_ge_atTop (max r2 (max r01 (max r02 (max r1 (max rn 1))))))).exists
  simp only [max_le_iff] at hj
  obtain ⟨hj2, hj01, hj02, hj1, hjn, hj0⟩ := hj
  refine ⟨r j, hj2, ?_⟩
  set R := r j
  have hfac1 : ∀ z : Site d, law d β (ArwDensity.shift d z (cube d R))
        {ζ | c / 4 ≤ dAbs R (ArwDensity.shift d z (cube d R)) (fun x => bitReal (ζ x) - ρ)}
      + ENNReal.ofReal (δ1 R) ≤ ENNReal.ofReal q := fun z =>
    (add_le_add (moved_le hMov ρ c hc R z) le_rfl).trans (le_self_add.trans hp)
  have hfac2 : ∀ z : Site d, law d β (ArwDensity.shift d z (cube d R))
        {ζ | c / 4 ≤ dAbs R (ArwDensity.shift d z (cube d R)) (fun x => bitReal (ζ x) - ρ)}
      + ENNReal.ofReal (δ2 R) ≤ ENNReal.ofReal q := fun z =>
    (add_le_add (moved_le hMov ρ c hc R z) le_rfl).trans
      ((add_le_add le_self_add le_rfl).trans hp)
  have hnet := Hnet R (bigSide d R) hjn (le_bigSide d hj0) 0
  rw [shift_zero] at hnet
  obtain ⟨Xi, hXi, hcover⟩ := hnet
  set H0 : ℕ := manyCount d R with hH0
  set n : ℕ := ⌈δ / topHgt Ht / 2 * (H0 : ℝ)⌉₊ with hn
  have hsub : {η : cube d (bigSide d R) → Ht | δ < |dev d (cube d (bigSide d R)) ρ η|}
      ⊆ ⋃ ξ ∈ Xi,
        ({η | (∀ x, |pot d (cube d (bigSide d R)) (fun y => bitReal (η y) - bitReal (ξ y)) x|
              ≤ ε * (R : ℝ) ^ 2) ∧ δ < 1 * dev d (cube d (bigSide d R)) ρ η} ∪
         {η | (∀ x, |pot d (cube d (bigSide d R)) (fun y => bitReal (η y) - bitReal (ξ y)) x|
              ≤ ε * (R : ℝ) ^ 2) ∧ δ < -1 * dev d (cube d (bigSide d R)) ρ η}) := by
    intro η hη
    rw [Set.mem_ofPred_eq, lt_abs] at hη
    obtain ⟨ξ, hξ, hfit⟩ := hcover η
    refine Set.mem_iUnion₂.2 ⟨ξ, hξ, ?_⟩
    rcases hη with h | h
    · exact Or.inl ⟨hfit, by rwa [one_mul]⟩
    · exact Or.inr ⟨hfit, by rwa [neg_one_mul]⟩
  have hbound : law d β (cube d (bigSide d R))
        {η | δ < |dev d (cube d (bigSide d R)) ρ η|}
      ≤ (Xi.card : ℝ≥0∞) * (4 * ENNReal.ofReal q ^ n) := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ξ _ => (measure_union_le _ _).trans ?_
    refine (add_le_add (H1 R hj01 (Hdet R hj1) _ hq1 hfac1 ξ)
      (H2 R hj02 (Hdet R hj1) _ hq1 hfac2 ξ)).trans_eq ?_
    rw [← add_mul]
    norm_num [hn, hH0]
  refine hbound.trans ?_
  have hcast : (Xi.card : ℝ≥0∞) * (4 * ENNReal.ofReal q ^ n)
      = ENNReal.ofReal ((Xi.card : ℝ) * (4 * q ^ n)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow hq0.le, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [hcast]
  refine ENNReal.ofReal_le_ofReal ?_
  have hH1 : 1 ≤ H0 := by
    rw [hH0, ← bigSide_div_pow d hj0]
    exact Nat.one_le_pow _ _ (Nat.div_pos (le_bigSide d hj0) hj0)
  refine count_le hH1 (div_pos hδ hB0) hCn ?_ (Nat.le_ceil _)
  refine hXi.trans_eq ?_
  have hR : (R : ℝ) ≠ 0 := by
    have : 0 < R := hj0
    positivity
  rw [← Nat.cast_div (dvd_bigSide d R) hR, ← Nat.cast_pow, bigSide_div_pow d hj0]

end Th

end HeightStacks
