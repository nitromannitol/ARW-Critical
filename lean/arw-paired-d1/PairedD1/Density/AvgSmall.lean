/-
Under fixation the truncated average of the odometer of `B_n` tends to zero in probability
(paired.tex l.358): `AvgSmall`. The mean of the average is at most that of `min 1 (u(0) / n²)`, by
translation, and that tends to zero since `u(0)` is finite.
-/
import PairedD1.Density.Box
import PairedD1.Density.Statements

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal

namespace ArwPaired

/-- The odometer of the line at `x` is that at `0` of the translated stacks. -/
private lemma sOdometer_pileShift (hB : OdoBasic) (hSh : OdoShift) (x : Site 1) (ω : SStacks 1) :
    sOdometer 1 (pileShift x ω) 0 = sOdometer 1 ω x := by
  have e : (fun w : Site 1 => w - x) '' (Set.univ : Set (Site 1)) = Set.univ :=
    Set.image_univ_of_surjective fun y => ⟨y + x, by simp⟩
  have h := hSh.1 x Set.univ ω 0
  rw [e, zero_add, hB.2.2.1, hB.2.2.1] at h
  exact h

theorem AvgSmall_holds (hO : ArwSOdo.SOdoFacts 1) (hB : OdoBasic) (hSh : OdoShift) :
    AvgSmall := by
  intro r hfix ε hε
  change ∀ᵐ ω ∂pileLaw r, sOdometer 1 ω 0 ≠ ⊤ at hfix
  have hmeas : Measurable fun ω : SStacks 1 => sOdometer 1 ω 0 := by
    have hIic : ∀ k : ℕ∞, MeasurableSet {ω : SStacks 1 | sOdometer 1 ω 0 ≤ k} := by
      intro k
      simp_rw [hO.cubes, iSup_le_iff, Set.ofPred_forall]
      exact MeasurableSet.iInter fun n =>
        hO.meas _ 0 (MeasurableSet.of_discrete (s := Set.Iic k))
    refine measurable_to_countable' fun k => ?_
    have e : (fun ω : SStacks 1 => sOdometer 1 ω 0) ⁻¹' {k}
        = {ω | sOdometer 1 ω 0 ≤ k} \ ⋃ j ∈ Set.Iio k, {ω | sOdometer 1 ω 0 ≤ j} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_iUnion, Set.mem_Iio, exists_prop, not_exists, not_and]
      constructor
      · rintro rfl
        exact ⟨le_rfl, fun j hj => not_le.2 hj⟩
      · rintro ⟨h1, h2⟩
        exact h1.eq_of_not_lt fun h => h2 _ h le_rfl
    rw [e]
    exact (hIic k).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ => hIic j)
  set G : ℕ → SStacks 1 → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (min 1 (((sOdometer 1 ω 0).toNat : ℝ) / (n : ℝ) ^ 2)) with hGdef
  have hcast : Measurable fun k : ℕ∞ => (k.toNat : ℝ) := measurable_of_countable _
  have hGm : ∀ n, Measurable (G n) := fun n =>
    ((measurable_const.min ((hcast.comp hmeas).div_const _))).ennreal_ofReal
  have hlim : Tendsto (fun n => ∫⁻ ω, G n ω ∂pileLaw r) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := pileLaw r) (F := G)
      (f := fun _ => 0) (fun _ => 1) hGm
      (fun n => Eventually.of_forall fun ω => by
        simp only [hGdef]
        exact ENNReal.ofReal_le_one.2 (min_le_left _ _))
      (by simp)
      (Eventually.of_forall fun ω => by
        have h1 : Tendsto (fun n : ℕ => ((sOdometer 1 ω 0).toNat : ℝ) / (n : ℝ) ^ 2)
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
        have h2 := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).min h1)
        rw [min_eq_right zero_le_one, ENNReal.ofReal_zero] at h2
        exact h2)
    simpa using h
  have key : ∀ n : ℕ, pileLaw r {ω | ε < avgB n ω}
      ≤ (∫⁻ ω, G n ω ∂pileLaw r) / ENNReal.ofReal ε := by
    intro n
    set m : ℝ := 2 * (n : ℝ) + 1 with hm
    have hm0 : 0 < m := by positivity
    set f : Site 1 → SStacks 1 → ℝ≥0∞ := fun x ω =>
      ENNReal.ofReal (min 1 (uB n ω x / (n : ℝ) ^ 2)) with hfdef
    have hfm : ∀ x, Measurable (f x) := fun x =>
      (measurable_const.min ((hcast.comp (hO.meas (box 1 n) x)).div_const _)).ennreal_ofReal
    have hnn : ∀ (ω : SStacks 1) (x : Site 1), 0 ≤ min 1 (uB n ω x / (n : ℝ) ^ 2) :=
      fun ω x => le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (by positivity))
    have one : ∀ x, ∫⁻ ω, f x ω ∂pileLaw r ≤ ∫⁻ ω, G n ω ∂pileLaw r := by
      intro x
      have hp := hSh.2 r x
      rw [← hp.lintegral_comp (hGm n)]
      refine lintegral_mono_ae ((hp.quasiMeasurePreserving.ae hfix).mono fun ω hω => ?_)
      simp only [hfdef, hGdef]
      rw [sOdometer_pileShift hB hSh] at hω ⊢
      have hle : sOdoV 1 (box 1 n) ω x ≤ sOdometer 1 ω x :=
        le_iSup (fun V : Finset (Site 1) => sOdoV 1 V ω x) (box 1 n)
      have hnat : (sOdoV 1 (box 1 n) ω x).toNat ≤ (sOdometer 1 ω x).toNat :=
        ENat.toNat_le_toNat hle hω
      unfold uB
      gcongr
    have cover : {ω | ε < avgB n ω} ⊆ {ω | ENNReal.ofReal (ε * m) ≤ ∑ x ∈ box 1 n, f x ω} := by
      intro ω hω
      have h1 : ε * m < ∑ x ∈ box 1 n, min 1 (uB n ω x / (n : ℝ) ^ 2) :=
        (lt_div_iff₀ hm0).1 hω
      show ENNReal.ofReal (ε * m) ≤ ∑ x ∈ box 1 n, f x ω
      simp only [hfdef]
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hnn ω x]
      exact ENNReal.ofReal_le_ofReal h1.le
    have hmark := meas_ge_le_lintegral_div (μ := pileLaw r)
      (f := fun ω => ∑ x ∈ box 1 n, f x ω)
      (Finset.measurable_sum _ fun x _ => hfm x).aemeasurable
      (ε := ENNReal.ofReal (ε * m)) (ENNReal.ofReal_pos.2 (mul_pos hε hm0)).ne'
      ENNReal.ofReal_ne_top
    refine (measure_mono cover).trans (hmark.trans ?_)
    rw [lintegral_finsetSum _ fun x _ => hfm x]
    refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun x _ => one x) _).trans (le_of_eq ?_)
    have hmne : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm0).ne'
    have hcard : ((box 1 n).card : ℝ≥0∞) = ENNReal.ofReal m := by
      rw [card_box_line, ← ENNReal.ofReal_natCast, hm]
      push_cast
      rfl
    rw [Finset.sum_const, nsmul_eq_mul, hcard, ENNReal.ofReal_mul hε.le,
      mul_comm (ENNReal.ofReal ε), ENNReal.mul_div_mul_left _ _ hmne ENNReal.ofReal_ne_top]
  have hdiv := ENNReal.Tendsto.div_const hlim
    (Or.inr (ENNReal.ofReal_pos.2 hε).ne' : (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal ε ≠ 0)
  rw [ENNReal.zero_div] at hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv (fun _ => bot_le) key

end ArwPaired
