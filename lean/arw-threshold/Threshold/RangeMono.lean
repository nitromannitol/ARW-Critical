/-
The probability that the range is at least `n` grows with the density: one uniform number at every
site serves all densities, and more sleepers give more activity.
-/
import Threshold.Pieces
import ArwDensity.StackProb

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ}

private lemma measurable_below (ρ : ℝ) : Measurable fun t : ℝ => decide (t < ρ) := by
  refine measurable_to_countable' fun b => ?_
  cases b
  · have e : (fun t : ℝ => decide (t < ρ)) ⁻¹' {false} = Set.Ici ρ := by
      ext t
      simp
    rw [e]
    exact measurableSet_Ici
  · have e : (fun t : ℝ => decide (t < ρ)) ⁻¹' {true} = Set.Iio ρ := by
      ext t
      simp
    rw [e]
    exact measurableSet_Iio

private lemma isProbabilityMeasure_uniform :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by
  rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

/-- The coin is the image of the uniform law. -/
private lemma coin_map {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun t => decide (t < ρ)) = coin ρ := by
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.map_apply (measurable_below ρ) (measurableSet_singleton b)]
  cases b
  · have e : (fun t : ℝ => decide (t < ρ)) ⁻¹' {false} = Set.Ici ρ := by
      ext t
      simp
    have e' : Set.Ici ρ ∩ Set.Ico (0 : ℝ) 1 = Set.Ico ρ 1 := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h0.trans h.1, h.2⟩⟩
    rw [e, Measure.restrict_apply measurableSet_Ici, e', Real.volume_Ico]
    simp [coin]
  · have e : (fun t : ℝ => decide (t < ρ)) ⁻¹' {true} = Set.Iio ρ := by
      ext t
      simp
    have e' : Set.Iio ρ ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 ρ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le h1⟩⟩
    rw [e, Measure.restrict_apply measurableSet_Iio, e', Real.volume_Ico, sub_zero]
    simp [coin]

/-- Sleepers from the uniform numbers below `ρ`, the instructions unchanged. -/
private noncomputable def below (ρ : ℝ) (z : (Site d → ℝ) × (Site d → ℕ → Instr d)) : Env d :=
  (fun x => decide (z.1 x < ρ), z.2)

private lemma measurable_below_env (ρ : ℝ) : Measurable (below (d := d) ρ) :=
  (measurable_pi_iff.2 fun x =>
    (measurable_below ρ).comp ((measurable_pi_apply x).comp measurable_fst)).prodMk measurable_snd

/-- The uniform numbers and the instructions, independent. -/
private noncomputable def coupled (d : ℕ) (lam : ℝ) :
    Measure ((Site d → ℝ) × (Site d → ℕ → Instr d)) :=
  (Measure.infinitePi fun _ : Site d => volume.restrict (Set.Ico (0 : ℝ) 1)).prod
    (stacksLaw d lam)

private lemma law_coupled (hd : 1 ≤ d) {lam ρ : ℝ} (hlam : 0 < lam) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    (coupled d lam).map (below ρ) = law d lam ρ := by
  have := isProbabilityMeasure_uniform
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stacksLaw d lam) := by
    unfold stacksLaw
    infer_instance
  have hm : Measurable fun (u : Site d → ℝ) x => decide (u x < ρ) :=
    measurable_pi_iff.2 fun x => (measurable_below ρ).comp (measurable_pi_apply x)
  have h := Measure.map_prod_map
    (Measure.infinitePi fun _ : Site d => volume.restrict (Set.Ico (0 : ℝ) 1))
    (stacksLaw d lam) hm measurable_id
  rw [Measure.map_id, Measure.infinitePi_map_pi _ fun _ => measurable_below ρ] at h
  simp only [coin_map h0 h1] at h
  exact h.symm

/-- On good environments more sleepers give a larger range. -/
private lemma R_le_of_more (hT : TransferPiece) {ω : Env d} (hω : Good ω) (a : Site d → Bool)
    (ha : ∀ x, ω.1 x = true → a x = true) : R ω ≤ R (a, ω.2) := by
  refine Set.encard_le_encard ?_
  rintro x ⟨l, hl, hx⟩
  have hfor : LegalFor (fun _ => 1) ω l := fun k hk => Nat.one_le_cast.2 (hl k hk)
  obtain ⟨h, hle⟩ := (hT d ω hω).1 a ha (fun _ => 1) (fun _ => le_rfl) l hfor
  exact ⟨l, fun k hk => Nat.one_le_cast.1 (h k hk), hx.trans_le (hle x)⟩

/-- The range is monotone in the density. -/
theorem RangeMonoPiece_holds : RangeMonoPiece := by
  intro hM hG hT d lam ρ ρ' hd hlam h0 hρ h1 n
  have hρ1 : ρ ≤ 1 := hρ.trans h1
  have h0' : 0 ≤ ρ' := h0.trans hρ
  have := isProbabilityMeasure_uniform
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stacksLaw d lam) := by
    unfold stacksLaw
    infer_instance
  have : IsProbabilityMeasure (coupled d lam) := by
    unfold coupled
    infer_instance
  have hR := (hM d lam ρ hd hlam ⟨h0, hρ1⟩).2.1
  have hE : MeasurableSet {ω : Env d | (n : ℕ∞) ≤ R ω} :=
    hR (show MeasurableSet {r : ℕ∞ | (n : ℕ∞) ≤ r} from MeasurableSet.of_discrete)
  have hgood : ∀ᵐ z ∂coupled d lam, Good (below ρ z) := by
    refine ae_of_ae_map (measurable_below_env ρ).aemeasurable ?_
    rw [law_coupled hd hlam h0 hρ1]
    exact hG d lam ρ hd hlam ⟨h0, hρ1⟩
  unfold Pr
  rw [← law_coupled hd hlam h0 hρ1, ← law_coupled hd hlam h0' h1,
    map_measureReal_apply (measurable_below_env ρ) hE,
    map_measureReal_apply (measurable_below_env ρ') hE]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hgood] with z hz hn
  refine le_trans hn (R_le_of_more hT hz (below ρ' z).1 fun x hx => ?_)
  exact decide_eq_true ((of_decide_eq_true hx).trans_le hρ)

end ArwThreshold
