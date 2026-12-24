/-
The `L^p` bound for the centred particle number of an interval, from the exponential tail bound.
No model is used: only the law of the first state and the tail bound contained in `Exponent`.
-/
import ArwInterface.ConsPieces
import ArwDensity.FamilyWired

open MeasureTheory ProbabilityTheory Set ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwInterface

/-- A nonnegative variable with tail at most `A e^{-ct}` has `p`-th moment at most
`p A Γ(p) / c^p`. -/
private lemma lintegral_rpow_le_of_expTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) {c A p : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hp : 0 < p) (h : ∀ t, 0 < t → P {ω | t < X ω} ≤ ENNReal.ofReal (A * Real.exp (-(c * t)))) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂P
      ≤ ENNReal.ofReal (p * A * ((1 / c) ^ p * Real.Gamma p)) := by
  have hΓ : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi hp hc
  have hint : IntegrableOn (fun t : ℝ => A * (t ^ (p - 1) * Real.exp (-(c * t)))) (Ioi 0) := by
    refine (Integrable.of_integral_ne_zero ?_).const_mul A
    rw [hval]
    exact (mul_pos (Real.rpow_pos_of_pos (one_div_pos.2 hc) p) hΓ).ne'
  have hle : ∫⁻ t in Ioi 0, P {ω | t < X ω} * ENNReal.ofReal (t ^ (p - 1))
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (A * (t ^ (p - 1) * Real.exp (-(c * t)))) := by
    refine setLIntegral_mono (by fun_prop) fun t (ht : 0 < t) => ?_
    refine (mul_le_mul_left (h t ht) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_pos _).le)]
    ring_nf
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t => A * (t ^ (p - 1) * Real.exp (-(c * t))) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) =>
      mul_nonneg hA (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul P (Filter.Eventually.of_forall hX0) hX.aemeasurable hp]
  refine (mul_le_mul_right hle _).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint h0, integral_const_mul, hval,
    ← ENNReal.ofReal_mul hp.le, mul_assoc p]

/-- If `P (t a < |Z|) ≤ A e^{-ct}` for all `t > 0`, then `‖Z‖_p` is at most a constant times `a`,
the constant depending on `c`, `A` and `p` only. -/
private lemma eLpNorm_le_of_expTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Z : Ω → ℝ} (hZ : Measurable Z) {c A p a : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hp : 0 < p)
    (ha : 0 < a)
    (h : ∀ t, 0 < t → P {ω | t * a < |Z ω|} ≤ ENNReal.ofReal (A * Real.exp (-(c * t)))) :
    eLpNorm Z (ENNReal.ofReal p) P
      ≤ ENNReal.ofReal ((p * A * ((1 / c) ^ p * Real.Gamma p)) ^ (1 / p) * a) := by
  set K : ℝ := p * A * ((1 / c) ^ p * Real.Gamma p) with hKdef
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hp.le hA)
    (mul_nonneg (Real.rpow_nonneg (one_div_pos.2 hc).le _) (Real.Gamma_pos_of_pos hp).le)
  set X : Ω → ℝ := fun ω => |Z ω| / a with hXdef
  have hXm : Measurable X := by
    simp only [hXdef]
    fun_prop
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => div_nonneg (abs_nonneg _) ha.le
  have htail : ∀ t, 0 < t → P {ω | t < X ω} ≤ ENNReal.ofReal (A * Real.exp (-(c * t))) := by
    intro t ht
    have : {ω | t < X ω} = {ω | t * a < |Z ω|} := by
      ext ω
      simp only [hXdef, mem_ofPred_eq, lt_div_iff₀ ha]
    rw [this]
    exact h t ht
  have hmom := lintegral_rpow_le_of_expTail P hXm hX0 hc hA hp htail
  have hXp : eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (K ^ (1 / p)) := by
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top
      hXm.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
      ← ENNReal.ofReal_rpow_of_nonneg hK (one_div_nonneg.2 hp.le)]
    refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hp.le)
    refine (lintegral_congr fun ω => ?_).trans_le hmom
    rw [Real.enorm_of_nonneg (hX0 ω), ENNReal.ofReal_rpow_of_nonneg (hX0 ω) hp.le]
  have hsmul : eLpNorm Z (ENNReal.ofReal p) P = eLpNorm (a • X) (ENNReal.ofReal p) P := by
    refine eLpNorm_congr_norm_ae hZ.aestronglyMeasurable
      (hXm.const_smul a).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.smul_apply, hXdef, smul_eq_mul, mul_div_cancel₀ _ ha.ne', Real.norm_eq_abs,
      abs_abs]
  rw [hsmul, eLpNorm_const_smul, Real.enorm_of_nonneg ha.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg hK _), mul_comm (ENNReal.ofReal (K ^ (1 / p)))]
  exact mul_le_mul_right hXp _

/-- Centring at the mean at most doubles the norm, for a probability measure and `p ≥ 1`. -/
private lemma eLpNorm_sub_mean_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEStronglyMeasurable Z P) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (fun ω => Z ω - ∫ z, Z z ∂P) q P ≤ 2 * eLpNorm Z q P := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hmean : ‖∫ z, Z z ∂P‖ₑ ≤ eLpNorm Z q P := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hZ]
    exact eLpNorm_le_eLpNorm_of_exponent_le hq
  refine (eLpNorm_sub_le hq).trans ?_
  rw [eLpNorm_const _ hq0 (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow,
    mul_one, two_mul]
  exact add_le_add le_rfl hmean

private lemma firstLaw_apply {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (S : Set (dom n → Bool))
    [DecidablePred (· ∈ S)] :
    firstLaw lam n S
      = ENNReal.ofReal (∑ y ∈ Finset.univ.filter (· ∈ S), wired 1 lam (dom n) y) := by
  rw [ENNReal.ofReal_sum_of_nonneg
    fun y _ => (family_wired (d := 1) le_rfl hlam).nonneg (dom n) y, Finset.sum_filter]
  rw [firstLaw, Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
  by_cases hy : y ∈ S <;> simp [hy]

private lemma isProbabilityMeasure_firstLaw {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    IsProbabilityMeasure (firstLaw lam n) := by
  classical
  refine ⟨?_⟩
  rw [firstLaw_apply hlam]
  simp [(family_wired (d := 1) le_rfl hlam).sum_one (dom n)]

theorem HuTail_holds : HuTail := by
  intro lam β hlam hE p hp
  obtain ⟨c, C, -, -, hc, -, htail, -, -⟩ := hE
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set A : ℝ := max (Real.exp c) C with hAdef
  have hA : 0 ≤ A := (Real.exp_pos c).le.trans (le_max_left _ _)
  refine ⟨2 * (p * A * ((1 / c) ^ p * Real.Gamma p)) ^ (1 / p), fun n k l hkl hln => ?_⟩
  have := isProbabilityMeasure_firstLaw hlam n
  have hm : 1 ≤ l - k := by omega
  have hcast : ((l - k : ℕ) : ℝ) = (l : ℝ) - k := Nat.cast_sub hkl.le
  have hmpos : (0 : ℝ) < ((l - k : ℕ) : ℝ) := by exact_mod_cast hm
  have hsub : ArwHyper.seg ((k : ℤ) + 1) (l - k) ⊆ dom n := by
    unfold dom ArwHyper.seg
    exact Finset.map_subset_map.2 (Finset.Ico_subset_Ico (by omega) (by omega))
  set N : (dom n → Bool) → ℝ := fun y =>
    (ArwHyper.countIn (dom n) (ArwHyper.seg ((k : ℤ) + 1) (l - k)) y : ℝ) with hNdef
  set ρm : ℝ := (rhoC 1 lam : ℝ) * ((l - k : ℕ) : ℝ) with hρ
  set a : ℝ := ((l - k : ℕ) : ℝ) ^ β with hadef
  have ha : 0 < a := Real.rpow_pos_of_pos hmpos β
  have hZ : Measurable fun y => N y - ρm := Measurable.of_discrete
  have hbound : ∀ t, 0 < t → firstLaw lam n {y | t * a < |N y - ρm|}
      ≤ ENNReal.ofReal (A * Real.exp (-(c * t))) := by
    intro t ht
    rcases lt_or_ge t 1 with h1 | h1
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : 1 ≤ Real.exp c * Real.exp (-(c * t)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · classical
      rw [firstLaw_apply hlam]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := htail.1 (dom n) ((k : ℤ) + 1) (l - k) hm hsub t h1
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hnorm := eLpNorm_le_of_expTail (firstLaw lam n) hZ hc hA hp0 ha hbound
  have hcentre : (fun y => N y - ∫ z, N z ∂firstLaw lam n)
      = fun y => (N y - ρm) - ∫ z, (N z - ρm) ∂firstLaw lam n := by
    funext y
    rw [integral_sub .of_finite (integrable_const _), integral_const, probReal_univ, one_smul]
    ring
  show eLpNorm (fun y => N y - ∫ z, N z ∂firstLaw lam n) (ENNReal.ofReal p) (firstLaw lam n)
    ≤ _
  rw [hcentre, ← hcast]
  refine (eLpNorm_sub_mean_le (firstLaw lam n) hZ.aestronglyMeasurable
    (ENNReal.one_le_ofReal.2 hp)).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  exact mul_le_mul_right hnorm _

end ArwInterface
