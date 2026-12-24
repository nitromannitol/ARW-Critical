/-
The mean number of empty neighbours of a visited site, from the bounds for disabling and for
deleting sleeps, by an exponential moment.
-/
import Threshold.Measure
import Threshold.WeakRunMeas

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ}

private lemma integral_coin {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (f : Bool → ℝ) :
    ∫ b, f b ∂coin u = u * f true + (1 - u) * f false := by
  unfold coin
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal (sub_nonneg.2 hu'),
    smul_eq_mul, smul_eq_mul]
  · exact (Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top
  · exact (Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top

/-- The logarithm of the moment generating function of one bit. -/
private lemma log_bit_le {u : ℝ} (hu : 0 < u) (hu' : u < 1) (t : ℝ) :
    Real.log (u * Real.exp t + (1 - u)) ≤ u * t + t ^ 2 / 8 := by
  have := isProbabilityMeasure_coin (p := u) ⟨hu.le, hu'.le⟩
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := coin u) (X := fun b => cond b (1 : ℝ) 0)
    (a := 0) (b := 1) (Measurable.of_discrete.aemeasurable)
    (ae_of_all _ fun b => by cases b <;> simp)).mgf_le t
  have hc : ((((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal)) : ℝ) = 1 / 4 := by
    norm_num
  rw [hc] at h
  simp only [mgf, integral_coin hu.le hu'.le, Bool.cond_true, Bool.cond_false, mul_one, mul_zero,
    add_zero, zero_sub] at h
  have h1 : u * Real.exp t + (1 - u)
      = (u * Real.exp (t * (1 - u)) + (1 - u) * Real.exp (t * -u)) * Real.exp (u * t) := by
    rw [add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show t * (1 - u) + u * t = t by ring, show t * -u + u * t = 0 by ring, Real.exp_zero,
      mul_one]
  have h2 : u * Real.exp t + (1 - u) ≤ Real.exp (u * t + t ^ 2 / 8) := by
    rw [h1, add_comm (u * t), Real.exp_add]
    refine mul_le_mul_of_nonneg_right (h.trans_eq ?_) (Real.exp_nonneg _)
    congr 1
    ring
  have h3 : 0 < u * Real.exp t + (1 - u) := by
    have := mul_pos hu (Real.exp_pos t)
    linarith
  exact (Real.log_le_iff_le_exp h3).2 h2

/-- The choice of the parameter of the exponential moment. -/
private lemma mean_le_of_moments {u D M : ℝ} {m : ℕ} (hu : 0 < u) (hu' : u < 1) (hD : 1 ≤ D)
    (hD2 : 2 ≤ D) (hm : (m : ℝ) ≤ D)
    (h : ∀ t : ℝ, 0 < t → Real.exp (t * M) ≤ D / u * (u * Real.exp t + (1 - u)) ^ m) :
    M ≤ u * m + 2 * Real.sqrt (D * Real.log (D / u)) := by
  have hD0 : 0 < D := by linarith
  have hDu : 1 < D / u := by
    rw [one_lt_div hu]
    linarith
  set L := Real.log (D / u) with hL
  have hL0 : 0 < L := Real.log_pos hDu
  set t := Real.sqrt (L / D) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (div_pos hL0 hD0)
  have htL : t ^ 2 * D = L := by
    rw [ht, Real.sq_sqrt (div_pos hL0 hD0).le, div_mul_cancel₀ _ hD0.ne']
  have hsqrt : Real.sqrt (D * L) = t * D := by
    rw [← htL, show D * (t ^ 2 * D) = (t * D) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hb : 0 < u * Real.exp t + (1 - u) := by
    have := mul_pos hu (Real.exp_pos t)
    linarith
  have h1 := Real.log_le_log (Real.exp_pos _) (h t ht0)
  rw [Real.log_exp, Real.log_mul (by positivity) (pow_pos hb _).ne', Real.log_pow, ← hL] at h1
  have h2 : (m : ℝ) * Real.log (u * Real.exp t + (1 - u)) ≤ m * (u * t + t ^ 2 / 8) :=
    mul_le_mul_of_nonneg_left (log_bit_le hu hu' t) (Nat.cast_nonneg m)
  have h3 : (m : ℝ) * t ^ 2 ≤ D * t ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg t)
  have h4 : t * M ≤ t * (u * m + 2 * (t * D)) := by
    have : 0 ≤ D * t ^ 2 := by positivity
    nlinarith
  rw [hsqrt]
  exact le_of_mul_le_mul_left h4 ht0

/-- From an exponential moment on a set to the mean on that set. -/
private lemma exp_mean_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {H : Set Ω} {Y : Ω → ℝ} (t : ℝ) (hY : Integrable Y μ)
    (hE : Integrable (fun ω => Real.exp (t * Y ω)) μ) (hH : 0 < μ.real H) :
    Real.exp (t * ((∫ ω in H, Y ω ∂μ) / μ.real H)) * μ.real H
      ≤ ∫ ω in H, Real.exp (t * Y ω) ∂μ := by
  set M := (∫ ω in H, Y ω ∂μ) / μ.real H with hM
  have hpt : ∀ ω, Real.exp (t * M) * (t * Y ω + (1 - t * M)) ≤ Real.exp (t * Y ω) := by
    intro ω
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t * Y ω - t * M))
      (Real.exp_nonneg (t * M))
    rw [← Real.exp_add, add_sub_cancel] at h
    linarith
  have hint : Integrable (fun ω => t * Y ω + (1 - t * M)) (μ.restrict H) :=
    (hY.restrict.const_mul t).add (integrable_const _)
  refine le_of_eq_of_le ?_ (integral_mono (hint.const_mul _) hE.restrict hpt)
  rw [integral_const_mul, integral_add (hY.restrict.const_mul t) (integrable_const _),
    integral_const_mul, setIntegral_const, smul_eq_mul]
  have : (∫ ω in H, Y ω ∂μ) = M * μ.real H := by
    rw [hM, div_mul_cancel₀ _ hH.ne']
  rw [this]
  ring

/-- The exponential of the number of the events which hold, as a sum over sets of events. -/
private lemma exp_count {ι Ω : Type*} (U : Finset ι) (B : ι → Set Ω) (t : ℝ) (ω : Ω)
    [DecidablePred fun i => ω ∈ B i] :
    Real.exp (t * ((U.filter fun i => ω ∈ B i).card : ℝ))
      = ∑ W ∈ U.powerset,
        (⋂ i ∈ W, B i).indicator (fun _ => (Real.exp t - 1) ^ W.card) ω := by
  have h1 : Real.exp (t * ((U.filter fun i => ω ∈ B i).card : ℝ))
      = ∏ i ∈ U, (1 + (B i).indicator (fun _ => Real.exp t - 1) ω) := by
    rw [mul_comm, Real.exp_nat_mul, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : ω ∈ B i
    · rw [ite_eq_left h, Set.indicator_of_mem h]
      ring
    · rw [ite_eq_right h, Set.indicator_of_notMem h, add_zero]
  rw [h1, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun W _ => ?_
  by_cases h : ω ∈ ⋂ i ∈ W, B i
  · rw [Set.indicator_of_mem h, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => Set.indicator_of_mem (Set.mem_iInter₂.1 h i hi) _
  · rw [Set.indicator_of_notMem h]
    simp only [Set.mem_iInter, not_forall] at h
    obtain ⟨i, hi, hiB⟩ := h
    exact Finset.prod_eq_zero hi (Set.indicator_of_notMem hiB _)

/-- The mean number of empty neighbours of a visited site. -/
theorem EmptyMeanPiece_holds : EmptyMeanPiece := by
  intro hM hDis hNear hLA hBS hG hGap hF hT d lam ρ hd hlam hρ K v hv
  classical
  have hs : 0 ≤ sOf lam := div_nonneg hlam.le (by linarith)
  have hρ01 : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.trans hρ.1, hρ.2⟩
  have hu : uOf lam = 1 / (1 + lam) := by
    unfold uOf sOf
    field_simp
    ring
  have hu0 : 0 < uOf lam := by
    rw [hu]
    positivity
  have hu1 : uOf lam < 1 := by
    rw [hu, div_lt_one (by linarith)]
    linarith
  have := (hM d lam ρ hd hlam hρ01).1
  have hW := WeakMeasurablePiece_holds
  set μ := law d lam ρ with hμ
  set H := {ω : Env d | v ∈ visK K ω} with hH
  set U := nbrsK K v with hU
  set B : Site d → Set (Env d) := fun w => {ω | final (thr K {v}) ω w = some 0} with hB
  have hHm : MeasurableSet H := hW.2.2.1 hM d hd K v
  have hBm : ∀ w, MeasurableSet (B w) := fun w =>
    hW.1 hM hLA d hd _ (Weak.one_le_thr K {v}) w (some 0)
  set Y : Env d → ℝ := fun ω => ((U.filter fun w => ω ∈ B w).card : ℝ) with hY
  change ∫ ω in H, Y ω ∂μ
    ≤ (uOf lam * U.card + 2 * Real.sqrt (2 * d * Real.log (2 * d / uOf lam))) * μ.real H
  have hYm : Measurable Y := by
    have e : Y = fun ω => ∑ w ∈ U, (B w).indicator (fun _ => (1 : ℝ)) ω := by
      funext ω
      simp only [hY, Set.indicator_apply]
      exact (Finset.sum_boole _ _).symm
    rw [e]
    exact Finset.measurable_sum _ fun w _ => measurable_const.indicator (hBm w)
  have hYle : ∀ ω, Y ω ≤ U.card := fun ω => Nat.cast_le.2 (Finset.card_filter_le _ _)
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => Nat.cast_nonneg _
  have hYi : Integrable Y μ :=
    Integrable.of_bound hYm.aestronglyMeasurable U.card (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hY0 ω)]
      exact hYle ω)
  have hUcard : U.card ≤ 2 * d := by
    have : U ⊆ Finset.univ.image (nbr v) := by
      intro w hw
      obtain ⟨-, -, p, hp⟩ := Finset.mem_filter.1 hw
      exact Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp.symm⟩
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans_eq ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  rcases (measureReal_nonneg (μ := μ) (s := H)).eq_or_lt with h0 | h0
  · have : μ H = 0 := (measureReal_eq_zero_iff).1 h0.symm
    rw [setIntegral_measure_zero _ this, ← h0, mul_zero]
  have hD : (2 : ℝ) ≤ 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsub : ∀ W ⊆ U, μ.real ((⋂ w ∈ W, B w) ∩ H)
      ≤ uOf lam ^ W.card * (2 * d / uOf lam * μ.real H) := by
    intro W hWU
    have h1 := hDis hM hLA hBS hG hGap hT d lam ρ hd hlam hρ K v hv W hWU
    have h2 := hNear hM hLA hBS hG hF hT d lam ρ hd hlam hρ01 K v hv W hWU
    have e : (⋂ w ∈ W, B w) ∩ H
        = {ω : Env d | v ∈ visK K ω ∧ ∀ w ∈ W, final (thr K {v}) ω w = some 0} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, hH, hB, Set.mem_ofPred_eq, and_comm]
    rw [e]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu0.le _))
    rw [div_mul_eq_mul_div, le_div_iff₀ hu0, mul_comm]
    exact h2
  have hmom : ∀ t : ℝ, 0 < t →
      Real.exp (t * ((∫ ω in H, Y ω ∂μ) / μ.real H))
        ≤ 2 * d / uOf lam * (uOf lam * Real.exp t + (1 - uOf lam)) ^ U.card := by
    intro t ht
    have ha : 0 ≤ Real.exp t - 1 := sub_nonneg.2 (Real.one_le_exp ht.le)
    have hEi : Integrable (fun ω => Real.exp (t * Y ω)) μ :=
      Integrable.of_bound ((hYm.const_mul t).exp.aestronglyMeasurable) (Real.exp (t * U.card))
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left (hYle ω) ht.le)
    have hI : ∀ W : Finset (Site d), MeasurableSet (⋂ w ∈ W, B w) := fun W =>
      W.measurableSet_biInter fun w _ => hBm w
    have hsum : ∫ ω in H, Real.exp (t * Y ω) ∂μ
        = ∑ W ∈ U.powerset, μ.real ((⋂ w ∈ W, B w) ∩ H) * (Real.exp t - 1) ^ W.card := by
      simp only [hY, exp_count U B t]
      rw [integral_finsetSum _ fun W _ => (integrable_const _).indicator (hI W)]
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [integral_indicator_const _ (hI W), smul_eq_mul, measureReal_restrict_apply (hI W)]
    have hbin : ∑ W ∈ U.powerset, (uOf lam * (Real.exp t - 1)) ^ W.card
        = (uOf lam * Real.exp t + (1 - uOf lam)) ^ U.card := by
      rw [show uOf lam * Real.exp t + (1 - uOf lam) = 1 + uOf lam * (Real.exp t - 1) by ring,
        ← Finset.prod_const, Finset.prod_one_add]
      exact Finset.sum_congr rfl fun W _ => (Finset.prod_const _).symm
    have hle : ∫ ω in H, Real.exp (t * Y ω) ∂μ
        ≤ 2 * d / uOf lam * (uOf lam * Real.exp t + (1 - uOf lam)) ^ U.card * μ.real H := by
      rw [hsum, ← hbin, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun W hWU => ?_
      refine (mul_le_mul_of_nonneg_right (hsub W (Finset.mem_powerset.1 hWU))
        (pow_nonneg ha _)).trans_eq ?_
      rw [mul_pow]
      ring
    exact le_of_mul_le_mul_right ((exp_mean_le t hYi hEi h0).trans hle) h0
  have hMle := mean_le_of_moments hu0 hu1 (by linarith) hD (by exact_mod_cast hUcard) hmom
  rwa [div_le_iff₀ h0] at hMle

end ArwThreshold
