/-
`V`, `τ` and `c_*`.  At zero `K_t(0)` is bounded by a multiple of `t^{1/2}`, which
suffices for the integrability of `K_q(0)/q`; it is positive for every `t > 0`; at
infinity it is `1 + O(t^{-2})`.
-/
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The periodized sum in the kernel. -/
private noncomputable def S08_sum (χ : ℝ → ℝ) (t : ℝ) (ξ : E4) : ℝ :=
  ∑' j : ℤ, χ (t * (theta ξ + 2 * Real.pi * j))

private lemma S08_theta_continuous : Continuous theta := by
  unfold theta lam
  refine Real.continuous_arccos.comp ?_
  refine Continuous.div_const (continuous_finsetSum _ fun i _ => ?_) _
  exact Real.continuous_cos.comp (by fun_prop)

private lemma S08_decay (χ : 𝓢(ℝ, ℝ)) : ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, |χ u| ≤ M / (1 + u ^ 2) := by
  obtain ⟨C0, hC0, h0⟩ := χ.decay 0 0
  obtain ⟨C2, hC2, h2⟩ := χ.decay 2 0
  refine ⟨C0 + C2, by positivity, fun u => ?_⟩
  have e0 := h0 u
  have e2 := h2 u
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs] at e0 e2
  rw [pow_zero, one_mul] at e0
  rw [sq_abs] at e2
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma S08_index (t : ℝ) (ht : 0 < t) (ξ : E4) (j : ℤ) :
    t * Real.pi * |(j : ℝ)| ≤ |t * (theta ξ + 2 * Real.pi * j)| := by
  have h0 : 0 ≤ theta ξ := Real.arccos_nonneg _
  have h1 : theta ξ ≤ Real.pi := Real.arccos_le_pi _
  have hπ := Real.pi_pos
  rw [abs_mul, abs_of_pos ht, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  rcases lt_trichotomy j 0 with hj | hj | hj
  · have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    rw [abs_of_nonpos (by linarith : (j : ℝ) ≤ 0)]
    refine le_trans ?_ (neg_le_abs _)
    nlinarith
  · subst hj
    simp
  · have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ j)]
    refine le_trans ?_ (le_abs_self _)
    nlinarith

/-- A summable bound for the terms. -/
private noncomputable def S08_bd (M t : ℝ) (j : ℤ) : ℝ :=
  M * ((if j = 0 then 1 else 0) + t ^ (-(3 : ℝ) / 2) * |(j : ℝ)| ^ (-(3 : ℝ) / 2))

private lemma S08_bd_summable (M t : ℝ) : Summable (S08_bd M t) := by
  unfold S08_bd
  refine Summable.mul_left M (Summable.add ?_ ?_)
  · exact summable_of_ne_finset_zero (s := {0}) fun j hj => by
      simp only [Finset.mem_singleton] at hj
      simp [hj]
  · refine Summable.mul_left _ ?_
    have h := Real.summable_abs_int_rpow (b := (3 : ℝ) / 2) (by norm_num)
    simpa [neg_div] using h

private lemma S08_term {χ : 𝓢(ℝ, ℝ)} {M : ℝ} (hM : 0 < M) (hχ : ∀ u : ℝ, |χ u| ≤ M / (1 + u ^ 2))
    {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (ξ : E4) (j : ℤ) :
    |χ (t * (theta ξ + 2 * Real.pi * j))| ≤ S08_bd M a j := by
  have ht : 0 < t := ha.trans_le hat
  refine (hχ _).trans ?_
  unfold S08_bd
  by_cases hj : j = 0
  · rw [ite_eq_left hj, div_le_iff₀ (by positivity)]
    have h1 : 0 ≤ a ^ (-(3 : ℝ) / 2) * |(j : ℝ)| ^ (-(3 : ℝ) / 2) := by positivity
    have h2 : 1 ≤ 1 + (t * (theta ξ + 2 * Real.pi * j)) ^ 2 := by
      nlinarith [sq_nonneg (t * (theta ξ + 2 * Real.pi * j))]
    calc M = M * 1 * 1 := by ring
      _ ≤ M * (1 + a ^ (-(3 : ℝ) / 2) * |(j : ℝ)| ^ (-(3 : ℝ) / 2))
          * (1 + (t * (theta ξ + 2 * Real.pi * j)) ^ 2) := by
          gcongr
          linarith
  · rw [ite_eq_right hj, zero_add]
    have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    set u : ℝ := |t * (theta ξ + 2 * Real.pi * j)| with hu
    have hau : a * |(j : ℝ)| ≤ u := by
      refine le_trans ?_ (S08_index t ht ξ j)
      have : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      gcongr
      calc a ≤ t * 1 := by linarith
        _ ≤ t * Real.pi := by gcongr
    have haj : 0 < a * |(j : ℝ)| := mul_pos ha (by linarith)
    have hu0 : 0 < u := haj.trans_le hau
    have hsq : (t * (theta ξ + 2 * Real.pi * j)) ^ 2 = u ^ 2 := by rw [hu, sq_abs]
    rw [hsq, ← Real.mul_rpow ha.le (abs_nonneg _), neg_div, Real.rpow_neg haj.le,
      ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left hM.le (Real.rpow_pos_of_pos haj _) ?_
    refine (Real.rpow_le_rpow haj.le hau (by norm_num)).trans ?_
    rcases le_total u 1 with h | h
    · have : u ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hu0.le h (by norm_num)
      nlinarith [sq_nonneg u]
    · have : u ^ ((3 : ℝ) / 2) ≤ u ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h (by norm_num)
      rw [Real.rpow_two] at this
      linarith

private lemma S08_sum_continuousOn (χ : 𝓢(ℝ, ℝ)) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × E4 => S08_sum χ p.1 p.2) (Set.Ici a ×ˢ Set.univ) := by
  obtain ⟨M, hM, hχ⟩ := S08_decay χ
  unfold S08_sum
  refine continuousOn_tsum (fun j => ?_) (S08_bd_summable M a) fun j p hp => ?_
  · refine (χ.continuous.comp ?_).continuousOn
    exact continuous_fst.mul ((S08_theta_continuous.comp continuous_snd).add continuous_const)
  · rw [Real.norm_eq_abs]
    exact S08_term hM hχ ha hp.1 p.2 j

private lemma S08_sum_le (χ : 𝓢(ℝ, ℝ)) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → ∀ ξ : E4,
    |S08_sum χ t ξ| ≤ A * (1 + t ^ (-(3 : ℝ) / 2)) := by
  obtain ⟨M, hM, hχ⟩ := S08_decay χ
  set S : ℝ := ∑' j : ℤ, |(j : ℝ)| ^ (-(3 : ℝ) / 2) with hS
  have hSs : Summable fun j : ℤ => |(j : ℝ)| ^ (-(3 : ℝ) / 2) := by
    have h := Real.summable_abs_int_rpow (b := (3 : ℝ) / 2) (by norm_num)
    simpa [neg_div] using h
  have hS0 : 0 ≤ S := tsum_nonneg fun j => Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨M * (1 + S), by positivity, fun t ht ξ => ?_⟩
  have hsum : ∑' j : ℤ, S08_bd M t j = M * (1 + t ^ (-(3 : ℝ) / 2) * S) := by
    unfold S08_bd
    have h1 : Summable fun j : ℤ => if j = 0 then (1 : ℝ) else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun j hj => by
        simp only [Finset.mem_singleton] at hj
        simp [hj]
    rw [tsum_mul_left, h1.tsum_add (hSs.mul_left _), tsum_ite_eq, tsum_mul_left]
  have h := tsum_of_norm_bounded (f := fun j : ℤ => χ (t * (theta ξ + 2 * Real.pi * j)))
    (S08_bd_summable M t).hasSum fun j => by
      rw [Real.norm_eq_abs]
      exact S08_term hM hχ ht le_rfl ξ j
  rw [Real.norm_eq_abs, hsum] at h
  refine h.trans ?_
  have hr : 0 ≤ t ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg ht.le _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hM.le
  nlinarith [mul_nonneg hr hS0]

private lemma S08_pos_point {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) :
    ∃ u δ : ℝ, 0 < u ∧ 0 < δ ∧ ∀ v : ℝ, |v - u| < δ → 0 < χ v := by
  have h1 : ∃ u : ℝ, 0 < u ∧ 0 < χ u := by
    obtain ⟨w, hw⟩ : ∃ w, χ w ≠ 0 := by
      by_contra h
      push Not at h
      exact hχ.ne_zero (by ext x; simpa using h x)
    have hw' : 0 < χ |w| := by
      have hpos : 0 < χ w := lt_of_le_of_ne (hχ.nonneg w) (Ne.symm hw)
      rcases abs_choice w with h | h
      · rwa [h]
      · rwa [h, hχ.even]
    have hopen : IsOpen {v : ℝ | 0 < χ v} := isOpen_lt continuous_const χ.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen |w| hw'
    refine ⟨|w| + ε / 2, by positivity, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show |w| + ε / 2 - |w| = ε / 2 by ring, abs_of_pos (by positivity)]
    linarith
  obtain ⟨u, hu, hpos⟩ := h1
  have hopen : IsOpen {v : ℝ | 0 < χ v} := isOpen_lt continuous_const χ.continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u hpos
  exact ⟨u, δ, hu, hδ, fun v hv => hball (by rwa [Metric.mem_ball, Real.dist_eq])⟩

private lemma S08_moment_pos {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) (j : ℕ) : 0 < moment χ j := by
  obtain ⟨u, δ, hu, hδ, hpos⟩ := S08_pos_point hχ
  unfold moment
  have hint : IntegrableOn (fun t : ℝ => t ^ (j - 1) * χ t) (Set.Ioi 0) := by
    refine Integrable.integrableOn ?_
    refine (χ.integrable_pow_mul (volume : Measure ℝ) (j - 1)).mono'
      ((continuous_pow _).mul χ.continuous).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_pow]
  have h0 : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t : ℝ => t ^ (j - 1) * χ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (pow_nonneg (le_of_lt ht) _) (hχ.nonneg t)
  rw [setIntegral_pos_iff_support_of_nonneg_ae h0 hint]
  have hsub : Set.Ioo (max 0 (u - δ)) (u + δ)
      ⊆ Function.support (fun t : ℝ => t ^ (j - 1) * χ t) ∩ Set.Ioi 0 := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    have h1 : |t - u| < δ := by
      rw [abs_lt]
      constructor
      · linarith [lt_of_le_of_lt (le_max_right 0 (u - δ)) ht.1]
      · linarith [ht.2]
    exact ⟨mul_ne_zero (pow_ne_zero _ ht0.ne') (hpos t h1).ne', ht0⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos, sub_pos]
  exact max_lt (by linarith) (by linarith)

private noncomputable def S08_pref (χ : ℝ → ℝ) (t : ℝ) : ℝ :=
  4 * nuStar ^ 2 * (t ^ 4 / moment χ 4 + t ^ 2 / (6 * moment χ 2))

private lemma S08_Khat (χ : ℝ → ℝ) (t : ℝ) (ξ : E4) :
    Khat χ t ξ = S08_pref χ t * S08_sum χ t ξ := rfl

private lemma S08_toE_zero : toE (0 : Z4) = 0 := by
  ext i
  simp [toE]

private lemma S08_K0 (χ : ℝ → ℝ) (t : ℝ) :
    Klat χ t 0 = ((2 * Real.pi) ^ 4)⁻¹ * ∫ ξ in torusBox, Khat χ t ξ := by
  unfold Klat
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp [S08_toE_zero]

private lemma S08_box_compact : IsCompact torusBox := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : torusBox = ⋂ i : Fin 4, (fun ξ : E4 => ξ i) ⁻¹' Set.Icc (-Real.pi) Real.pi := by
      ext ξ
      simp [torusBox]
    rw [this]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)
  · refine (Metric.isBounded_closedBall (x := (0 : E4)) (r := 2 * Real.pi)).subset
      fun ξ hξ => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : ∀ i : Fin 4, ‖ξ i‖ ^ 2 ≤ Real.pi ^ 2 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs]
      have := hξ i
      nlinarith [this.1, this.2]
    calc ∑ i : Fin 4, ‖ξ i‖ ^ 2 ≤ ∑ _i : Fin 4, Real.pi ^ 2 :=
          Finset.sum_le_sum fun i _ => this i
      _ = (2 * Real.pi) ^ 2 := by
          simp [Finset.sum_const]
          ring

private lemma S08_Khat_continuousOn (χ : 𝓢(ℝ, ℝ)) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × E4 => Khat χ p.1 p.2) (Set.Ici a ×ˢ Set.univ) := by
  have h : (fun p : ℝ × E4 => Khat χ p.1 p.2)
      = fun p : ℝ × E4 => S08_pref χ p.1 * S08_sum χ p.1 p.2 := by
    funext p
    exact S08_Khat _ _ _
  rw [h]
  refine ContinuousOn.mul (Continuous.continuousOn ?_) (S08_sum_continuousOn χ ha)
  unfold S08_pref
  fun_prop

private lemma S08_Khat_slice (χ : 𝓢(ℝ, ℝ)) {t : ℝ} (ht : 0 < t) :
    Continuous fun ξ : E4 => Khat χ t ξ := by
  have h := (S08_Khat_continuousOn χ ht).comp_continuous
    (continuous_const.prodMk continuous_id : Continuous fun ξ : E4 => (t, ξ))
    fun ξ => ⟨Set.self_mem_Ici, Set.mem_univ _⟩
  exact h

private lemma S08_K0_continuousAt (χ : 𝓢(ℝ, ℝ)) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun q => Klat χ q 0) t := by
  have h : (fun q => Klat χ q 0)
      = fun q => ((2 * Real.pi) ^ 4)⁻¹ * ∫ ξ in torusBox, Khat χ q ξ := by
    funext q
    exact S08_K0 _ _
  rw [h]
  refine continuousAt_const.mul ?_
  have hc : ContinuousOn (fun p : ℝ × E4 => Khat χ p.1 p.2)
      (Set.Icc (t / 2) (2 * t) ×ˢ torusBox) :=
    (S08_Khat_continuousOn χ (show 0 < t / 2 by positivity)).mono
      (Set.prod_mono Set.Icc_subset_Ici_self (Set.subset_univ _))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod S08_box_compact).exists_bound_of_continuousOn hc
  have hnhds : Set.Icc (t / 2) (2 * t) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have : IsFiniteMeasure (volume.restrict (torusBox : Set E4)) :=
    isFiniteMeasure_restrict.mpr S08_box_compact.measure_lt_top.ne
  refine continuousAt_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [lt_mem_nhds ht] with q hq
    exact (S08_Khat_slice χ hq).aestronglyMeasurable
  · filter_upwards [hnhds] with q hq
    filter_upwards [ae_restrict_mem S08_box_compact.measurableSet] with ξ hξ
    exact hB (q, ξ) ⟨hq, hξ⟩
  · filter_upwards with ξ
    have h0 : 0 < t / 2 := by positivity
    have h1 := ContinuousOn.comp (g := fun p : ℝ × E4 => Khat χ p.1 p.2)
      (f := fun q : ℝ => (q, ξ)) (s := Set.Ici (t / 2)) (t := Set.Ici (t / 2) ×ˢ Set.univ)
      (S08_Khat_continuousOn χ h0) (by fun_prop) (fun q hq => ⟨hq, Set.mem_univ _⟩)
    exact h1.continuousAt (Ici_mem_nhds (by linarith))

private lemma S08_K0_pos {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {t : ℝ} (ht : 0 < t) :
    0 < Klat χ t 0 := by
  obtain ⟨u, δ, hu, hδ, hpos⟩ := S08_pos_point hχ
  have hπ := Real.pi_pos
  -- a point `s` near `u / t` which is not a multiple of `π`
  set s0 : ℝ := u / t with hs0
  have hs00 : 0 < s0 := div_pos hu ht
  set m : ℤ := ⌊s0 / Real.pi⌋ with hm
  have hm1 : (m : ℝ) * Real.pi ≤ s0 := (le_div_iff₀ hπ).mp (Int.floor_le _)
  have hm2 : s0 < ((m : ℝ) + 1) * Real.pi := (div_lt_iff₀ hπ).mp (Int.lt_floor_add_one _)
  set e : ℝ := min (s0 + δ / t) (((m : ℝ) + 1) * Real.pi) with he
  have hse : s0 < e := lt_min (by linarith [div_pos hδ ht]) hm2
  set s : ℝ := (s0 + e) / 2 with hs
  have hss0 : s0 < s := by rw [hs]; linarith
  have hse' : s < e := by rw [hs]; linarith
  have hsm : s < ((m : ℝ) + 1) * Real.pi := hse'.trans_le (min_le_right _ _)
  have hsu : |t * s - u| < δ := by
    have h1 : t * s0 = u := by rw [hs0]; field_simp
    have h2 : s < s0 + δ / t := hse'.trans_le (min_le_left _ _)
    have h3 : t * s < u + δ := by
      have := mul_lt_mul_of_pos_left h2 ht
      rwa [mul_add, h1, mul_div_cancel₀ _ ht.ne'] at this
    have h4 : u < t * s := by
      have := mul_lt_mul_of_pos_left hss0 ht
      rwa [h1] at this
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨θ, j, hθ0, hθ1, habs⟩ : ∃ (θ : ℝ) (j : ℤ), 0 < θ ∧ θ < Real.pi ∧
      |θ + 2 * Real.pi * j| = s := by
    have hs1 : (m : ℝ) * Real.pi < s := lt_of_le_of_lt hm1 hss0
    have hs2 : 0 < s := hs00.trans hss0
    rcases Int.even_or_odd' m with ⟨k, hk | hk⟩
    · have hk' : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
      refine ⟨s - 2 * Real.pi * k, k, ?_, ?_, ?_⟩
      · rw [hk'] at hs1; linarith
      · rw [hk'] at hsm; linarith
      · rw [sub_add_cancel, abs_of_pos hs2]
    · have hk' : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
      refine ⟨2 * Real.pi * (k + 1) - s, -(k + 1), ?_, ?_, ?_⟩
      · rw [hk'] at hsm; linarith
      · rw [hk'] at hs1; linarith
      · rw [show 2 * Real.pi * ((k : ℝ) + 1) - s + 2 * Real.pi * ((-(k + 1) : ℤ) : ℝ) = -s by
            push_cast; ring, abs_neg, abs_of_pos hs2]
  set ξ0 : E4 := WithLp.toLp 2 fun _ => θ with hξ0
  have hθξ : theta ξ0 = θ := by
    have : lam ξ0 = Real.cos θ := by
      simp [lam, hξ0, Finset.sum_const]
    rw [theta, this, Real.arccos_cos hθ0.le hθ1.le]
  have hsum_pos : 0 < S08_sum χ t ξ0 := by
    obtain ⟨M, hM, hdec⟩ := S08_decay χ
    have hsm' : Summable fun i : ℤ => χ (t * (theta ξ0 + 2 * Real.pi * i)) :=
      Summable.of_norm_bounded (S08_bd_summable M t) fun i => by
        rw [Real.norm_eq_abs]
        exact S08_term hM hdec ht le_rfl ξ0 i
    refine hsm'.tsum_pos (fun i => hχ.nonneg _) j ?_
    have h1 : 0 < χ (t * s) := hpos _ hsu
    rw [hθξ]
    rcases abs_choice (θ + 2 * Real.pi * j) with h | h <;> rw [habs] at h
    · rwa [← h]
    · rw [show θ + 2 * Real.pi * (j : ℝ) = -s by linarith, mul_neg, hχ.even]
      exact h1
  have hpref : 0 < S08_pref χ t := by
    unfold S08_pref nuStar
    have h4 := S08_moment_pos hχ 4
    have h2 := S08_moment_pos hχ 2
    positivity
  have hKpos : 0 < Khat χ t ξ0 := by
    rw [S08_Khat]
    exact mul_pos hpref hsum_pos
  have hK0 : ∀ ξ, 0 ≤ Khat χ t ξ := by
    intro ξ
    rw [S08_Khat]
    exact mul_nonneg hpref.le (tsum_nonneg fun i => hχ.nonneg _)
  rw [S08_K0]
  refine mul_pos (by positivity) ?_
  have hint : IntegrableOn (fun ξ => Khat χ t ξ) torusBox :=
    (S08_Khat_slice χ ht).continuousOn.integrableOn_compact S08_box_compact
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hK0) hint]
  set U : Set E4 := {ξ | ∀ i, ξ i ∈ Set.Ioo (-Real.pi) Real.pi} ∩ {ξ | 0 < Khat χ t ξ} with hU
  have hUo : IsOpen U := by
    refine IsOpen.inter ?_ (isOpen_lt continuous_const (S08_Khat_slice χ ht))
    have : {ξ : E4 | ∀ i, ξ i ∈ Set.Ioo (-Real.pi) Real.pi}
        = ⋂ i : Fin 4, (fun ξ : E4 => ξ i) ⁻¹' Set.Ioo (-Real.pi) Real.pi := by
      ext ξ
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  have hUne : U.Nonempty := by
    refine ⟨ξ0, fun i => ?_, hKpos⟩
    simp only [hξ0]
    exact ⟨by linarith, hθ1⟩
  refine lt_of_lt_of_le (hUo.measure_pos volume hUne) (measure_mono fun ξ hξ => ?_)
  exact ⟨(ne_of_lt hξ.2).symm, fun i => Set.Ioo_subset_Icc_self (hξ.1 i)⟩

/-- `K_q(0) ≤ C q^{1/2}` for `q ≤ 1`. -/
private lemma S08_K0_small {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ q : ℝ, 0 < q → q ≤ 1 → |Klat χ q 0| ≤ C * q ^ ((1 : ℝ) / 2) := by
  obtain ⟨A, hA, hsum⟩ := S08_sum_le χ
  have h4 := S08_moment_pos hχ 4
  have h2 := S08_moment_pos hχ 2
  set P : ℝ := 4 * nuStar ^ 2 * (1 / moment χ 4 + 1 / (6 * moment χ 2)) with hP
  have hP0 : 0 ≤ P := by
    rw [hP]
    unfold nuStar
    positivity
  set vol : ℝ := (volume : Measure E4).real torusBox with hvol
  have hvol0 : 0 ≤ vol := measureReal_nonneg
  refine ⟨((2 * Real.pi) ^ 4)⁻¹ * (P * (2 * A) * vol), by positivity, fun q hq hq1 => ?_⟩
  have hpref0 : 0 ≤ S08_pref χ q := by
    unfold S08_pref nuStar
    positivity
  have hpref : S08_pref χ q ≤ P * q ^ 2 := by
    unfold S08_pref
    rw [hP]
    have hq4 : q ^ 4 ≤ q ^ 2 := pow_le_pow_of_le_one hq.le hq1 (by norm_num)
    have : q ^ 4 / moment χ 4 + q ^ 2 / (6 * moment χ 2)
        ≤ (1 / moment χ 4 + 1 / (6 * moment χ 2)) * q ^ 2 := by
      rw [add_mul, one_div_mul_eq_div, one_div_mul_eq_div]
      gcongr
    calc 4 * nuStar ^ 2 * (q ^ 4 / moment χ 4 + q ^ 2 / (6 * moment χ 2))
        ≤ 4 * nuStar ^ 2 * ((1 / moment χ 4 + 1 / (6 * moment χ 2)) * q ^ 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hpow : q ^ 2 * (1 + q ^ (-(3 : ℝ) / 2)) ≤ 2 * q ^ ((1 : ℝ) / 2) := by
    have h1 : q ^ 2 * q ^ (-(3 : ℝ) / 2) = q ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast q 2, ← Real.rpow_add hq]
      norm_num
    have h3 : q ^ 2 ≤ q ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast q 2]
      exact Real.rpow_le_rpow_of_exponent_ge hq hq1 (by norm_num)
    rw [mul_add, mul_one, h1]
    linarith
  have hK : ∀ ξ : E4, ‖Khat χ q ξ‖ ≤ P * (2 * A) * q ^ ((1 : ℝ) / 2) := by
    intro ξ
    rw [Real.norm_eq_abs, S08_Khat, abs_mul, abs_of_nonneg hpref0]
    calc S08_pref χ q * |S08_sum χ q ξ|
        ≤ (P * q ^ 2) * (A * (1 + q ^ (-(3 : ℝ) / 2))) :=
          mul_le_mul hpref (hsum q hq ξ) (abs_nonneg _) (by positivity)
      _ = P * A * (q ^ 2 * (1 + q ^ (-(3 : ℝ) / 2))) := by ring
      _ ≤ P * A * (2 * q ^ ((1 : ℝ) / 2)) := by gcongr
      _ = P * (2 * A) * q ^ ((1 : ℝ) / 2) := by ring
  have hint := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure E4))
    (S08_box_compact.measure_lt_top) (fun ξ (_ : ξ ∈ torusBox) => hK ξ)
  rw [Real.norm_eq_abs, ← hvol] at hint
  rw [S08_K0, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ 4)⁻¹)]
  refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans (le_of_eq ?_)
  ring

/-- S08.  `V`, `τ`, `c_*`. -/
theorem S08_variance_holds (h1 : S06_scalebounds) (h2 : S07_kappa) : S08_variance := by
  intro χ hχ
  set f : ℝ → ℝ := fun q => Klat χ q 0 / q with hf
  have hfc : ∀ q, 0 < q → ContinuousAt f q := fun q hq =>
    (S08_K0_continuousAt χ hq).div continuousAt_id hq.ne'
  have hfpos : ∀ q, 0 < q → 0 < f q := fun q hq => div_pos (S08_K0_pos hχ hq) hq
  obtain ⟨C0, hC0, hsmall⟩ := S08_K0_small hχ
  have hIoc : ∀ t : ℝ, 0 < t → IntegrableOn f (Set.Ioc 0 t) := by
    intro t _
    have h01 : IntegrableOn f (Set.Ioc 0 1) := by
      have hb : IntegrableOn (fun q : ℝ => C0 * q ^ (-(1 : ℝ) / 2)) (Set.Ioc 0 1) := by
        have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
          (r := -(1 : ℝ) / 2) (by norm_num)).const_mul C0
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h
      refine Integrable.mono' hb ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable (fun q hq => ?_) measurableSet_Ioc
        exact (hfc q hq.1).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
        rw [hf]
        dsimp only
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hq.1, div_le_iff₀ hq.1, mul_assoc]
        refine (hsmall q hq.1 hq.2).trans (le_of_eq ?_)
        congr 1
        conv_rhs => arg 2; rw [← Real.rpow_one q]
        rw [← Real.rpow_add hq.1]
        norm_num
    have h1t : IntegrableOn f (Set.Icc 1 (max t 1)) := by
      refine ContinuousOn.integrableOn_Icc fun q hq => ?_
      exact (hfc q (lt_of_lt_of_le one_pos hq.1)).continuousWithinAt
    refine (h01.union h1t).mono_set fun q hq => ?_
    rcases le_or_gt q 1 with h | h
    · exact Or.inl ⟨hq.1, h⟩
    · exact Or.inr ⟨h.le, hq.2.trans (le_max_left _ _)⟩
  have hII : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable f volume a b := by
    have h0 : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b := by
      intro b hb
      rcases hb.eq_or_lt with h | h
      · rw [← h]
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (hIoc b h)
    intro a b ha hb
    exact (h0 a ha).symm.trans (h0 b hb)
  have hV : ∀ t : ℝ, 0 ≤ t → Vsc χ t = ∫ q in (0 : ℝ)..t, f q := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht]
    rfl
  have hV0 : Vsc χ 0 = 0 := by rw [hV 0 le_rfl, intervalIntegral.integral_same]
  have hcont : ContinuousOn (Vsc χ) (Set.Ici 0) := by
    intro t ht
    have hT : 0 ≤ t + 1 := by
      have : (0 : ℝ) ≤ t := ht
      linarith
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (hII 0 (t + 1) le_rfl hT) (Set.left_mem_uIcc)
    rw [Set.uIcc_of_le hT] at hc
    have hc' : ContinuousOn (Vsc χ) (Set.Icc 0 (t + 1)) :=
      hc.congr fun q hq => hV q hq.1
    refine (hc' t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
    exact inter_mem_nhdsWithin (Set.Ici 0) (Iic_mem_nhds (by linarith : t < t + 1))
  have hmono : StrictMonoOn (Vsc χ) (Set.Ici 0) := by
    intro a ha b hb hab
    have ha' : (0 : ℝ) ≤ a := ha
    have hb' : (0 : ℝ) ≤ b := hb
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hII 0 a le_rfl ha') (hII a b ha' hb')
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on (hII a b ha' hb')
      (fun q hq => hfpos q (lt_of_le_of_lt ha' hq.1)) hab
    rw [hV a ha', hV b hb', ← hsplit]
    linarith
  -- the asymptotics
  obtain ⟨C1, hC1⟩ := h1 χ hχ
  have hk0 : kappa χ 0 = 1 := (h2 χ hχ).2.1
  have hK1 : ∀ q : ℝ, 1 ≤ q → |Klat χ q 0 - 1| ≤ C1 / q ^ 2 := by
    intro q hq
    have h := (hC1 q hq).1 0
    rwa [S08_toE_zero, smul_zero, hk0] at h
  have hC10 : 0 ≤ C1 := by
    have h := (abs_nonneg _).trans (hK1 1 le_rfl)
    simpa using h
  set g : ℝ → ℝ := fun q => (Klat χ q 0 - 1) / q with hg
  have hgb : ∀ q : ℝ, 1 ≤ q → |g q| ≤ C1 * q ^ (-3 : ℝ) := by
    intro q hq
    have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
    rw [hg]
    dsimp only
    rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
    refine (hK1 q hq).trans (le_of_eq ?_)
    rw [Real.rpow_neg hq0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hgc : ∀ q, 0 < q → ContinuousAt g q := fun q hq =>
    ((S08_K0_continuousAt χ hq).sub continuousAt_const).div continuousAt_id hq.ne'
  have hrp : ∀ N : ℝ, 0 < N → IntegrableOn (fun q : ℝ => C1 * q ^ (-3 : ℝ)) (Set.Ioi N) :=
    fun N hN => (integrableOn_Ioi_rpow_of_lt (by norm_num) hN).const_mul C1
  have hgint : ∀ N : ℝ, 1 ≤ N → IntegrableOn g (Set.Ioi N) := by
    intro N hN
    have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
    refine Integrable.mono' (hrp N hN0) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun q hq => ?_) measurableSet_Ioi
      exact (hgc q (hN0.trans hq)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      rw [Real.norm_eq_abs]
      exact hgb q (hN.trans (le_of_lt hq))
  set c : ℝ := Vsc χ 1 + ∫ q in Set.Ioi 1, g q with hc
  have hdiff : ∀ N : ℝ, 1 ≤ N → Vsc χ N - Real.log N - c = -∫ q in Set.Ioi N, g q := by
    intro N hN
    have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
    have hsplit : ∫ q in Set.Ioi (1 : ℝ), g q
        = (∫ q in (1 : ℝ)..N, g q) + ∫ q in Set.Ioi N, g q := by
      rw [← intervalIntegral.integral_Ioi_sub_Ioi (hgint 1 le_rfl) hN]
      ring
    have hinv : IntervalIntegrable (fun q : ℝ => q⁻¹) volume 1 N := by
      refine ContinuousOn.intervalIntegrable fun q hq => ?_
      rw [Set.uIcc_of_le hN] at hq
      exact (continuousAt_inv₀ (lt_of_lt_of_le one_pos hq.1).ne').continuousWithinAt
    have hgf : ∫ q in (1 : ℝ)..N, g q = (∫ q in (1 : ℝ)..N, f q) - Real.log N := by
      have hlog : ∫ q in (1 : ℝ)..N, q⁻¹ = Real.log N := by
        rw [integral_inv_of_pos one_pos hN0, div_one]
      rw [← hlog, ← intervalIntegral.integral_sub
        (hII 1 N zero_le_one hN0.le) hinv]
      refine intervalIntegral.integral_congr fun q _ => ?_
      simp only [hf, hg]
      ring
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hII 0 1 le_rfl zero_le_one) (hII 1 N zero_le_one hN0.le)
    rw [hc, hsplit, hgf, hV N hN0.le, hV 1 zero_le_one, ← hadd]
    ring
  have htail : ∀ N : ℝ, 1 ≤ N → |Vsc χ N - Real.log N - c| ≤ C1 / N ^ 2 := by
    intro N hN
    have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
    rw [hdiff N hN, abs_neg, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hrp N hN0) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      rw [Real.norm_eq_abs]
      exact hgb q (hN.trans (le_of_lt hq))
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hN0]
      have h : -N ^ ((-3 : ℝ) + 1) / ((-3 : ℝ) + 1) = (N ^ 2)⁻¹ / 2 := by
        rw [show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN0.le,
          Real.rpow_natCast]
        push_cast
        ring
      rw [h, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hC10
      have : (0 : ℝ) ≤ (N ^ 2)⁻¹ := by positivity
      linarith
  have hlim : Tendsto (fun N : ℝ => Vsc χ N - Real.log N) atTop (𝓝 c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun N : ℝ => C1 / N ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
    rw [Real.norm_eq_abs]
    exact htail N hN
  have hcstar : cstar χ = c := hlim.limUnder_eq
  have htop : Tendsto (Vsc χ) atTop atTop := by
    refine (Real.tendsto_log_atTop.atTop_add hlim).congr fun N => ?_
    ring
  refine ⟨hcont, hmono, hV0, htop, hIoc, fun s hs => ?_, C1, fun N hN => ?_⟩
  · obtain ⟨T, hT, hT0⟩ := ((htop.eventually_ge_atTop s).and (eventually_ge_atTop 0)).exists
    have hivt := intermediate_value_Icc hT0 (hcont.mono Set.Icc_subset_Ici_self)
    obtain ⟨t0, ht0, hVt0⟩ := hivt ⟨by rw [hV0]; exact hs, hT⟩
    have hset : {t : ℝ | 0 ≤ t ∧ s ≤ Vsc χ t} = Set.Ici t0 := by
      ext t
      constructor
      · rintro ⟨ht, hst⟩
        refine (hmono.le_iff_le ht0.1 ht).mp ?_
        rwa [hVt0]
      · intro ht
        have ht' : 0 ≤ t := ht0.1.trans ht
        refine ⟨ht', ?_⟩
        rw [← hVt0]
        exact (hmono.le_iff_le ht0.1 ht').mpr ht
    have htau : tau χ s = t0 := by
      unfold tau
      rw [hset, csInf_Ici]
    rw [htau]
    exact ⟨ht0.1, hVt0⟩
  · rw [hcstar]
    exact htail N hN

end D4
