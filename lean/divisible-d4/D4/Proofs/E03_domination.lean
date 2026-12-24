-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
`E03_domination` (l.1158-1164): the sources dominated by `dt` times the barrier masses have
vague limits along subsequences, and every such limit is dominated on `[0, T]`.
-/
import D4.Pieces.Evolution

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap CompactlySupported

namespace D4

/-- Only finitely many sites have their rescaled point in a compact set. -/
private lemma E03_domination_finite {N : ℝ} (hN : 0 < N) {K : Set E4} (hK : IsCompact K) :
    {x : Z4 | N⁻¹ • toE x ∈ K}.Finite := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin 4 => Set.Icc (-⌈N * R⌉) ⌈N * R⌉)
    (fun _ => Set.finite_Icc _ _)) ?_
  intro x hx i _
  have h1 : ‖N⁻¹ • toE x‖ ≤ R := by simpa using hR hx
  have h2 : ‖(N⁻¹ • toE x) i‖ ≤ ‖N⁻¹ • toE x‖ := PiLp.norm_apply_le _ i
  have h3 : (N⁻¹ • toE x) i = N⁻¹ * (x i : ℝ) := by simp [toE]
  rw [h3, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hN)] at h2
  have h4 : |(x i : ℝ)| ≤ N * R := by
    have := h2.trans h1
    rwa [inv_mul_le_iff₀ hN] at this
  have h5 : |(x i : ℝ)| ≤ (⌈N * R⌉ : ℝ) := h4.trans (Int.le_ceil _)
  have h6 : |x i| ≤ ⌈N * R⌉ := by exact_mod_cast h5
  exact Set.mem_Icc.2 (abs_le.1 h6)

private lemma E03_domination_summable {N : ℝ} (hN : 0 < N) {K : Set E4} (hK : IsCompact K)
    (w : Z4 → ℝ) (φ : E4 → ℝ) (hφ : ∀ z ∉ K, φ z = 0) :
    Summable fun x : Z4 => w x * φ (N⁻¹ • toE x) := by
  refine summable_of_ne_finset_zero (s := (E03_domination_finite hN hK).toFinset) ?_
  intro x hx
  rw [Set.Finite.mem_toFinset] at hx
  rw [hφ _ hx, mul_zero]

private lemma E03_domination_omega_close {N : ℝ} (hN : 0 < N) {K L : Set E4}
    (hK : IsCompact K) (hL : IsCompact L)
    {w : Z4 → ℝ} (hw : ∀ x, 0 ≤ w x) {φ ψ η : E4 → ℝ} (hφ : ∀ z ∉ K, φ z = 0)
    (hψ : ∀ z ∉ K, ψ z = 0) (hη : ∀ z ∉ L, η z = 0) (ε : ℝ) (h : ∀ z, |φ z - ψ z| ≤ ε * η z) :
    |omegaPair N w φ - omegaPair N w ψ| ≤ ε * omegaPair N w η := by
  have sφ := E03_domination_summable hN hK w φ hφ
  have sψ := E03_domination_summable hN hK w ψ hψ
  have sη := E03_domination_summable hN hL w η hη
  unfold omegaPair
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg N)), mul_left_comm,
    ← sφ.tsum_sub sψ, ← tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg N))
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (sη.mul_left ε).hasSum fun x => ?_
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hw x), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _) (hw x)

/-- The sum over the time mesh of the pairings with the barrier masses tends to the
integral against `dt ⊗ μ`. -/
private lemma E03_domination_riemann {Nk : ℕ → ℝ} (hNk : Tendsto Nk atTop atTop)
    (h1 : ∀ k, 1 ≤ Nk k) (μ : Measure E4) {w : ℕ → Z4 → ℝ} (hw : ∀ k x, 0 ≤ w k x)
    (hconv : ∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun k => omegaPair (Nk k) (w k) φ) atTop (𝓝 (∫ x, φ x ∂μ)))
    {T : ℝ} (hT : 0 < T) {ψ : ℝ × E4 → ℝ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) :
    Tendsto (fun k => ∑ j ∈ Finset.range (⌊T * Nk k ^ 2⌋₊ + 1),
        (Nk k ^ 2)⁻¹ * omegaPair (Nk k) (w k) (fun x => ψ ((j : ℝ) / Nk k ^ 2, x)))
      atTop (𝓝 (∫ t in Set.Ico 0 T, ∫ x, ψ (t, x) ∂μ)) := by
  have hN : ∀ k, 0 < Nk k := fun k => lt_of_lt_of_le one_pos (h1 k)
  have hN2 : ∀ k, 0 < Nk k ^ 2 := fun k => pow_pos (hN k) 2
  set K : Set E4 := Prod.snd '' tsupport ψ with hKdef
  have hK : IsCompact K := hψs.isCompact.image continuous_snd
  have hzero : ∀ t : ℝ, ∀ z ∉ K, ψ (t, z) = 0 := by
    intro t z hz
    by_contra h
    exact hz ⟨(t, z), subset_tsupport _ h, rfl⟩
  obtain ⟨η, hη1, -, hηs, hη01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  have hηz : ∀ z ∉ tsupport η, η z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hηc : IsCompact (tsupport η) := hηs
  obtain ⟨M, hM⟩ := hψs.exists_bound_of_continuous hψ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0))
  have hA := hconv η η.continuous hηs
  obtain ⟨C, hC⟩ := hA.bddAbove_range
  have hC' : ∀ k, omegaPair (Nk k) (w k) η ≤ C := fun k => hC ⟨k, rfl⟩
  have hC0 : 0 ≤ C := by
    refine le_trans ?_ (hC' 0)
    unfold omegaPair
    exact mul_nonneg (inv_nonneg.2 (sq_nonneg _))
      (tsum_nonneg fun x => mul_nonneg (hw 0 x) (hη01 _).1)
  set F : ℕ → ℝ → ℝ := fun k t => omegaPair (Nk k) (w k) (fun x => ψ (t, x)) with hFdef
  have hslice : ∀ t : ℝ, Continuous (fun x => ψ (t, x)) ∧
      HasCompactSupport (fun x => ψ (t, x)) := fun t =>
    ⟨by fun_prop, HasCompactSupport.intro hK (hzero t)⟩
  have hbound : ∀ z : ℝ × E4, |ψ z| ≤ M * η z.2 := by
    rintro ⟨t, x⟩
    by_cases hx : x ∈ K
    · rw [hη1 hx, Pi.one_apply, mul_one]
      exact (Real.norm_eq_abs _).symm.le.trans (hM _)
    · rw [hzero t x hx, abs_zero]
      exact mul_nonneg hM0 (hη01 _).1
  have hFb : ∀ k t, |F k t| ≤ M * C := by
    intro k t
    have h := E03_domination_omega_close (hN k) hK hηc (hw k) (φ := fun x => ψ (t, x))
      (ψ := fun _ => 0) (η := η) (hzero t) (fun _ _ => rfl) hηz M
      (fun x => by rw [sub_zero]; exact hbound (t, x))
    have h0 : omegaPair (Nk k) (w k) (fun _ => (0 : ℝ)) = 0 := by simp [omegaPair]
    rw [h0, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hC' k) hM0)
  have hcc : ∀ (t : ℝ) (s : ℕ → ℝ), Tendsto s atTop (𝓝 t) →
      Tendsto (fun k => F k (s k)) atTop (𝓝 (∫ x, ψ (t, x) ∂μ)) := by
    intro t s hs
    have hFt := hconv _ (hslice t).1 (hslice t).2
    have hd : Tendsto (fun k => F k (s k) - F k t) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hCp : 0 < C + 1 := by linarith
      have hu := hψs.uniformContinuous_of_continuous hψ
      rw [Metric.uniformContinuous_iff] at hu
      obtain ⟨δ, hδ, hu⟩ := hu (ε / (2 * (C + 1))) (div_pos hε (by positivity))
      filter_upwards [Metric.tendsto_nhds.1 hs δ hδ] with k hk
      have h := E03_domination_omega_close (hN k) hK hηc (hw k) (φ := fun x => ψ (s k, x))
        (ψ := fun x => ψ (t, x)) (η := η) (hzero (s k)) (hzero t) hηz (ε / (2 * (C + 1)))
        (fun x => by
          by_cases hx : x ∈ K
          · rw [hη1 hx, Pi.one_apply, mul_one, ← Real.dist_eq]
            refine (hu ?_).le
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact hk
          · rw [hzero _ x hx, hzero _ x hx, sub_zero, abs_zero]
            exact mul_nonneg (div_pos hε (by positivity)).le (hη01 _).1)
      rw [Real.dist_0_eq_abs]
      refine lt_of_le_of_lt (h.trans (mul_le_mul_of_nonneg_left
        ((hC' k).trans (le_add_of_nonneg_right zero_le_one)) (div_pos hε (by positivity)).le)) ?_
      have : ε / (2 * (C + 1)) * (C + 1) = ε / 2 := by
        field_simp
      rw [this]
      linarith
    have h2 := hd.add hFt
    rw [zero_add] at h2
    exact h2.congr fun k => sub_add_cancel _ _
  -- the sum as an integral of a step function
  set J : ℕ → ℕ := fun k => ⌊T * Nk k ^ 2⌋₊ with hJdef
  set g : ℕ → ℝ → ℝ := fun k => (Set.Ico 0 (((J k : ℝ) + 1) / Nk k ^ 2)).indicator
    (fun t => F k ((⌊t * Nk k ^ 2⌋₊ : ℝ) / Nk k ^ 2)) with hgdef
  have hmesh : ∀ (k : ℕ) (j : ℕ) (t : ℝ), t ∈ Set.Ico ((j : ℝ) / Nk k ^ 2) (((j : ℝ)
      + 1) / Nk k ^ 2)
      ↔ 0 ≤ t ∧ ⌊t * Nk k ^ 2⌋₊ = j := by
    intro k j t
    rw [Set.mem_Ico, div_le_iff₀ (hN2 k), lt_div_iff₀ (hN2 k)]
    constructor
    · rintro ⟨ha, hb⟩
      have h0 : 0 ≤ t * Nk k ^ 2 := (Nat.cast_nonneg j).trans ha
      exact ⟨nonneg_of_mul_nonneg_left h0 (hN2 k), (Nat.floor_eq_iff h0).2 ⟨ha, hb⟩⟩
    · rintro ⟨ht, hf⟩
      exact (Nat.floor_eq_iff (mul_nonneg ht (hN2 k).le)).1 hf
  have hstep : ∀ k t, g k t = ∑ j ∈ Finset.range (J k + 1),
      (Set.Ico ((j : ℝ) / Nk k ^ 2) (((j : ℝ) + 1) / Nk k ^ 2)).indicator
        (fun _ => F k ((j : ℝ) / Nk k ^ 2)) t := by
    intro k t
    by_cases ht : t ∈ Set.Ico 0 (((J k : ℝ) + 1) / Nk k ^ 2)
    · have ht0 : 0 ≤ t := ht.1
      have hlt : ⌊t * Nk k ^ 2⌋₊ < J k + 1 := by
        rw [Nat.floor_lt (mul_nonneg ht0 (hN2 k).le)]
        have := (lt_div_iff₀ (hN2 k)).1 ht.2
        exact_mod_cast this
      simp only [hgdef, Set.indicator_of_mem ht]
      rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 hlt)]
      · rw [Set.indicator_of_mem ((hmesh k _ t).2 ⟨ht0, rfl⟩)]
      · intro j _ hj
        refine Set.indicator_of_notMem (fun h => hj ?_) _
        exact ((hmesh k j t).1 h).2.symm
    · simp only [hgdef, Set.indicator_of_notMem ht]
      refine (Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (fun h => ht ?_) _).symm
      have h' := (hmesh k j t).1 h
      refine ⟨h'.1, lt_of_lt_of_le h.2 (div_le_div_of_nonneg_right ?_ (hN2 k).le)⟩
      have : j ≤ J k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      exact_mod_cast Nat.succ_le_succ this
  have hint : ∀ k, ∫ t, g k t = ∑ j ∈ Finset.range (J k + 1),
      (Nk k ^ 2)⁻¹ * F k ((j : ℝ) / Nk k ^ 2) := by
    intro k
    rw [integral_congr_ae (Eventually.of_forall (hstep k)), integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hN2 k).le),
        smul_eq_mul]
      congr 1
      rw [← sub_div, add_sub_cancel_left, one_div]
    · intro j _
      exact (integrable_indicator_iff measurableSet_Ico).2
        (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  have hinv : Tendsto (fun k => (Nk k ^ 2)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp hNk).inv_tendsto_atTop
  have hright : ∀ k, ((J k : ℝ) + 1) / Nk k ^ 2 ≤ T + (Nk k ^ 2)⁻¹ := by
    intro k
    have hJ : (J k : ℝ) ≤ T * Nk k ^ 2 := Nat.floor_le (mul_nonneg hT.le (hN2 k).le)
    rw [add_div, one_div]
    refine add_le_add ((div_le_iff₀ (hN2 k)).2 hJ) le_rfl
  have hleft : ∀ k, T < ((J k : ℝ) + 1) / Nk k ^ 2 := by
    intro k
    rw [lt_div_iff₀ (hN2 k)]
    exact Nat.lt_floor_add_one _
  have hdct : Tendsto (fun k => ∫ t, g k t) atTop
      (𝓝 (∫ t, (Set.Ico 0 T).indicator (fun t => ∫ x, ψ (t, x) ∂μ) t)) := by
    refine tendsto_integral_of_dominated_convergence
      ((Set.Icc 0 (T + 1)).indicator fun _ => M * C) (fun k => ?_) ?_ (fun k => ?_) ?_
    · refine (Measurable.indicator ?_ measurableSet_Ico).aestronglyMeasurable
      exact (measurable_from_nat (f := fun n : ℕ => F k ((n : ℝ) / Nk k ^ 2))).comp
        (Nat.measurable_floor.comp (measurable_id.mul_const _))
    · exact (integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    · refine Eventually.of_forall fun t => ?_
      by_cases ht : t ∈ Set.Ico 0 (((J k : ℝ) + 1) / Nk k ^ 2)
      · have hN1 : (Nk k ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (h1 k))
        have ht' : t ∈ Set.Icc 0 (T + 1) :=
          ⟨ht.1, ht.2.le.trans ((hright k).trans (add_le_add le_rfl hN1))⟩
        simp only [hgdef, Set.indicator_of_mem ht, Set.indicator_of_mem ht']
        exact (Real.norm_eq_abs _).le.trans (hFb k _)
      · simp only [hgdef, Set.indicator_of_notMem ht, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => mul_nonneg hM0 hC0) _
    · have hne : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t htT
      by_cases ht0 : 0 ≤ t
      swap
      · have hz : ∀ k, g k t = 0 := fun k => by
          simp only [hgdef]
          exact Set.indicator_of_notMem (fun h => ht0 h.1) _
        rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ico 0 T => ht0 h.1)]
        simp [hz]
      rcases lt_or_gt_of_ne htT with h | h
      · have hmem : ∀ k, t ∈ Set.Ico 0 (((J k : ℝ) + 1) / Nk k ^ 2) :=
          fun k => ⟨ht0, h.trans (hleft k)⟩
        rw [Set.indicator_of_mem (show t ∈ Set.Ico 0 T from ⟨ht0, h⟩)]
        have hs : Tendsto (fun k => (⌊t * Nk k ^ 2⌋₊ : ℝ) / Nk k ^ 2) atTop (𝓝 t) :=
          (tendsto_nat_floor_mul_div_atTop ht0).comp
            ((tendsto_pow_atTop two_ne_zero).comp hNk)
        refine (hcc t _ hs).congr fun k => ?_
        simp only [hgdef, Set.indicator_of_mem (hmem k)]
      · rw [Set.indicator_of_notMem (fun h' : t ∈ Set.Ico 0 T => lt_asymm h h'.2)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hinv.eventually (gt_mem_nhds (sub_pos.2 h))] with k hk
        simp only [hgdef]
        refine (Set.indicator_of_notMem (fun h' => ?_) _).symm
        have := h'.2.trans_le (hright k)
        linarith
  rw [integral_indicator measurableSet_Ico] at hdct
  exact hdct.congr hint

/-- A locally finite measure is below another if it is so on the continuous compactly
supported functions with values in `[0, 1]`. -/
private lemma E03_domination_le {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (γ ρ : Measure X) [IsLocallyFiniteMeasure γ]
    [IsLocallyFiniteMeasure ρ]
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      ∫ x, f x ∂γ ≤ ∫ x, f x ∂ρ) : γ ≤ ρ := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [hA.measure_eq_iSup_isCompact γ]
  refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => ?_
  refine le_trans ?_ (measure_mono hKA)
  rw [K.measure_eq_iInf_isOpen ρ]
  refine le_iInf fun U => le_iInf fun hKU => le_iInf fun hU => ?_
  rcases eq_or_ne (ρ U) ∞ with htop | htop
  · rw [htop]
    exact le_top
  obtain ⟨f, hf1, hf0, hfs, hf01⟩ := exists_continuous_one_zero_of_isCompact hK
    hU.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 hKU)
  have hfγ : Integrable f γ := f.continuous.integrable_of_hasCompactSupport hfs
  have hfρ : Integrable f ρ := f.continuous.integrable_of_hasCompactSupport hfs
  have h1 : γ.real K ≤ ∫ x, f x ∂γ := by
    rw [← integral_indicator_one hK.measurableSet]
    refine integral_mono ((integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const hK.measure_lt_top.ne)) hfγ fun x => ?_
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, hf1 hx]
    · rw [Set.indicator_of_notMem hx]
      exact (hf01 x).1
  have h2 : ∫ x, f x ∂ρ ≤ ρ.real U := by
    rw [← integral_indicator_one hU.measurableSet]
    refine integral_mono hfρ ((integrable_indicator_iff hU.measurableSet).2
      (integrableOn_const htop)) fun x => ?_
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      exact (hf01 x).2
    · rw [Set.indicator_of_notMem hx, hf0 hx]
      exact le_rfl
  have h3 := h1.trans ((h f f.continuous hfs hf01).trans h2)
  exact (ENNReal.toReal_le_toReal hK.measure_lt_top.ne htop).1 h3

/-- Positive functionals on `C_c` which are eventually bounded on every cutoff have a
convergent subsequence. -/
private lemma E03_domination_compact {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (x0 : X) (Λ : ℕ → C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ k (f : C_c(X, ℝ)), (∀ x, 0 ≤ f x) → 0 ≤ Λ k f)
    (hbdd : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) → ∃ C, ∀ k, Λ k f ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ f : C_c(X, ℝ), ∃ l, Tendsto (fun k => Λ (σ k) f) atTop (𝓝 l) := by
  -- cutoffs
  have hcut : ∀ n : ℕ, ∃ η : C_c(X, ℝ), (∀ x, 0 ≤ η x) ∧
      ∀ x ∈ Metric.closedBall x0 (n : ℝ), η x = 1 := by
    intro n
    obtain ⟨η, h1, -, hs, h01⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_closedBall x0 (n : ℝ)) isClosed_empty (Set.disjoint_empty _)
    exact ⟨⟨η, hs⟩, fun x => (h01 x).1, fun x hx => h1 hx⟩
  choose η hη0 hη1 using hcut
  choose Cn hCn using fun n => hbdd (η n) (hη0 n)
  have hclose : ∀ (n k : ℕ) (f g : C_c(X, ℝ)) (ε : ℝ), 0 ≤ ε →
      (∀ x, |f x - g x| ≤ ε * η n x) → |Λ k f - Λ k g| ≤ ε * Cn n := by
    intro n k f g ε hε h
    have h1 := hpos k (ε • η n - (f - g)) (fun x => by
      have := (abs_le.1 (h x)).2
      simpa using this)
    have h2 := hpos k (ε • η n + (f - g)) (fun x => by
      have := (abs_le.1 (h x)).1
      simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply,
        CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply]
      linarith)
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at h1 h2
    have h3 : ε * Λ k (η n) ≤ ε * Cn n := mul_le_mul_of_nonneg_left (hCn n k) hε
    rw [abs_le]
    constructor <;> linarith
  -- a countable family which is dense among the functions supported in a ball
  have hdense : ∀ n : ℕ, ∃ D : Set C_c(X, ℝ), D.Countable ∧
      (∀ d ∈ D, ∀ x ∉ Metric.closedBall x0 (n : ℝ), d x = 0) ∧
      ∀ f : C_c(X, ℝ), (∀ x ∉ Metric.closedBall x0 (n : ℝ), f x = 0) → ∀ ε > (0 : ℝ),
        ∃ d ∈ D, ∀ x, |f x - d x| ≤ ε := by
    intro n
    set Q : Set X := Metric.closedBall x0 (n : ℝ)
    have : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_closedBall x0 (n : ℝ))
    set V : Set C_c(X, ℝ) := {f | ∀ x ∉ Q, f x = 0}
    set res : V → C(Q, ℝ) := fun f => (f.1 : C(X, ℝ)).restrict Q with hres
    obtain ⟨c, hc, hcd⟩ := TopologicalSpace.exists_countable_dense (Set.range res)
    choose pre hpre using fun y : Set.range res => y.2
    refine ⟨(fun y => (pre y).1) '' c, hc.image _, ?_, ?_⟩
    · rintro d ⟨y, -, rfl⟩ x hx
      exact (pre y).2 x hx
    · intro f hf ε hε
      obtain ⟨y, hy, hyc⟩ := Metric.dense_iff.1 hcd ⟨res ⟨f, hf⟩, Set.mem_range_self _⟩ ε hε
      refine ⟨(pre y).1, ⟨y, hyc, rfl⟩, fun x => ?_⟩
      by_cases hx : x ∈ Q
      · have h1 : dist (res (pre y)) (res ⟨f, hf⟩) < ε := by
          rw [hpre y]
          exact Metric.mem_ball.1 hy
        have h2 := (ContinuousMap.dist_apply_le_dist (f := res (pre y))
          (g := res ⟨f, hf⟩) ⟨x, hx⟩).trans h1.le
        rw [dist_comm, Real.dist_eq] at h2
        exact h2
      · rw [hf x hx, (pre y).2 x hx, sub_zero, abs_zero]
        exact hε.le
  choose D hDc hDs hDd using hdense
  set E : Set C_c(X, ℝ) := ⋃ n, D n with hE
  have : Countable E := (Set.countable_iUnion hDc).to_subtype
  have hEb : ∀ d : E, ∃ b, ∀ k, |Λ k d.1| ≤ b := by
    rintro ⟨d, hd⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hd
    obtain ⟨M, hM⟩ := d.hasCompactSupport.exists_bound_of_continuous d.continuous
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x0)
    refine ⟨M * Cn n, fun k => ?_⟩
    have := hclose n k d 0 M hM0 (fun x => by
      rw [CompactlySupportedContinuousMap.coe_zero, Pi.zero_apply, sub_zero]
      by_cases hx : x ∈ Metric.closedBall x0 (n : ℝ)
      · rw [hη1 n x hx, mul_one]
        exact (Real.norm_eq_abs _).symm.le.trans (hM x)
      · rw [hDs n d hn x hx, abs_zero]
        exact mul_nonneg hM0 (hη0 n x))
    simpa using this
  choose b hb using hEb
  have hK : IsCompact (Set.pi Set.univ fun d : E => Set.Icc (-b d) (b d)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨a, -, σ, hσ, ha⟩ := hK.tendsto_subseq (x := fun k (d : E) => Λ k d.1)
    (fun k d _ => abs_le.1 (hb d k))
  refine ⟨σ, hσ, fun f => cauchySeq_tendsto_of_complete ?_⟩
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall x0
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have hf : ∀ x ∉ Metric.closedBall x0 (n : ℝ), f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (Metric.closedBall_subset_closedBall hn (hR h))
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hC0 : 0 ≤ Cn n := (hpos 0 _ (hη0 n)).trans (hCn n 0)
  have hε' : 0 < ε / (4 * (Cn n + 1)) := div_pos hε (by positivity)
  obtain ⟨d, hd, hfd⟩ := hDd n f hf _ hε'
  have hdE : d ∈ E := Set.mem_iUnion.2 ⟨n, hd⟩
  have hfd' : ∀ k, |Λ k f - Λ k d| ≤ ε / 4 := by
    intro k
    refine (hclose n k f d _ hε'.le fun x => ?_).trans ?_
    · by_cases hx : x ∈ Metric.closedBall x0 (n : ℝ)
      · rw [hη1 n x hx, mul_one]
        exact hfd x
      · rw [hf x hx, hDs n d hd x hx, sub_zero, abs_zero]
        exact mul_nonneg hε'.le (hη0 n x)
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  have hdc : CauchySeq fun k => Λ (σ k) d :=
    ((tendsto_pi_nhds.1 ha) ⟨d, hdE⟩).cauchySeq
  obtain ⟨N0, hN0⟩ := Metric.cauchySeq_iff.1 hdc (ε / 4) (by positivity)
  refine ⟨N0, fun p hp q hq => ?_⟩
  have h1 := abs_le.1 (hfd' (σ p))
  have h2 := abs_le.1 (hfd' (σ q))
  have h3 := hN0 p hp q hq
  rw [Real.dist_eq, abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem E03_domination_holds : E03_domination := by
  intro Nk hNk h1 μ hμ w hw hconv r hr T hT
  have hN : ∀ k, 0 < Nk k := fun k => lt_of_lt_of_le one_pos (h1 k)
  set S : Set (ℝ × E4) := Set.Icc 0 T ×ˢ Set.univ with hS
  have hSc : IsClosed S := isClosed_Icc.prod isClosed_univ
  -- the measure `dt ⊗ μ` on `[0, T]`
  have hρ : (timeSpace μ).restrict S = (volume.restrict (Set.Icc 0 T)).prod μ := by
    unfold timeSpace
    rw [hS, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.2 (Set.Icc_subset_Ici_self)]
  -- pointwise facts on the lattice pairings
  have hslice : ∀ (ψ : ℝ × E4 → ℝ), HasCompactSupport ψ → ∃ K : Set E4, IsCompact K ∧
      ∀ t : ℝ, ∀ z ∉ K, ψ (t, z) = 0 := by
    intro ψ hψ
    refine ⟨Prod.snd '' tsupport ψ, hψ.isCompact.image continuous_snd, fun t z hz => ?_⟩
    by_contra h
    exact hz ⟨(t, z), subset_tsupport _ h, rfl⟩
  have hsum : ∀ (k j : ℕ) (ψ : ℝ × E4 → ℝ), HasCompactSupport ψ → ∀ t : ℝ,
      Summable fun x : Z4 => r k j x * ψ (t, (Nk k)⁻¹ • toE x) := by
    intro k j ψ hψ t
    obtain ⟨K, hK, h0⟩ := hslice ψ hψ
    exact E03_domination_summable (hN k) hK (r k j) (fun z => ψ (t, z)) (h0 t)
  have hγ0 : ∀ (k J : ℕ) (ψ : ℝ × E4 → ℝ), (∀ q, 0 ≤ ψ q) → 0 ≤ gammaPair (Nk k) J (r k) ψ := by
    intro k J ψ hψ
    unfold gammaPair
    exact mul_nonneg (inv_nonneg.2 (pow_nonneg (hN k).le 4)) (Finset.sum_nonneg fun j _ =>
      tsum_nonneg fun x => mul_nonneg (hr k j x).1 (hψ _))
  have hγle : ∀ (k : ℕ) (ψ : ℝ × E4 → ℝ), HasCompactSupport ψ → (∀ q, 0 ≤ ψ q) →
      gammaPair (Nk k) ⌊T * Nk k ^ 2⌋₊ (r k) ψ ≤
        ∑ j ∈ Finset.range (⌊T * Nk k ^ 2⌋₊ + 1),
          (Nk k ^ 2)⁻¹ * omegaPair (Nk k) (w k) (fun x => ψ ((j : ℝ) / Nk k ^ 2, x)) := by
    intro k ψ hψ hψ0
    obtain ⟨K, hK, h0⟩ := hslice ψ hψ
    unfold gammaPair omegaPair
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h4 : (Nk k ^ 4)⁻¹ = (Nk k ^ 2)⁻¹ * (Nk k ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    rw [h4, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _)))
      (inv_nonneg.2 (sq_nonneg _))
    exact (hsum k j ψ hψ _).tsum_le_tsum
      (fun x => mul_le_mul_of_nonneg_right (hr k j x).2 (hψ0 _))
      (E03_domination_summable (hN k) hK (w k) (fun z => ψ ((j : ℝ) / Nk k ^ 2, z)) (h0 _))
  constructor
  · -- existence of a limit along a subsequence
    let Λ : ℕ → C_c(ℝ × E4, ℝ) →ₗ[ℝ] ℝ := fun k =>
      { toFun := fun f => gammaPair (Nk k) ⌊T * Nk k ^ 2⌋₊ (r k) (⇑f)
        map_add' := fun f g => by
          unfold gammaPair
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← (hsum k j f f.hasCompactSupport _).tsum_add (hsum k j g g.hasCompactSupport _)]
          exact tsum_congr fun x => by simp [mul_add]
        map_smul' := fun c f => by
          unfold gammaPair
          rw [RingHom.id_apply, smul_eq_mul, mul_left_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← tsum_mul_left]
          exact tsum_congr fun x => by
            simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
            ring }
    have hΛ : ∀ k (f : C_c(ℝ × E4, ℝ)),
        Λ k f = gammaPair (Nk k) ⌊T * Nk k ^ 2⌋₊ (r k) (⇑f) := fun _ _ => rfl
    have hbdd : ∀ f : C_c(ℝ × E4, ℝ), (∀ q, 0 ≤ f q) → ∃ C, ∀ k, Λ k f ≤ C := by
      intro f hf
      have h := E03_domination_riemann hNk h1 μ hw hconv hT f.continuous f.hasCompactSupport
      obtain ⟨C, hC⟩ := h.bddAbove_range
      exact ⟨C, fun k => (hΛ k f).le.trans ((hγle k f f.hasCompactSupport hf).trans
        (hC ⟨k, rfl⟩))⟩
    have hpos : ∀ k (f : C_c(ℝ × E4, ℝ)), (∀ q, 0 ≤ f q) → 0 ≤ Λ k f := fun k f hf => by
      rw [hΛ]
      exact hγ0 k _ f hf
    obtain ⟨σ, hσ, hlim⟩ := E03_domination_compact (0 : ℝ × E4) Λ hpos hbdd
    choose l hl using hlim
    let L : C_c(ℝ × E4, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := l
        map_add' := fun f g => tendsto_nhds_unique (hl (f + g))
          (by simpa only [map_add] using (hl f).add (hl g))
        map_smul' := fun c f => tendsto_nhds_unique (hl (c • f))
          (by simpa only [map_smul, RingHom.id_apply] using (hl f).const_smul c) }
    have hLpos : ∀ f, 0 ≤ f → 0 ≤ L f := fun f hf =>
      ge_of_tendsto' (hl f) fun k => hpos _ f fun q => hf q
    set Φ := PositiveLinearMap.mk₀ L hLpos with hΦ
    set γ := RealRMK.rieszMeasure Φ with hγ
    have hoff : γ Sᶜ = 0 := by
      rw [hSc.isOpen_compl.measure_eq_iSup_isCompact γ]
      refine le_antisymm (iSup_le fun K => iSup_le fun hKS => iSup_le fun hK => ?_) zero_le
      obtain ⟨f, hf1, hf0, hfs, hf01⟩ := exists_continuous_one_zero_of_isCompact hK hSc
        (Set.disjoint_left.2 fun q hq hqS => hKS hq hqS)
      set f' : C_c(ℝ × E4, ℝ) := ⟨f, hfs⟩ with hf'
      have h := RealRMK.rieszMeasure_le_of_eq_one Φ (f := f') (fun q => (hf01 q).1) hK
        (fun q hq => hf1 hq)
      have hz : ∀ k, Λ k f' = 0 := by
        intro k
        rw [hΛ]
        unfold gammaPair
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj => ?_)
        have hjS : ∀ x : Z4, f' ((j : ℝ) / Nk k ^ 2, (Nk k)⁻¹ • toE x) = 0 := by
          intro x
          refine hf0 ⟨⟨by positivity, ?_⟩, Set.mem_univ _⟩
          have h2 : 0 < Nk k ^ 2 := pow_pos (hN k) 2
          rw [div_le_iff₀ h2]
          exact (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans
            (Nat.floor_le (mul_nonneg hT.le h2.le))
        simp [hjS]
      have hΦ0 : Φ f' = 0 :=
        tendsto_nhds_unique (hl f') (by simp [hz])
      rw [hΦ0, ENNReal.ofReal_zero] at h
      exact h
    refine ⟨σ, hσ, γ, inferInstance, fun ψ hψ hψs => ?_⟩
    set f : C_c(ℝ × E4, ℝ) := ⟨⟨ψ, hψ⟩, hψs⟩ with hf
    have hae : ∀ᵐ q ∂γ, q ∈ S := mem_ae_iff.2 hoff
    have hint : ∫ q in S, ψ q ∂γ = l f := by
      rw [Measure.restrict_eq_self_of_ae_mem hae]
      exact RealRMK.integral_rieszMeasure Φ f
    change Tendsto _ _ (𝓝 (∫ q in S, ψ q ∂γ))
    rw [hint]
    exact (hl f).congr fun k => hΛ _ f
  · -- every limit is dominated
    intro σ hσ γ hγ htend
    rw [hρ]
    refine E03_domination_le _ _ fun f hf hfs hf01 => ?_
    have hlim := htend f hf hfs
    have hNσ : Tendsto (Nk ∘ σ) atTop atTop := hNk.comp hσ.tendsto_atTop
    have hR := E03_domination_riemann hNσ (fun k => h1 (σ k)) μ (w := w ∘ σ)
      (fun k x => hw (σ k) x) (fun φ hφ hφs => (hconv φ hφ hφs).comp hσ.tendsto_atTop) hT hf hfs
    have hle := le_of_tendsto_of_tendsto' hlim hR fun k => hγle (σ k) f hfs fun q => (hf01 q).1
    have hfint : Integrable f ((volume.restrict (Set.Icc 0 T)).prod μ) := by
      rw [← hρ]
      unfold timeSpace
      exact (hf.integrable_of_hasCompactSupport hfs).restrict
    refine hle.trans_eq ?_
    rw [integral_prod _ hfint, integral_Icc_eq_integral_Ico]

end D4
