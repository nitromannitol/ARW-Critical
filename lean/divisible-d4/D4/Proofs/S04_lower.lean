/-
S04: `K_t(0)` is bounded below for `t ≥ 1`.  For large `t` a small cube of frequencies
gives the bound; on a compact range of `t` it is continuity and positivity.
-/
import D4.Proofs.Shared.KernelBasic

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- A cube of `ℝ⁴`. -/
private def S04_cube (l r : ℝ) : Set E4 := {ξ | ∀ i, ξ i ∈ Set.Icc l r}

private lemma S04_volume (l r : ℝ) (hlr : l ≤ r) :
    volume (S04_cube l r) = ENNReal.ofReal ((r - l) ^ 4) := by
  have h : S04_cube l r = (WithLp.ofLp : E4 → Fin 4 → ℝ) ⁻¹'
      (Set.univ.pi fun _ => Set.Icc l r) := by
    ext ξ
    simp only [S04_cube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
  rw [h, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (sub_nonneg.2 hlr)]

/-- On the cube `[l, r]⁴` the angle lies in `[l, r]`. -/
private lemma S04_theta (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ Real.pi) (ξ : E4)
    (hξ : ξ ∈ S04_cube l r) : l ≤ theta ξ ∧ theta ξ ≤ r := by
  have hlr : l ≤ r := (hξ 0).1.trans (hξ 0).2
  have hc : ∀ i : Fin 4, Real.cos r ≤ Real.cos (ξ i) ∧ Real.cos (ξ i) ≤ Real.cos l := by
    intro i
    have h1 := (hξ i).1
    have h2 := (hξ i).2
    exact ⟨Real.cos_le_cos_of_nonneg_of_le_pi (hl.trans h1) hr h2,
      Real.cos_le_cos_of_nonneg_of_le_pi hl (h2.trans hr) h1⟩
  have h1 : Real.cos r ≤ lam ξ := by
    have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => (hc i).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    unfold lam
    push_cast at this
    linarith
  have h2 : lam ξ ≤ Real.cos l := by
    have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => (hc i).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    unfold lam
    push_cast at this
    linarith
  constructor
  · have := Real.arccos_le_arccos h2
    rwa [Real.arccos_cos hl (hlr.trans hr)] at this
  · have := Real.arccos_le_arccos h1
    rwa [Real.arccos_cos (hl.trans hlr) hr] at this

theorem S04_lower_holds (h1 : S03_origin) : S04_lower := by
  intro χ h
  have hp := Real.pi_pos
  -- an interval on which `χ` is bounded below
  obtain ⟨u, hu, hχu⟩ := kb_point χ h
  have hopen : IsOpen {v : ℝ | χ u / 2 < χ v} := isOpen_lt continuous_const χ.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen u (show χ u / 2 < χ u by linarith)
  set δ : ℝ := min (ε / 2) (u / 2) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) (half_pos hu)
  set a : ℝ := u - δ with ha
  set b : ℝ := u + δ with hb
  have ha0 : 0 < a := by
    have : δ ≤ u / 2 := min_le_right _ _
    rw [ha]; linarith
  have hab : a < b := by rw [ha, hb]; linarith
  have hb0 : 0 < b := ha0.trans hab
  have hχ : ∀ v ∈ Set.Icc a b, χ u / 2 ≤ χ v := by
    intro v hv
    have hd : v ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have h2 : δ ≤ ε / 2 := min_le_left _ _
      have h3 := hv.1
      have h4 := hv.2
      rw [ha] at h3
      rw [hb] at h4
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    exact le_of_lt (hball hd)
  set T : ℝ := max 1 (b / Real.pi) with hT
  have h4 := kb_moment χ h 4
  have h2 := kb_moment χ h 2
  have hν : 0 < nuStar := by unfold nuStar; positivity
  -- large `t`
  set c1 : ℝ := ((2 * Real.pi) ^ 4)⁻¹ *
    (4 * nuStar ^ 2 / moment χ 4 * (χ u / 2) * (b - a) ^ 4) with hc1
  have hc10 : 0 < c1 := by
    rw [hc1]
    have : 0 < b - a := sub_pos.2 hab
    positivity
  have hlarge : ∀ t : ℝ, T ≤ t → c1 ≤ Klat χ t 0 := by
    intro t ht
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht0 : 0 < t := by linarith
    have hbt : b / t ≤ Real.pi := by
      have h5 : b / Real.pi ≤ t := (le_max_right _ _).trans ht
      rw [div_le_iff₀ ht0]
      rw [div_le_iff₀ hp] at h5
      linarith
    have hat : a / t ≤ b / t := div_le_div_of_nonneg_right hab.le ht0.le
    have hint : IntegrableOn (fun ξ => Khat χ t ξ) torusBox :=
      (kb_Khat_continuous χ h t ht0).continuousOn.integrableOn_compact kb_torus_compact
    have hsub : S04_cube (a / t) (b / t) ⊆ torusBox := by
      intro ξ hξ i
      have h5 := (hξ i).1
      have h6 := (hξ i).2
      have h7 : 0 ≤ a / t := div_nonneg ha0.le ht0.le
      exact ⟨by linarith, h6.trans hbt⟩
    have hm : MeasurableSet (S04_cube (a / t) (b / t)) := by
      have : S04_cube (a / t) (b / t) =
          ⋂ i : Fin 4, (fun ξ : E4 => ξ i) ⁻¹' Set.Icc (a / t) (b / t) := by
        ext ξ; simp [S04_cube]
      rw [this]
      exact MeasurableSet.iInter fun i =>
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).measurableSet
    set m : ℝ := 4 * nuStar ^ 2 * (t ^ 4 / moment χ 4) * (χ u / 2) with hmdef
    have hpt : ∀ ξ ∈ S04_cube (a / t) (b / t), m ≤ Khat χ t ξ := by
      intro ξ hξ
      obtain ⟨h5, h6⟩ := S04_theta _ _ (div_nonneg ha0.le ht0.le) hbt ξ hξ
      have h7 : t * theta ξ ∈ Set.Icc a b := by
        rw [div_le_iff₀ ht0] at h5
        rw [le_div_iff₀ ht0] at h6
        exact ⟨by linarith, by linarith⟩
      have h8 : χ u / 2 ≤ kbS χ t ξ := by
        refine le_trans ?_ ((kb_S_summable χ h.nonneg t ht0 ξ).le_tsum 0 fun i _ => h.nonneg _)
        simpa using hχ _ h7
      rw [kb_Khat, hmdef]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) h8 (by positivity)
        (kb_factor_pos χ h t ht0).le
      exact le_add_of_nonneg_right (by positivity)
    have hfin : volume (S04_cube (a / t) (b / t)) ≠ ⊤ := by
      rw [S04_volume _ _ hat]; exact ENNReal.ofReal_ne_top
    have hI : m * ((b - a) / t) ^ 4 ≤ ∫ ξ in torusBox, Khat χ t ξ := by
      have h5 : ∫ _ in S04_cube (a / t) (b / t), m ≤
          ∫ ξ in S04_cube (a / t) (b / t), Khat χ t ξ :=
        setIntegral_mono_on (integrableOn_const hfin) (hint.mono_set hsub) hm hpt
      have h6 : ∫ ξ in S04_cube (a / t) (b / t), Khat χ t ξ ≤ ∫ ξ in torusBox, Khat χ t ξ :=
        setIntegral_mono_set hint
          (Eventually.of_forall fun ξ => kb_Khat_nonneg χ h t ht0 ξ) hsub.eventuallyLE
      rw [setIntegral_const, smul_eq_mul, measureReal_def, S04_volume _ _ hat,
        ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.2 hat) 4)] at h5
      have h7 : b / t - a / t = (b - a) / t := by ring
      rw [h7, mul_comm] at h5
      exact h5.trans h6
    rw [kb_Klat_zero, hc1]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hI) (by positivity)
    rw [hmdef]
    field_simp
  -- the compact range
  have hcont : Continuous fun t : ℝ => Klat χ (max t 1) 0 := by
    simp only [kb_Klat_zero]
    exact continuous_const.mul
      (continuous_parametric_integral_of_continuous
        (f := fun t ξ => Khat χ (max t 1) ξ) (kb_Khat_continuous_max χ h) kb_torus_compact)
  obtain ⟨t0, ht0, hmin⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := T)).exists_isMinOn
    (Set.nonempty_Icc.2 (le_max_left _ _)) hcont.continuousOn
  have ht0pos : 0 < Klat χ (max t0 1) 0 :=
    ((h1 χ h).1 _ (lt_of_lt_of_le one_pos (le_max_right _ _))).1
  refine ⟨min c1 (Klat χ (max t0 1) 0), lt_min hc10 ht0pos, fun t ht => ?_⟩
  rcases le_total t T with hc | hc
  · have h5 : Klat χ (max t0 1) 0 ≤ Klat χ (max t 1) 0 := hmin ⟨ht, hc⟩
    rw [max_eq_left ht] at h5
    exact (min_le_right _ _).trans h5
  · exact (min_le_left _ _).trans (hlarge t hc)

end D4
