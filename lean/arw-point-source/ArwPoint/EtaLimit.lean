/-
Weak limits of occupations: along a subsequence, the rescaled occupations of the boxes of half
side `A R` converge weakly on the cube of half side `A` to a density with values in `[0, 1]`.
The occupations are written as step functions, which are bounded in `L²` of a fixed bounded set,
and a weakly convergent subsequence is taken there.
-/
import ArwPoint.EtaCells

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical InnerProductSpace

namespace ArwPoint

variable {d : ℕ}

/-! ### Weak compactness -/

/-- A bounded sequence in a separable Hilbert space has a weakly convergent subsequence. -/
private lemma exists_weak_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (f : ℕ → H) (C : ℝ)
    (hf : ∀ k, ‖f k‖ ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ F : H, ∀ g : H,
      Tendsto (fun k => ⟪f (ψ k), g⟫_ℝ) atTop (𝓝 ⟪F, g⟫_ℝ) := by
  let w : ℕ → WeakDual ℝ H := fun k =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (f k))
  have hw : ∀ k, w k ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ H) C := by
    intro k
    simp only [w, Set.mem_preimage, mem_closedBall_zero_iff]
    rw [show WeakDual.toStrongDual (StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (f k)))
      = InnerProductSpace.toDual ℝ H (f k) from rfl, LinearIsometryEquiv.norm_map]
    exact hf k
  obtain ⟨a, _, ψ, hψ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 C hw
  refine ⟨ψ, hψ, (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual a), fun g => ?_⟩
  have h := ((WeakDual.eval_continuous g).tendsto a).comp hlim
  rw [InnerProductSpace.toDual_symm_apply]
  exact h

/-! ### The limit -/

theorem EtaLimit_holds : EtaLimit := by
  intro d A hA R η hR
  -- a bounded box which contains the cube
  set K : Set (E d) := WithLp.ofLp ⁻¹' Set.univ.pi fun _ : Fin d => Set.Icc (-A) A with hK
  have hKm : MeasurableSet K := by
    have : Measurable (WithLp.ofLp : E d → Fin d → ℝ) := by fun_prop
    exact this (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  have hKfin : volume K < ⊤ := by
    rw [hK, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  set μ : Measure (E d) := volume.restrict K with hμ
  have : IsFiniteMeasure μ := ⟨by rwa [hμ, Measure.restrict_apply_univ]⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 μ) := by infer_instance
  -- the step functions in `L²`
  set s : ℕ → E d → ℝ := fun k => occStep (R k) ⌈A * R k⌉₊ (η k) with hs
  have hsmem : ∀ k, MemLp (s k) 2 μ := by
    intro k
    refine MemLp.of_bound (measurable_occStep _ _ _).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    have := occStep_mem (R k) ⌈A * R k⌉₊ (η k) x
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  set f : ℕ → Lp ℝ 2 μ := fun k => (hsmem k).toLp (s k) with hf
  have hnorm : ∀ k, ‖f k‖ ≤ (μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹).toReal * 1 := by
    intro k
    rw [hf, Lp.norm_toLp]
    refine (ENNReal.toReal_mono ?_ (eLpNorm_le_of_ae_bound (C := (1 : ℝ))
      (measurable_occStep _ _ _).aestronglyMeasurable (Eventually.of_forall fun x => ?_))).trans ?_
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (measure_ne_top _ _)) ENNReal.ofReal_ne_top
    · have := occStep_mem (R k) ⌈A * R k⌉₊ (η k) x
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]
      exact this.2
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_one]
  obtain ⟨ψ, hψ, F, hF⟩ := exists_weak_limit f _ hnorm
  -- integrals against square integrable functions converge
  have hweak : ∀ g : E d → ℝ, MemLp g 2 μ →
      Tendsto (fun k => ∫ x, s (ψ k) x * g x ∂μ) atTop (𝓝 (∫ x, F x * g x ∂μ)) := by
    intro g hg
    have e : ∀ h : Lp ℝ 2 μ, ⟪h, hg.toLp g⟫_ℝ = ∫ x, h x * g x ∂μ := by
      intro h
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
      simp [mul_comm]
    have h := hF (hg.toLp g)
    rw [e F] at h
    refine h.congr fun k => ?_
    rw [e]
    refine integral_congr_ae ?_
    filter_upwards [(hsmem (ψ k)).coeFn_toLp] with x hx
    rw [hf, hx]
  -- the limit has values in `[0, 1]`
  have hFm : Measurable (F : E d → ℝ) := (Lp.stronglyMeasurable F).measurable
  have hFi : Integrable (F : E d → ℝ) μ := (Lp.memLp F).integrable one_le_two
  have hset : ∀ S : Set (E d), MeasurableSet S →
      0 ≤ ∫ x in S, F x ∂μ ∧ ∫ x in S, F x ∂μ ≤ ∫ _ in S, (1 : ℝ) ∂μ := by
    intro S hS
    have hg : MemLp (S.indicator fun _ => (1 : ℝ)) 2 μ := (memLp_const 1).indicator hS
    have h := hweak _ hg
    have e : ∀ h : E d → ℝ, ∫ x, h x * S.indicator (fun _ => (1 : ℝ)) x ∂μ = ∫ x in S, h x ∂μ := by
      intro h
      rw [← integral_indicator hS]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ S <;> simp [hx]
    simp only [e] at h
    have hsi : ∀ k, Integrable (s k) μ := fun k => (hsmem k).integrable one_le_two
    refine ⟨ge_of_tendsto' h fun k => ?_, le_of_tendsto' h fun k => ?_⟩
    · exact integral_nonneg fun x => (occStep_mem _ _ _ x).1
    · exact integral_mono (hsi _).restrict (integrable_const _) fun x => (occStep_mem _ _ _ x).2
  have h0 : 0 ≤ᵐ[μ] (F : E d → ℝ) :=
    ae_nonneg_of_forall_setIntegral_nonneg hFi fun S hS _ => (hset S hS).1
  have h1 : (F : E d → ℝ) ≤ᵐ[μ] fun _ => (1 : ℝ) :=
    ae_le_of_forall_setIntegral_le hFi (integrable_const _) fun S hS _ => (hset S hS).2
  set ηb : E d → ℝ := fun x => max 0 (min 1 (F x)) with hηb
  have hηF : ηb =ᵐ[μ] (F : E d → ℝ) := by
    filter_upwards [h0, h1] with x hx0 hx1
    simp only [hηb, min_eq_right hx1]
    exact max_eq_right hx0
  refine ⟨ψ, hψ, ηb, measurable_const.max (measurable_const.min hFm),
    fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  intro φ hφ hφc hφA
  have hφK : ∀ x ∉ K, φ x = 0 := by
    intro x hx
    refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
    have hxA := hφA h
    rw [hK, Set.mem_preimage, Set.mem_univ_pi]
    intro i
    have := abs_lt.1 (hxA i)
    exact ⟨this.1.le, this.2.le⟩
  have hres : ∀ h : E d → ℝ, ∫ x, h x * φ x ∂μ = ∫ x, h x * φ x := by
    intro h
    rw [hμ]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [hφK x hx, mul_zero]
  have hlim : Tendsto (fun k => ∫ x, s (ψ k) x * φ x) atTop (𝓝 (∫ x, ηb x * φ x)) := by
    have h := hweak φ (hφ.memLp_of_hasCompactSupport hφc)
    have e : ∫ x, F x * φ x ∂μ = ∫ x, ηb x * φ x := by
      rw [← hres ηb]
      refine integral_congr_ae ?_
      filter_upwards [hηF] with x hx
      rw [hx]
    rw [e] at h
    exact h.congr fun k => hres _
  have herr := (tendsto_occStep_error A hA R hR η φ hφ hφc).comp hψ.tendsto_atTop
  have h := herr.add hlim
  rw [zero_add] at h
  refine h.congr fun k => ?_
  simp only [Function.comp_apply, hs, sub_add_cancel]

end ArwPoint
