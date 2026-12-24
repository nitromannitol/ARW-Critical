/-
`R10_limits`: the limits from monotonicity and the two bounds.
-/
import D4.Pieces.Removal

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- Monotone convergence in `L¹` for an increasing sequence with bounded integrals. -/
private theorem R10_limits_mono {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ℝ) (hf : ∀ n, Integrable (f n) μ)
    (hmono : ∀ᵐ x ∂μ, Monotone fun n => f n x) (C : ℝ) (hC : ∀ n, ∫ x, f n x ∂μ ≤ C) :
    (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (limsup (fun n => f n x) atTop))) ∧
    Integrable (fun x => limsup (fun n => f n x) atTop) μ ∧
    Tendsto (fun n => ∫ x, ‖f n x - limsup (fun n => f n x) atTop‖ ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, limsup (fun n => f n x) atTop ∂μ)) := by
  set F : ℕ → α → ℝ≥0∞ := fun n x => ENNReal.ofReal (f n x - f 0 x) with hF
  have hFm : ∀ n, AEMeasurable (F n) μ := fun n =>
    ((hf n).aemeasurable.sub (hf 0).aemeasurable).ennreal_ofReal
  have hFmono : ∀ᵐ x ∂μ, Monotone fun n => F n x := by
    filter_upwards [hmono] with x hx n m hnm
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hx hnm) _)
  have hle : ∫⁻ x, ⨆ n, F n x ∂μ ≤ ENNReal.ofReal (C - ∫ x, f 0 x ∂μ) := by
    rw [lintegral_iSup' hFm hFmono]
    refine iSup_le fun n => ?_
    have h0 : 0 ≤ᵐ[μ] fun x => f n x - f 0 x := by
      filter_upwards [hmono] with x hx
      exact sub_nonneg.2 (hx (Nat.zero_le n))
    simp only [hF]
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => f n x - f 0 x)
      ((hf n).sub (hf 0)) h0, integral_sub (hf n) (hf 0)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hC n) _)
  have hfin : ∀ᵐ x ∂μ, (⨆ n, F n x) < ∞ :=
    ae_lt_top' (AEMeasurable.iSup hFm) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
  have htend : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop
      (𝓝 (limsup (fun n => f n x) atTop)) := by
    filter_upwards [hmono, hfin] with x hx hx'
    have hbdd : BddAbove (Set.range fun n => f n x) := by
      refine ⟨f 0 x + (⨆ n, F n x).toReal, ?_⟩
      rintro _ ⟨n, rfl⟩
      have h2 : (F n x).toReal ≤ (⨆ n, F n x).toReal :=
        ENNReal.toReal_mono hx'.ne (le_iSup (fun n => F n x) n)
      have h3 : (F n x).toReal = f n x - f 0 x :=
        ENNReal.toReal_ofReal (sub_nonneg.2 (hx (Nat.zero_le n)))
      show f n x ≤ f 0 x + (⨆ n, F n x).toReal
      linarith
    have h := tendsto_atTop_ciSup hx hbdd
    rwa [h.limsup_eq]
  set g : α → ℝ := fun x => limsup (fun n => f n x) atTop with hg
  have hgm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) htend
  have hgle : ∀ᵐ x ∂μ, ∀ n, f n x ≤ g x := by
    filter_upwards [hmono, htend] with x hx ht n
    exact hx.ge_of_tendsto ht n
  have hdom : Integrable (fun x => g x - f 0 x) μ := by
    refine ⟨hgm.sub (hf 0).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (by filter_upwards [hgle] with x hx using sub_nonneg.2 (hx 0))]
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
    refine lintegral_mono_ae ?_
    filter_upwards [htend] with x ht
    have h1 : Tendsto (fun n => F n x) atTop (𝓝 (ENNReal.ofReal (g x - f 0 x))) :=
      ENNReal.tendsto_ofReal (ht.sub_const _)
    exact le_of_tendsto' h1 fun n => le_iSup (fun n => F n x) n
  have hgi : Integrable g μ :=
    (hdom.add (hf 0)).congr (ae_of_all _ fun x => by simp)
  have hL1 : Tendsto (fun n => ∫ x, ‖f n x - g x‖ ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => g x - f 0 x)
      (fun n => ((hf n).aestronglyMeasurable.sub hgm).norm) hdom (fun n => ?_) ?_
    · filter_upwards [hgle, hmono] with x hx hm
      rw [norm_norm, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hx n))]
      exact sub_le_sub_left (hm (Nat.zero_le n)) _
    · filter_upwards [htend] with x ht
      have h0 : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := ht
      simpa using (h0.sub_const (g x)).norm
  rw [integral_zero] at hL1
  refine ⟨htend, hgi, hL1, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hL1
  rw [← integral_sub (hf n) hgi]
  exact norm_integral_le_integral_norm _

private theorem R10_limits_eLp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ℝ) (g : α → ℝ) (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (h : Tendsto (fun n => ∫ x, ‖f n x - g x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => f n x - g x) 1 μ) atTop (𝓝 0) := by
  have he : ∀ n, eLpNorm (fun x => f n x - g x) 1 μ
      = ENNReal.ofReal (∫ x, ‖f n x - g x‖ ∂μ) := fun n => by
    have hm : AEStronglyMeasurable (fun x => f n x - g x) μ :=
      (hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm (f := fun x => f n x - g x) hm,
      ofReal_integral_norm_eq_lintegral_enorm (f := fun x => f n x - g x) ((hf n).sub hg)]
  simp only [he]
  simpa using ENNReal.tendsto_ofReal h

theorem R10_limits_holds : R10_limits := by
  intro Ω _ P _ u hu hmono hK
  set wA : ℕ → Ω → E4 → ℝ := fun A ω x => limsup (fun b => u (b + 1) A ω x) atTop with hwA
  have hwm : ∀ A, Measurable (Function.uncurry (wA A)) := by
    intro A
    have h := Measurable.limsup (f := fun b => Function.uncurry (u (b + 1) A))
      fun b => hu (b + 1) A
    exact h
  set W : Ω → E4 → ℝ := fun ω x => -limsup (fun A => -wA A ω x) atTop with hW
  have hWm : Measurable (Function.uncurry W) := by
    have h := Measurable.limsup (f := fun A q => -Function.uncurry (wA A) q)
      fun A => (hwm A).neg
    exact h.neg
  have hglob : ∀ p : Ω × E4 → Prop,
      (∀ K : Set E4, IsCompact K → ∀ᵐ q ∂P.prod (volume.restrict K), p q) →
      ∀ᵐ q ∂P.prod (volume : Measure E4), p q := by
    intro p h
    have h1 : ∀ m : ℕ, ∀ᵐ q ∂(P.prod (volume : Measure E4)).restrict
        (Set.univ ×ˢ Metric.closedBall 0 (m : ℝ)), p q := by
      intro m
      have := h _ (isCompact_closedBall (0 : E4) (m : ℝ))
      rwa [← Measure.restrict_univ (μ := P), Measure.prod_restrict] at this
    have h2 := (ae_restrict_iUnion_iff _ _).2 h1
    have h3 : ⋃ m : ℕ, (Set.univ : Set Ω) ×ˢ Metric.closedBall (0 : E4) (m : ℝ)
        = Set.univ := by
      rw [← Set.prod_iUnion, Metric.iUnion_closedBall_nat, Set.univ_prod_univ]
    rwa [h3, Measure.restrict_univ] at h2
  have hstep : ∀ K : Set E4, IsCompact K →
      let Q := P.prod (volume.restrict K)
      (∀ A, (∀ᵐ q ∂Q, Tendsto (fun n => u (n + 1) A q.1 q.2) atTop (𝓝 (wA A q.1 q.2))) ∧
        Integrable (fun q : Ω × E4 => wA A q.1 q.2) Q ∧
        Tendsto (fun b => eLpNorm (fun q : Ω × E4 => u b A q.1 q.2 - wA A q.1 q.2) 1 Q)
          atTop (𝓝 0)) ∧
      ∃ C : ℝ, ∀ A, -C ≤ ∫ q, wA A q.1 q.2 ∂Q := by
    intro K hKc Q
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
    have hac : Q ≪ P.prod (volume : Measure E4) :=
      Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    have hmQ := hac.ae_le hmono
    obtain ⟨hmem, hup, C, hlow⟩ := hK K hKc
    have hint : ∀ A n, Integrable (fun q : Ω × E4 => u (n + 1) A q.1 q.2) Q := fun A n =>
      memLp_one_iff_integrable.1 (hmem (n + 1) A (by omega))
    have hm : ∀ A, ∀ᵐ q ∂Q, Monotone fun n => u (n + 1) A q.1 q.2 := by
      intro A
      filter_upwards [hmQ] with q hq n m hnm
      exact hq.1 A (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (by omega)
    have key := fun A : ℕ =>
      R10_limits_mono Q (fun n q => u (n + 1) A q.1 q.2) (hint A) (hm A) (hup A).choose
        (fun n => (hup A).choose_spec (n + 1) (by omega))
    refine ⟨fun A => ⟨(key A).1, (key A).2.1, ?_⟩, C, fun A => ?_⟩
    · exact (tendsto_add_atTop_iff_nat 1).1
        (R10_limits_eLp Q (fun n q => u (n + 1) A q.1 q.2) (fun q => wA A q.1 q.2)
          (hint A) (key A).2.1 (key A).2.2.1)
    · exact ge_of_tendsto (key A).2.2.2
        ((tendsto_add_atTop_nat 1).eventually (hlow A))
  have htend : ∀ᵐ q ∂P.prod (volume : Measure E4), ∀ A,
      Tendsto (fun n => u (n + 1) A q.1 q.2) atTop (𝓝 (wA A q.1 q.2)) :=
    ae_all_iff.2 fun A => hglob _ fun K hKc => ((hstep K hKc).1 A).1
  have hanti : ∀ᵐ q ∂P.prod (volume : Measure E4), Antitone fun A => wA A q.1 q.2 := by
    filter_upwards [hmono, htend] with q hm ht A A' hAA
    exact le_of_tendsto_of_tendsto' (ht A') (ht A) fun n => hm.2 (n + 1) (by omega) hAA
  refine ⟨wA, W, hwm, hWm, fun K hKc => ?_, hanti⟩
  intro Q
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
  have hac : Q ≪ P.prod (volume : Measure E4) :=
    Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  obtain ⟨hA, C, hlow⟩ := hstep K hKc
  have hint : ∀ A, Integrable (fun q : Ω × E4 => -wA A q.1 q.2) Q := fun A => (hA A).2.1.neg
  have hm : ∀ᵐ q ∂Q, Monotone fun A => -wA A q.1 q.2 := by
    filter_upwards [hac.ae_le hanti] with q hq A A' hAA
    exact neg_le_neg (hq hAA)
  have key := R10_limits_mono Q (fun A q => -wA A q.1 q.2) hint hm C (fun A => by
    rw [integral_neg]; linarith [hlow A])
  have hWi : Integrable (fun q : Ω × E4 => W q.1 q.2) Q := key.2.1.neg
  refine ⟨fun A => memLp_one_iff_integrable.2 (hA A).2.1, memLp_one_iff_integrable.2 hWi,
    fun A => (hA A).2.2, ?_⟩
  have h := R10_limits_eLp Q (fun A q => -wA A q.1 q.2)
    (fun q => limsup (fun A => -wA A q.1 q.2) atTop) hint key.2.1 key.2.2.1
  refine h.congr fun A => ?_
  rw [← eLpNorm_neg (fun q : Ω × E4 => wA A q.1 q.2 - W q.1 q.2)]
  congr 1
  funext q
  simp only [hW, Pi.neg_apply]
  ring

end D4
