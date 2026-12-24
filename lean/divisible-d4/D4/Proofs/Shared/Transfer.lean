import D4.Pieces.Removal
import D4.Pieces.Heat
import D4.Pieces.Scales

/-! Passage of equal laws to the limit: laws and limits in probability, the pairings of
`v - A` with tests at several times, and their limit `W`. -/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- Equal laws pass to limits in probability. -/
lemma Transfer_identLimit {Ω Ω' E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → E} {Y : ℕ → Ω' → E} {Xl : Ω → E} {Yl : Ω' → E}
    (hX : TendstoInMeasure P X atTop Xl) (hY : TendstoInMeasure P' Y atTop Yl)
    (h : ∀ n, IdentDistrib (X n) (Y n) P P') : IdentDistrib Xl Yl P P' := by
  obtain ⟨ns, hns, hXae⟩ := hX.exists_seq_tendsto_ae
  have hY' : TendstoInMeasure P' (fun k => Y (ns k)) atTop Yl :=
    fun ε hε => (hY ε hε).comp hns.tendsto_atTop
  obtain ⟨ms, hms, hYae⟩ := hY'.exists_seq_tendsto_ae
  have hXae' : ∀ᵐ ω ∂P, Tendsto (fun k => X (ns (ms k)) ω) atTop (𝓝 (Xl ω)) := by
    filter_upwards [hXae] with ω hω using hω.comp hms.tendsto_atTop
  have hXm : ∀ k, AEMeasurable (X (ns (ms k))) P := fun k => (h _).aemeasurable_fst
  have hYm : ∀ k, AEMeasurable (Y (ns (ms k))) P' := fun k => (h _).aemeasurable_snd
  have hXlm : AEMeasurable Xl P := aemeasurable_of_tendsto_metrizable_ae' hXm hXae'
  have hYlm : AEMeasurable Yl P' := aemeasurable_of_tendsto_metrizable_ae' hYm hYae
  refine ⟨hXlm, hYlm, ?_⟩
  have : IsFiniteMeasure (P.map Xl) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (P'.map Yl) := Measure.isFiniteMeasure_map _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map hXlm g.continuous.aestronglyMeasurable,
    integral_map hYlm g.continuous.aestronglyMeasurable]
  have h1 : Tendsto (fun k => ∫ ω, g (X (ns (ms k)) ω) ∂P) atTop (𝓝 (∫ ω, g (Xl ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun k => (g.continuous.measurable.comp_aemeasurable (hXm k)).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun ω => g.norm_coe_le_norm _) ?_
    filter_upwards [hXae'] with ω hω using (g.continuous.tendsto _).comp hω
  have h2 : Tendsto (fun k => ∫ ω, g (Y (ns (ms k)) ω) ∂P') atTop (𝓝 (∫ ω, g (Yl ω) ∂P')) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun k => (g.continuous.measurable.comp_aemeasurable (hYm k)).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun ω => g.norm_coe_le_norm _) ?_
    filter_upwards [hYae] with ω hω using (g.continuous.tendsto _).comp hω
  refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
  exact ((h (ns (ms k))).comp g.continuous.measurable).integral_eq.symm

/-- Convergence in probability of finitely many coordinates. -/
lemma Transfer_pi {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {Z : ℕ → Ω → Fin m → ℝ} {Zl : Ω → Fin m → ℝ}
    (h : ∀ i, TendstoInMeasure P (fun n ω => Z n ω i) atTop (fun ω => Zl ω i)) :
    TendstoInMeasure P Z atTop Zl := by
  intro ε hε
  have hsum : Tendsto (fun n => ∑ i, P {ω | ε ≤ edist (Z n ω i) (Zl ω i)}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => h i ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine le_trans (measure_mono fun ω hω => ?_) (measure_iUnion_fintype_le P _)
  have hω' : ε ≤ Finset.univ.sup fun i => edist (Z n ω i) (Zl ω i) := by
    rw [← edist_pi_def]; exact hω
  obtain ⟨i, -, hi⟩ := (Finset.le_sup_iff (by simpa using hε)).1 hω'
  exact Set.mem_iUnion.2 ⟨i, hi⟩

/-- `L¹` convergence on `Ω × K` gives convergence in probability of the pairings. -/
lemma Transfer_pair {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Set E4} (hK : IsCompact K)
    {f : ℕ → Ω × E4 → ℝ} {g : Ω × E4 → ℝ}
    (hf : ∀ n, MemLp (f n) 1 (P.prod (volume.restrict K)))
    (hg : MemLp g 1 (P.prod (volume.restrict K)))
    (h : Tendsto (fun n => eLpNorm (fun q => f n q - g q) 1 (P.prod (volume.restrict K)))
      atTop (𝓝 0))
    {φ : E4 → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) :
    TendstoInMeasure P (fun n ω => ∫ x in K, f n (ω, x) * φ x) atTop
      (fun ω => ∫ x in K, g (ω, x) * φ x) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hmul : ∀ u : Ω × E4 → ℝ, MemLp u 1 (P.prod (volume.restrict K)) →
      Integrable (fun q : Ω × E4 => u q * φ q.2) (P.prod (volume.restrict K)) := by
    intro u hu
    exact (memLp_one_iff_integrable.1 hu).mul_bdd (c := C)
      (hφ.measurable.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun q => hC q.2)
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
  have hb : Tendsto (fun n => ENNReal.ofReal C *
      eLpNorm (fun q => f n q - g q) 1 (P.prod (volume.restrict K))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => zero_le) fun n => ?_
  have hm : AEMeasurable (fun q : Ω × E4 => ‖f n q - g q‖ₑ) (P.prod (volume.restrict K)) :=
    ((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).enorm
  have h0 : AEStronglyMeasurable ((fun ω => ∫ x in K, f n (ω, x) * φ x) -
      fun ω => ∫ x in K, g (ω, x) * φ x) P :=
    ((hmul _ (hf n)).integral_prod_left.sub (hmul _ hg).integral_prod_left).aestronglyMeasurable
  have h1 : AEStronglyMeasurable (fun q => f n q - g q) (P.prod (volume.restrict K)) :=
    (hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm h0, eLpNorm_one_eq_lintegral_enorm h1,
    lintegral_prod _ hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [(hmul _ (hf n)).prod_right_ae, (hmul _ hg).prod_right_ae] with ω h1 h2
  rw [Pi.sub_apply, ← integral_sub h1 h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (enorm_integral_le_lintegral_enorm _) (lintegral_mono fun x => ?_)
  rw [← sub_mul, enorm_mul, mul_comm]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC x)

/-- The pairing of `v - A` with the tests, written through the two positive parts. -/
noncomputable def Transfer_Z {m : ℕ} (φ : Fin m → E4 → ℝ) (A : ℕ)
    (u : Fin m → E4 → ℝ≥0∞) : Fin m → ℝ := fun i =>
  (∫⁻ x, ENNReal.ofReal (max (φ i x) 0) * u i x).toReal -
    (∫⁻ x, ENNReal.ofReal (max (-φ i x) 0) * u i x).toReal - A * ∫ x, φ i x

/-- A field of polynomial growth after exponentiation gives an allowed source. -/
lemma Transfer_source {f : E4 → ℝ} (hf : Continuous f) (A : ℕ) {C : ℝ}
    (hC : ∀ x : E4, |f x| ≤ C * Real.log (2 + ‖x‖)) : IsSource (lawSource A f) := by
  have hc : Continuous (Function.uncurry (lawSource A f)) := by
    unfold lawSource Function.uncurry
    fun_prop
  refine ⟨hc.measurable, fun y => ?_, fun y => ?_, fun y v _ => (Real.exp_pos _).le, ?_⟩
  · exact (hc.comp (Continuous.prodMk_right y)).continuousOn
  · intro a _ b _ hab
    exact Real.exp_le_exp.2 (by linarith)
  · set k := ⌈2 * max C 0⌉₊ with hk
    refine ⟨Real.exp (2 * A) * 2 ^ k, k, fun y v hv => ?_⟩
    have h2 : (1 : ℝ) ≤ 2 + ‖y‖ := by linarith [norm_nonneg y]
    have hlog : 0 ≤ Real.log (2 + ‖y‖) := Real.log_nonneg h2
    have hfy : f y ≤ max C 0 * Real.log (2 + ‖y‖) :=
      le_trans (le_abs_self _) (le_trans (hC y)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog))
    have hpow : Real.exp (2 * f y) ≤ (2 + ‖y‖) ^ k := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
      refine Real.exp_le_exp.2 ?_
      calc 2 * f y ≤ Real.log (2 + ‖y‖) * (2 * max C 0) := by nlinarith
        _ ≤ Real.log (2 + ‖y‖) * k := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hlog
    calc lawSource A f y v ≤ Real.exp (2 * A) * Real.exp (2 * f y) := by
          unfold lawSource
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
      _ ≤ Real.exp (2 * A) * (2 * (1 + ‖y‖)) ^ k := by
          refine mul_le_mul_of_nonneg_left (hpow.trans ?_) (Real.exp_pos _).le
          exact pow_le_pow_left₀ (by linarith) (by linarith [norm_nonneg y]) k
      _ = Real.exp (2 * A) * 2 ^ k * (1 + ‖y‖) ^ k := by rw [mul_pow, mul_assoc]

/-- Everything that is needed from one space. -/
lemma Transfer_side (h1 : H07_measurable) (h3 : M04_properties)
    (h4 : S13_pinnedGrowth) (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ) (hin : IsInput χ P X F)
    (Xlim : (E4 → ℝ) → Ω → ℝ) (D : ℕ → Ω → Measure E4)
    (v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞) (W : ℝ → Ω → E4 → ℝ)
    (h : IsConstruction P X F Xlim D v W) {m : ℕ} (T : Fin m → ℝ) (hT : ∀ i, 0 < T i)
    (φ : Fin m → E4 → ℝ) (hφ : ∀ i, Continuous (φ i)) (hφc : ∀ i, HasCompactSupport (φ i))
    (K : Set E4) (hK : IsCompact K) (hKφ : ∀ i x, x ∉ K → φ i x = 0) :
    ∃ vt : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞,
      (∀ n A : ℕ, Measurable (fun q : Ω × ℝ × E4 => vt n A q.1 q.2.1 q.2.2) ∧
        ∀ᵐ ω ∂P, Solves (D (n + 1) ω) (lawSource A fun x => F x ω) (vt n A ω)) ∧
      ∃ ZA : ℕ → Ω → Fin m → ℝ,
        (∀ A : ℕ, TendstoInMeasure P
          (fun n ω => Transfer_Z φ A (fun i => vt n A ω (T i))) atTop (ZA A)) ∧
        TendstoInMeasure P ZA atTop (fun ω i => ∫ x in K, W (T i) ω x * φ i x) := by
  have hFm : Measurable (Function.uncurry F) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (x : E4) (ω : Ω) => F x ω) (fun ω => hin.pinned.continuous ω)
      (fun x => (hin.pinned.measurable x).stronglyMeasurable)).measurable
  have hgood := (h3 χ hχ Ω P X F hin D h.barrier).1
  have hgrow := h4 χ hχ Ω P X F hin
  have hsol : ∀ n A : ℕ, ∃ u : Ω → ℝ → E4 → ℝ≥0∞,
      Measurable (fun q : Ω × ℝ × E4 => u q.1 q.2.1 q.2.2) ∧
      (∀ᵐ ω ∂P, Solves (D (n + 1) ω) (lawSource A fun x => F x ω) (u ω)) ∧
      ∀ᵐ ω ∂P, u ω = v (n + 1) A ω := by
    intro n A
    have hb : 1 ≤ n + 1 := by omega
    have hgm : Measurable (fun q : Ω × E4 × ℝ => lawSource A (fun x => F x q.1) q.2.1 q.2.2) := by
      have hF' : Measurable (fun q : Ω × E4 × ℝ => F q.2.1 q.1) :=
        hFm.comp (measurable_snd.fst.prodMk measurable_fst)
      unfold lawSource
      fun_prop
    obtain ⟨u, hum, hus⟩ := h1 Ω P (D (n + 1)) (fun ω => lawSource A fun x => F x ω)
      (h.barrier _ hb).measurable hgm (by
        filter_upwards [hgood _ hb, hgrow] with ω h5 h6
        obtain ⟨C, hC⟩ := h6
        exact ⟨h5, Transfer_source (hin.pinned.continuous ω) A hC⟩)
    refine ⟨u, hum, hus, ?_⟩
    filter_upwards [hus, h.unique (n + 1) A hb] with ω h5 h6
    refine h6 _ ⟨h5.1, fun t x => ?_⟩
    rw [h5.2 t x]
    refine lintegral_congr fun r => lintegral_congr fun y => ?_
    congr 1
    unfold srcVal reaction lawSource
    split_ifs
    · rfl
    · congr 2
      ring
  choose vt hvtm hvts hvteq using hsol
  refine ⟨vt, fun n A => ⟨hvtm n A, hvts n A⟩, ?_⟩
  choose wA hlim _hmono using fun i => h.limits (T i) (hT i)
  have hw := fun i => (hlim i K hK).1
  have hwA := fun i => (hlim i K hK).2.1
  have hW := fun i => (hlim i K hK).2.2.1
  have hb := fun i => (hlim i K hK).2.2.2.1
  have hA := fun i => (hlim i K hK).2.2.2.2
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hbd : ∀ i, ∃ C : ℝ, ∀ x, ‖φ i x‖ ≤ C := fun i =>
    (hφc i).exists_bound_of_continuous (hφ i)
  choose C hC using hbd
  refine ⟨fun A ω i => ∫ x in K, wA i A ω x * φ i x, fun A => ?_, ?_⟩
  · refine Transfer_pi fun i => ?_
    have hconv := Transfer_pair hK
      (f := fun n (q : Ω × E4) => (v (n + 1) A q.1 (T i) q.2).toReal - A)
      (g := fun q => wA i A q.1 q.2) (fun n => hw i (n + 1) A (by omega)) (hwA i A)
      ((hb i A).comp (tendsto_add_atTop_nat 1)) (hφ i) (hC i)
    refine hconv.congr_left fun n => ?_
    have hbn : 1 ≤ n + 1 := by omega
    have hwi : Integrable (fun q : Ω × E4 => (v (n + 1) A q.1 (T i) q.2).toReal - A)
        (P.prod (volume.restrict K)) := memLp_one_iff_integrable.1 (hw i (n + 1) A hbn)
    filter_upwards [hvteq n A, h.finite (n + 1) A hbn, hwi.prod_right_ae] with ω heq hfin hint
    have hum : Measurable (fun x => vt n A ω (T i) x) :=
      (hvtm n A).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hufin : ∀ᵐ x : E4, vt n A ω (T i) x ≠ ∞ := by
      filter_upwards [hfin.1] with x hx
      rw [heq]; exact hx (T i)
    set V : E4 → ℝ := fun x => (vt n A ω (T i) x).toReal with hV
    have hVK : IntegrableOn V K := by
      have h7 : Integrable (fun x => (V x - A) + A) (volume.restrict K) := by
        refine Integrable.add ?_ (integrable_const _)
        simp only [hV, heq]
        exact hint
      exact h7.congr (ae_of_all _ fun x => by simp)
    have hpart : ∀ ψ : E4 → ℝ, Continuous ψ → (∀ x, 0 ≤ ψ x) → (∀ x, x ∉ K → ψ x = 0) →
        (∀ x, ψ x ≤ C i) →
        Integrable (fun x => ψ x * V x) ∧
          (∫⁻ x, ENNReal.ofReal (ψ x) * vt n A ω (T i) x).toReal = ∫ x, ψ x * V x := by
      intro ψ hψ hψ0 hψK hψC
      constructor
      · have h8 : IntegrableOn (fun x => ψ x * V x) K := by
          refine Integrable.bdd_mul (c := C i) hVK hψ.aestronglyMeasurable
            (ae_of_all _ fun x => ?_)
          rw [Real.norm_of_nonneg (hψ0 x)]; exact hψC x
        refine h8.integrable_of_forall_notMem_eq_zero fun x hx => ?_
        rw [hψK x hx, zero_mul]
      · have h9 : ∀ᵐ x : E4, ENNReal.ofReal (ψ x) * vt n A ω (T i) x < ∞ := by
          filter_upwards [hufin] with x hx
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx.lt_top
        have hae : AEMeasurable (fun x => ENNReal.ofReal (ψ x) * vt n A ω (T i) x) volume :=
          (hψ.measurable.ennreal_ofReal.mul hum).aemeasurable
        rw [← integral_toReal hae h9]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [hV]
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hψ0 x)]
    have hCi : 0 ≤ C i := le_trans (norm_nonneg _) (hC i 0)
    have hp := hpart (fun x => max (φ i x) 0) ((hφ i).max continuous_const)
      (fun x => le_max_right _ _) (fun x hx => by simp [hKφ i x hx])
      (fun x => max_le (le_trans (le_abs_self _) (hC i x)) hCi)
    have hn := hpart (fun x => max (-φ i x) 0) ((hφ i).neg.max continuous_const)
      (fun x => le_max_right _ _) (fun x hx => by simp [hKφ i x hx])
      (fun x => max_le (le_trans (neg_le_abs _) (hC i x)) hCi)
    have hφi : Integrable (φ i) := (hφ i).integrable_of_hasCompactSupport (hφc i)
    show ∫ x in K, ((v (n + 1) A ω (T i) x).toReal - A) * φ i x
      = Transfer_Z φ A (fun i => vt n A ω (T i)) i
    unfold Transfer_Z
    rw [hp.2, hn.2, ← integral_sub hp.1 hn.1, ← integral_const_mul,
      ← integral_sub (hp.1.sub' hn.1) (hφi.const_mul _),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [hKφ i x hx, mul_zero])]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h10 : max (φ i x) 0 - max (-φ i x) 0 = φ i x := by
      rcases le_total 0 (φ i x) with h11 | h11
      · rw [max_eq_left h11, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h11, max_eq_left (by linarith)]; ring
    simp only [hV, heq]
    rw [← sub_mul, h10]
    ring
  · refine Transfer_pi fun i => ?_
    exact Transfer_pair hK (f := fun A (q : Ω × E4) => wA i A q.1 q.2)
      (g := fun q => W (T i) q.1 q.2) (hwA i) (hW i) (hA i) (hφ i) (hC i)

/-- The positive and negative parts of `m` tests, as one family of `2m` nonnegative tests. -/
lemma Transfer_posParts {m : ℕ} (φ : Fin m → E4 → ℝ) (hφ : ∀ i, Continuous (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)) :
    ∃ Φ : Fin (m + m) → E4 → ℝ, (∀ i x, Φ (Fin.castAdd m i) x = max (φ i x) 0) ∧
      (∀ i x, Φ (Fin.natAdd m i) x = max (-φ i x) 0) ∧
      (∀ j, Continuous (Φ j) ∧ HasCompactSupport (Φ j)) ∧ ∀ j x, 0 ≤ Φ j x := by
  set Φ : Fin (m + m) → E4 → ℝ :=
    Fin.append (fun i x => max (φ i x) 0) (fun i x => max (-φ i x) 0) with hΦ
  have hΦl : ∀ i x, Φ (Fin.castAdd m i) x = max (φ i x) 0 := fun i x => by
    rw [hΦ, Fin.append_left]
  have hΦr : ∀ i x, Φ (Fin.natAdd m i) x = max (-φ i x) 0 := fun i x => by
    rw [hΦ, Fin.append_right]
  have hΦc : ∀ j, Continuous (Φ j) ∧ HasCompactSupport (Φ j) := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have e : Φ (Fin.castAdd m i) = fun x => max (φ i x) 0 := funext (hΦl i)
      rw [e]
      exact ⟨(hφ i).max continuous_const,
        (hφc i).comp_left (g := fun t : ℝ => max t 0) (by simp)⟩
    · have e : Φ (Fin.natAdd m i) = fun x => max (-φ i x) 0 := funext (hΦr i)
      rw [e]
      exact ⟨(hφ i).neg.max continuous_const,
        (hφc i).comp_left (g := fun t : ℝ => max (-t) 0) (by simp)⟩
  have hΦ0 : ∀ j x, 0 ≤ Φ j x := by
    intro j x
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [hΦl]; exact le_max_right _ _
    · rw [hΦr]; exact le_max_right _ _
  exact ⟨Φ, hΦl, hΦr, hΦc, hΦ0⟩

end D4
