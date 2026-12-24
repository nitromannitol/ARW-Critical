import D4.Stage2.NonGauss
import D4.Proofs.Shared.Transfer

/-! The joint law of `W` at several times, `𝒳` and `F` is the same on every space, and so
is the mean of `W(T)` (l.1576, 1639). -/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- Smooth approximations of a continuous compactly supported test, inside its support. -/
private lemma NG02_jointLaw_approx {η : E4 → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η) :
    ∃ g : ℕ → E4 → ℝ, (∀ s, IsTestFn Set.univ (g s)) ∧
      (∀ s x, |g s x - η x| ≤ 1 / ((s : ℝ) + 1)) ∧ ∀ s x, x ∉ tsupport η → g s x = 0 := by
  have h : ∀ s : ℕ, ∃ g : E4 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      (∀ x, dist (g x) (η x) < 1 / ((s : ℝ) + 1)) ∧
      Function.support g ⊆ Function.support η := fun s =>
    hη.exists_contDiff_approx ⊤ (ε := fun _ => 1 / ((s : ℝ) + 1)) continuous_const
      (fun _ => by positivity)
  choose g hg hd hs using h
  refine ⟨g, fun s => ⟨hg s, hηc.mono (hs s), Set.subset_univ _⟩, fun s x => ?_, fun s x hx => ?_⟩
  · rw [← Real.dist_eq]
    exact (hd s x).le
  · by_contra h0
    exact hx (subset_tsupport _ (hs s h0))

/-- The pairings of a continuous function with the approximations converge. -/
private lemma NG02_jointLaw_pairing {f η : E4 → ℝ} {g : ℕ → E4 → ℝ} (hf : Continuous f)
    (hηc : HasCompactSupport η) (hηm : Continuous η) (hg : ∀ s, Continuous (g s))
    (hd : ∀ s x, |g s x - η x| ≤ 1 / ((s : ℝ) + 1)) (h0 : ∀ s x, x ∉ tsupport η → g s x = 0) :
    Tendsto (fun s => ∫ x, f x * g s x) atTop (𝓝 (∫ x, f x * η x)) := by
  have hK : IsCompact (tsupport η) := hηc
  have hη0 : ∀ x, x ∉ tsupport η → η x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hηi : Integrable (fun x => f x * η x) :=
    (hf.mul hηm).integrable_of_hasCompactSupport hηc.mul_left
  obtain ⟨C, hC⟩ := hηc.exists_bound_of_continuous hηm
  refine tendsto_integral_of_dominated_convergence
    ((tsupport η).indicator fun x => |f x| * (C + 1))
    (fun s => (hf.mul (hg s)).aestronglyMeasurable) ?_ (fun s => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_)
  · rw [integrable_indicator_iff hK.measurableSet]
    exact (hf.abs.mul continuous_const).continuousOn.integrableOn_compact hK
  · by_cases hx : x ∈ tsupport η
    · rw [Set.indicator_of_mem hx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 : 1 / ((s : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact le_add_of_nonneg_left (Nat.cast_nonneg s)
      have h2 : |η x| ≤ C := by simpa using hC x
      calc |g s x| = |(g s x - η x) + η x| := by rw [sub_add_cancel]
        _ ≤ |g s x - η x| + |η x| := abs_add_le _ _
        _ ≤ C + 1 := by linarith [hd s x]
    · rw [Set.indicator_of_notMem hx, h0 s x hx, mul_zero, norm_zero]
  · refine tendsto_const_nhds.mul ?_
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun s => by rw [Real.dist_eq]; exact hd s x)
      tendsto_one_div_add_atTop_nhds_zero_nat

/-- The joint law of the pairings. -/
private lemma NG02_jointLaw_law (h16 : R16_transfer) (h07 : H07_measurable)
    (hM4 : M04_properties) (h13 : S13_pinnedGrowth) (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ) (hin : IsInput χ P X F)
    (Xlim : (E4 → ℝ) → Ω → ℝ) (D : ℕ → Ω → Measure E4)
    (v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞) (W : ℝ → Ω → E4 → ℝ)
    (h : IsConstruction P X F Xlim D v W)
    (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X' : ℝ≥0 → E4 → Ω' → ℝ) (F' : E4 → Ω' → ℝ) (hin' : IsInput χ P' X' F')
    (Xlim' : (E4 → ℝ) → Ω' → ℝ) (D' : ℕ → Ω' → Measure E4)
    (v' : ℕ → ℕ → Ω' → ℝ → E4 → ℝ≥0∞) (W' : ℝ → Ω' → E4 → ℝ)
    (h' : IsConstruction P' X' F' Xlim' D' v' W')
    (m : ℕ) (T : Fin m → ℝ) (φ : Fin m → E4 → ℝ) (hT : ∀ i, 0 < T i)
    (hφ' : ∀ i, Continuous (φ i) ∧ HasCompactSupport (φ i))
    (n : ℕ) (ψ : Fin n → E4 → ℝ) (hψ : ∀ k, IsTestFn Set.univ (ψ k))
    (l : ℕ) (η : Fin l → E4 → ℝ) (hη : ∀ k, Continuous (η k) ∧ HasCompactSupport (η k)) :
    IdentDistrib
      (fun ω => ((fun i => ∫ x, W (T i) ω x * φ i x), (fun k => Xlim (ψ k) ω),
        (fun k => ∫ x, F x ω * η k x)))
      (fun ω => ((fun i => ∫ x, W' (T i) ω x * φ i x), (fun k => Xlim' (ψ k) ω),
        (fun k => ∫ x, F' x ω * η k x))) P P' := by
  have hφ : ∀ i, Continuous (φ i) := fun i => (hφ' i).1
  have hφc : ∀ i, HasCompactSupport (φ i) := fun i => (hφ' i).2
  set K : Set E4 := ⋃ i, tsupport (φ i) with hKdef
  have hK : IsCompact K := isCompact_iUnion fun i => hφc i
  have hKφ : ∀ i x, x ∉ K → φ i x = 0 := fun i x hx =>
    image_eq_zero_of_notMem_tsupport fun h5 => hx (Set.mem_iUnion.2 ⟨i, h5⟩)
  obtain ⟨u, hu, ZA, hZ, hZA⟩ := Transfer_side h07 hM4 h13 χ hχ Ω P X F hin Xlim D v W h
    T hT φ hφ hφc K hK hKφ
  obtain ⟨u', hu', ZA', hZ', hZA'⟩ := Transfer_side h07 hM4 h13 χ hχ Ω' P' X' F' hin'
    Xlim' D' v' W' h' T hT φ hφ hφc K hK hKφ
  choose g hg hgd hg0 using fun k => NG02_jointLaw_approx (hη k).1 (hη k).2
  obtain ⟨Φ, hΦl, hΦr, hΦc, hΦ0⟩ := Transfer_posParts φ hφ hφc
  set TT : Fin (m + m) → ℝ := Fin.append T T with hTT
  -- the joint law before the limits
  have hfin : ∀ s A j : ℕ, IdentDistrib
      (fun ω => (Transfer_Z φ A (fun i => u j A ω (T i)),
        (fun k => Xlim (ψ k) ω), (fun k => ∫ x, F x ω * g k s x)))
      (fun ω => (Transfer_Z φ A (fun i => u' j A ω (T i)),
        (fun k => Xlim' (ψ k) ω), (fun k => ∫ x, F' x ω * g k s x))) P P' := by
    intro s A j
    have hbn : 1 ≤ j + 1 := by omega
    set χs : Fin (n + l) → E4 → ℝ := Fin.append ψ (fun k => g k s) with hχs
    have hχt : ∀ q, IsTestFn Set.univ (χs q) := by
      intro q
      refine Fin.addCases (fun k => ?_) (fun k => ?_) q
      · rw [hχs, Fin.append_left]; exact hψ k
      · rw [hχs, Fin.append_right]; exact hg k s
    have h1 := h16 χ hχ Ω P X F hin Xlim D h.scaleLimit h.barrier Ω' P' X' F' hin' Xlim' D'
      h'.scaleLimit h'.barrier (m + m) (fun _ => j + 1) (fun _ => (A : ℝ)) TT Φ
      (fun _ => hbn) hΦc hΦ0 (n + l) χs hχt (fun _ => u j A) (fun _ => u' j A)
      (fun _ => hu j A) (fun _ => hu' j A)
    set G : (Fin (m + m) → ℝ≥0∞) × (Fin (n + l) → ℝ) × (Fin (n + l) → ℝ) →
        (Fin m → ℝ) × (Fin n → ℝ) × (Fin l → ℝ) := fun p =>
      (fun i => (p.1 (Fin.castAdd m i)).toReal - (p.1 (Fin.natAdd m i)).toReal
        - A * ∫ x, φ i x, fun k => p.2.2 (Fin.castAdd l k), fun k => p.2.1 (Fin.natAdd n k))
      with hG
    have hGm : Measurable G := by
      rw [hG]
      refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.prodMk
        (Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_snd.snd)
        (Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_snd.fst))
      exact ((((measurable_pi_apply _).comp measurable_fst).ennreal_toReal).sub
        (((measurable_pi_apply _).comp measurable_fst).ennreal_toReal)).sub_const _
    have h2 := h1.comp hGm
    simp only [Function.comp_def, hG, hΦl, hΦr, hTT, hχs, Fin.append_left,
      Fin.append_right] at h2
    unfold Transfer_Z
    exact h2
  -- the barrier
  have hb : ∀ s A : ℕ, IdentDistrib
      (fun ω => (ZA A ω, (fun k => Xlim (ψ k) ω), (fun k => ∫ x, F x ω * g k s x)))
      (fun ω => (ZA' A ω, (fun k => Xlim' (ψ k) ω), (fun k => ∫ x, F' x ω * g k s x))) P P' := by
    intro s A
    refine Transfer_identLimit (fun ε hε => ?_) (fun ε hε => ?_) (fun j => hfin s A j)
    · simpa [Prod.edist_eq] using hZ A ε hε
    · simpa [Prod.edist_eq] using hZ' A ε hε
  -- the level
  have hA : ∀ s : ℕ, IdentDistrib
      (fun ω => ((fun i => ∫ x in K, W (T i) ω x * φ i x), (fun k => Xlim (ψ k) ω),
        (fun k => ∫ x, F x ω * g k s x)))
      (fun ω => ((fun i => ∫ x in K, W' (T i) ω x * φ i x), (fun k => Xlim' (ψ k) ω),
        (fun k => ∫ x, F' x ω * g k s x))) P P' := by
    intro s
    refine Transfer_identLimit (fun ε hε => ?_) (fun ε hε => ?_) (fun A => hb s A)
    · simpa [Prod.edist_eq] using hZA ε hε
    · simpa [Prod.edist_eq] using hZA' ε hε
  -- the tests of `F`
  have hlim : IdentDistrib
      (fun ω => ((fun i => ∫ x in K, W (T i) ω x * φ i x), (fun k => Xlim (ψ k) ω),
        (fun k => ∫ x, F x ω * η k x)))
      (fun ω => ((fun i => ∫ x in K, W' (T i) ω x * φ i x), (fun k => Xlim' (ψ k) ω),
        (fun k => ∫ x, F' x ω * η k x))) P P' := by
    refine Transfer_identLimit ?_ ?_ hA
    · refine tendstoInMeasure_of_tendsto_ae
        (fun s => (hA s).aemeasurable_fst.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
      refine tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        (tendsto_pi_nhds.2 fun k => ?_))
      exact NG02_jointLaw_pairing (hin.pinned.continuous ω) (hη k).2 (hη k).1
        (fun s => (hg k s).1.continuous) (hgd k) (hg0 k)
    · refine tendstoInMeasure_of_tendsto_ae
        (fun s => (hA s).aemeasurable_snd.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
      refine tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        (tendsto_pi_nhds.2 fun k => ?_))
      exact NG02_jointLaw_pairing (hin'.pinned.continuous ω) (hη k).2 (hη k).1
        (fun s => (hg k s).1.continuous) (hgd k) (hg0 k)
  have hK0 : ∀ (f : E4 → ℝ) (i : Fin m), ∫ x in K, f x * φ i x = ∫ x, f x * φ i x :=
    fun f i => setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx => by rw [hKφ i x hx, mul_zero]
  simpa only [hK0] using hlim

/-- The mean of `W(T)` is locally integrable, and its pairings are the means of the
pairings. -/
private lemma NG02_jointLaw_mean {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ}
    {Xlim : (E4 → ℝ) → Ω → ℝ} {D : ℕ → Ω → Measure E4}
    {v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞} {W : ℝ → Ω → E4 → ℝ}
    (h : IsConstruction P X F Xlim D v W) {T : ℝ} (hT : 0 < T) :
    LocallyIntegrable (fun x => ∫ ω, W T ω x ∂P) volume ∧
      ∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
        ∫ x, φ x • ∫ ω, W T ω x ∂P = ∫ ω, (∫ x, W T ω x * φ x) ∂P := by
  obtain ⟨wA, hlim, -⟩ := h.limits T hT
  have hW : ∀ K : Set E4, IsCompact K →
      Integrable (fun q : Ω × E4 => W T q.1 q.2) (P.prod (volume.restrict K)) :=
    fun K hK => memLp_one_iff_integrable.1 (hlim K hK).2.2.1
  refine ⟨locallyIntegrable_iff.2 fun K hK => ?_, fun φ hφ hφc => ?_⟩
  · have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact (hW K hK).integral_prod_right
  · set K := tsupport φ with hKdef
    have hK : IsCompact K := hφc
    have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    have hKφ : ∀ x, x ∉ K → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
    obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ
    have hWi : Integrable (fun q : Ω × E4 => W T q.1 q.2 * φ q.2)
        (P.prod (volume.restrict K)) :=
      (hW K hK).mul_bdd (c := C) (hφ.measurable.comp measurable_snd).aestronglyMeasurable
        (ae_of_all _ fun q => hC q.2)
    have h1 : ∫ x, φ x • ∫ ω, W T ω x ∂P = ∫ x in K, (∫ ω, W T ω x * φ x ∂P) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by simp [hKφ x hx])]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [smul_eq_mul]
      rw [integral_mul_const, mul_comm]
    have h2 : ∀ ω, ∫ x, W T ω x * φ x = ∫ x in K, W T ω x * φ x := fun ω =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx => by rw [hKφ x hx, mul_zero]).symm
    rw [h1, integral_congr_ae (ae_of_all _ h2)]
    exact (integral_integral_swap (f := fun ω x => W T ω x * φ x) hWi).symm

theorem NG02_jointLaw_holds (h16 : R16_transfer) (h07 : H07_measurable)
    (hM4 : M04_properties) (h13 : S13_pinnedGrowth) : NG02_jointLaw := by
  intro χ hχ Ω _ P _ X F hin Xlim D v W h Ω' _ P' _ X' F' hin' Xlim' D' v' W' h'
  have key := NG02_jointLaw_law h16 h07 hM4 h13 χ hχ Ω P X F hin Xlim D v W h
    Ω' P' X' F' hin' Xlim' D' v' W' h'
  refine ⟨key, fun T hT => ?_⟩
  obtain ⟨hl, hp⟩ := NG02_jointLaw_mean h hT
  obtain ⟨hl', hp'⟩ := NG02_jointLaw_mean h' hT
  refine ae_eq_of_integral_contDiff_smul_eq hl hl' fun φ hφ hφc => ?_
  rw [hp φ hφ.continuous hφc, hp' φ hφ.continuous hφc]
  have h1 := key 1 (fun _ => T) (fun _ => φ) (fun _ => hT) (fun _ => ⟨hφ.continuous, hφc⟩)
    0 (fun k => k.elim0) (fun k => k.elim0) 0 (fun k => k.elim0) (fun k => k.elim0)
  exact (h1.comp ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst)).integral_eq

end D4

#print axioms D4.NG02_jointLaw_holds
