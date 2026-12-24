/-
Q7, eq:large (l.1912-1924 of the text).  `Q7_tested` for one allowed `χ` bounds
`∫ W(T)` against finitely many tests orthonormal in `L²(U)` after removal of the average;
`Q7_cutoff` moves the bound to every allowed `χ` and every space.  On a test basis
`(a_k)` of `L²(U)` the coefficient series `Σ Z_k a_k`, `Z_k = ∫_U W^ω a_k`, converges in
`L²(P × U)`, and it equals `W^ω` almost everywhere (l.1915-1924).
-/
import D4.Stage2.Large
import D4.Stage2.Proofs.Shared.TestBasis

open MeasureTheory ProbabilityTheory Filter Set
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### Countably many tests determine an integrable function -/

private lemma Q7_bound_countable {U : Set E4} (hU : IsOpen U) :
    ∃ S : Set (E4 → ℝ), S.Countable ∧ (∀ φ ∈ S, IsTestFn U φ) ∧
      ∀ h : E4 → ℝ, IntegrableOn h U → (∀ φ ∈ S, ∫ x in U, h x * φ x = 0) →
        ∀ᵐ x ∂volume.restrict U, h x = 0 := by
  have := hU.locallyCompactSpace
  let E : CompactExhaustion U := CompactExhaustion.choice U
  let K : ℕ → Set E4 := fun m => Subtype.val '' E m
  have hK : ∀ m, IsCompact (K m) := fun m => (E.isCompact m).image continuous_subtype_val
  have (m : ℕ) : CompactSpace (K m) := isCompact_iff_compactSpace.1 (hK m)
  let A : ℕ → Type := fun m => {φ : E4 → ℝ // IsTestFn U φ ∧ tsupport φ ⊆ K m}
  let r : (m : ℕ) → A m → C(K m, ℝ) := fun m φ =>
    ⟨fun x => φ.1 x, φ.2.1.1.continuous.comp continuous_subtype_val⟩
  have hex : ∀ m, ∃ s : Set (A m), s.Countable ∧ range (r m) ⊆ closure (r m '' s) := by
    intro m
    obtain ⟨t, htr, htc, hrt⟩ :=
      (TopologicalSpace.IsSeparable.of_separableSpace (range (r m))).exists_countable_dense_subset
    have : Countable t := htc.to_subtype
    choose f hf using fun y : t => htr y.2
    refine ⟨range f, countable_range f, hrt.trans (closure_mono fun y hy => ?_)⟩
    exact ⟨f ⟨y, hy⟩, mem_range_self _, hf ⟨y, hy⟩⟩
  choose s hsc hsd using hex
  refine ⟨⋃ m, Subtype.val '' s m, countable_iUnion fun m => (hsc m).image _, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨m, ψ, _, rfl⟩ := mem_iUnion.1 hφ
    exact ψ.2.1
  intro h hh h0
  have hz : ∀ φ : E4 → ℝ, IsTestFn U φ → ∫ x in U, h x * φ x = 0 := by
    intro φ hφ
    have hc : IsCompact (Subtype.val ⁻¹' tsupport φ : Set U) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hφ.2.2]
      exact hφ.2.1
    obtain ⟨m, hm⟩ := E.exists_superset_of_isCompact hc
    have hsub : tsupport φ ⊆ K m := fun x hx => ⟨⟨x, hφ.2.2 hx⟩, hm hx, rfl⟩
    have hb : ∀ ψ : E4 → ℝ, IsTestFn U ψ → Integrable (fun x => h x * ψ x)
        (volume.restrict U) := by
      intro ψ hψ
      obtain ⟨C, hC⟩ := hψ.2.1.exists_bound_of_continuous hψ.1.continuous
      exact Integrable.mul_bdd (c := C) hh hψ.1.continuous.aestronglyMeasurable
        (Eventually.of_forall hC)
    have hle : ∀ ε : ℝ, 0 < ε → |∫ x in U, h x * φ x| ≤ ε * ∫ x in U, |h x| := by
      intro ε hε
      obtain ⟨y, ⟨ψ, hψ, rfl⟩, hd⟩ :=
        Metric.mem_closure_iff.1 (hsd m (mem_range_self (⟨φ, hφ, hsub⟩ : A m))) ε hε
      have hψ0 : ∫ x in U, h x * ψ.1 x = 0 :=
        h0 _ (mem_iUnion.2 ⟨m, ψ, hψ, rfl⟩)
      have hsup : ∀ x, |φ x - ψ.1 x| ≤ ε := by
        intro x
        by_cases hx : x ∈ K m
        · have h1 := (ContinuousMap.dist_apply_le_dist
            (f := r m ⟨φ, hφ, hsub⟩) (g := r m ψ) ⟨x, hx⟩).trans hd.le
          exact h1
        · rw [image_eq_zero_of_notMem_tsupport (fun hc => hx (hsub hc)),
            image_eq_zero_of_notMem_tsupport (fun hc => hx (ψ.2.2 hc)), sub_zero, abs_zero]
          exact hε.le
      have e : ∫ x in U, h x * φ x = ∫ x in U, h x * (φ x - ψ.1 x) := by
        simp_rw [mul_sub]
        rw [integral_sub (hb φ hφ) (hb _ ψ.2.1), hψ0, sub_zero]
      rw [e, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (f := fun x => h x * (φ x - ψ.1 x))
        (hh.norm.const_mul ε) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hsup x) (abs_nonneg _)
    have hlim : Tendsto (fun ε : ℝ => ε * ∫ x in U, |h x|) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => ε * ∫ x in U, |h x|) (𝓝 0)
          (𝓝 (0 * ∫ x in U, |h x|)) := tendsto_id.mul_const _
      rw [zero_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    exact abs_nonpos_iff.1 (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hle))
  have h1 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := h)
    (IntegrableOn.locallyIntegrableOn hh) fun g hg hgc hgs => by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
      · simpa only [smul_eq_mul, mul_comm] using hz g ⟨hg, hgc, hgs⟩
      · intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun hc => hx (hgs hc)), zero_smul]
  exact (ae_restrict_iff' hU.measurableSet).2 h1

/-! ### The bound from the tested bound, on one space -/

private lemma Q7_bound_sq {U : Set E4} {f : E4 → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) :
    ‖hf.toLp f‖ ^ 2 = ∫ x in U, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx => ?_)
  simp only [hx, RCLike.inner_apply, conj_trivial, pow_two]

private lemma Q7_bound_lintegral {U : Set E4} (g : Lp ℝ 2 (volume.restrict U)) :
    ∫⁻ x in U, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (‖g‖ ^ 2) := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume.restrict U) (f := g) (p := 2)
    two_ne_zero (Lp.aestronglyMeasurable g)
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at h1
  rw [← h1, Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]

private lemma Q7_bound_space {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : ℝ → Ω → E4 → ℝ} {T : ℝ} {U : Set E4} (hU : IsDomain U)
    {w : E4 → ℝ} (hw : IsAveragingDensity U w)
    (hW : MemLp (fun q : Ω × E4 => W T q.1 q.2) 1 (P.prod (volume.restrict (closure U))))
    {B : ℝ} (hB : 0 ≤ B)
    (htest : ∀ (m : ℕ) (φ : Fin m → E4 → ℝ), (∀ i, IsTestFn U (φ i)) →
      (∀ i k, ∫ x in U, φ i x * φ k x = if i = k then 1 else 0) →
      let Z : Fin m → Ω → ℝ := fun i ω =>
        ∫ x, W T ω x * (φ i x - w x * ∫ y in U, φ i y)
      (∀ i, MemLp (Z i) 2 P) ∧ ∑ i, ∫ ω, Z i ω ^ 2 ∂P ≤ B ^ 2)
    (c : ℝ) :
    let d : Ω × E4 → ℝ := fun q => c * (W T q.1 q.2 - ∫ y in U, W T q.1 y * w y)
    MemLp d 2 (P.prod (volume.restrict U)) ∧
      eLpNorm d 2 (P.prod (volume.restrict U)) ≤ ENNReal.ofReal (|c| * B) := by
  intro d
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.2.1.measure_lt_top⟩
  set V : Ω → E4 → ℝ := fun ω x => W T ω x - ∫ y in U, W T ω y * w y with hVdef
  -- integrability of `W(T)` and `V`
  have hcK : IsCompact (closure U) := hU.2.1.isCompact_closure
  have : IsFiniteMeasure (volume.restrict (closure U)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcK.measure_lt_top⟩
  have hWi : ∀ᵐ ω ∂P, IntegrableOn (W T ω) U :=
    (hW.integrable le_rfl).prod_right_ae.mono fun ω h => IntegrableOn.mono_set h subset_closure
  have hVi : ∀ᵐ ω ∂P, IntegrableOn (V ω) U :=
    hWi.mono fun ω h => h.sub (integrable_const _)
  have htb : ∀ φ : E4 → ℝ, IsTestFn U φ → ∃ C, ∀ x, ‖φ x‖ ≤ C := fun φ hφ =>
    hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  have hmul : ∀ (f φ : E4 → ℝ), IntegrableOn f U → IsTestFn U φ →
      IntegrableOn (fun x => f x * φ x) U := by
    intro f φ hf hφ
    obtain ⟨C, hC⟩ := htb φ hφ
    exact Integrable.mul_bdd (c := C) hf hφ.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hC)
  have hφ2 : ∀ φ : E4 → ℝ, IsTestFn U φ → MemLp φ 2 (volume.restrict U) := fun φ hφ =>
    (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict U
  -- `Z(φ) = ∫_U V φ`
  set Zf : (E4 → ℝ) → Ω → ℝ := fun φ ω =>
    ∫ x, W T ω x * (φ x - w x * ∫ y in U, φ y) with hZf
  have hZV : ∀ φ, IsTestFn U φ → ∀ᵐ ω ∂P, Zf φ ω = ∫ x in U, V ω x * φ x := by
    intro φ hφ
    refine hWi.mono fun ω hω => ?_
    set I := ∫ y in U, φ y
    set J := ∫ y in U, W T ω y * w y with hJ
    have h1 := hmul _ φ hω hφ
    have h2 := hmul _ w hω hw.1
    have e1 : Zf φ ω = ∫ x in U, W T ω x * (φ x - w x * I) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      rw [image_eq_zero_of_notMem_tsupport (fun hc => hx (hφ.2.2 hc)),
        image_eq_zero_of_notMem_tsupport (fun hc => hx (hw.1.2.2 hc))]
      ring
    have e2 : ∫ x in U, W T ω x * (φ x - w x * I) = (∫ x in U, W T ω x * φ x) - J * I := by
      have : (fun x => W T ω x * (φ x - w x * I))
          = fun x => W T ω x * φ x - W T ω x * w x * I := by
        funext x
        ring
      rw [this, integral_sub h1 (h2.mul_const I), integral_mul_const]
    have e3 : ∫ x in U, V ω x * φ x = (∫ x in U, W T ω x * φ x) - J * I := by
      have : (fun x => V ω x * φ x) = fun x => W T ω x * φ x - J * φ x := by
        funext x
        simp only [hVdef, ← hJ]
        ring
      have h3 : IntegrableOn φ U := (hφ2 φ hφ).integrable one_le_two
      rw [this, integral_sub h1 (h3.const_mul J), integral_const_mul]
    rw [e1, e2, e3]
  -- the bound for one test
  have hone : ∀ ρ : E4 → ℝ, IsTestFn U ρ →
      ∫⁻ ω, ENNReal.ofReal ((∫ x in U, V ω x * ρ x) ^ 2) ∂P
        ≤ ENNReal.ofReal (B ^ 2 * ∫ x in U, ρ x ^ 2) := by
    intro ρ hρ
    set s := Real.sqrt (∫ x in U, ρ x ^ 2) with hs
    have hρ0 : 0 ≤ ∫ x in U, ρ x ^ 2 := integral_nonneg fun x => sq_nonneg _
    have hs2 : s ^ 2 = ∫ x in U, ρ x ^ 2 := Real.sq_sqrt hρ0
    rcases eq_or_ne s 0 with h0 | h0
    · have hz : ∀ᵐ x ∂volume.restrict U, ρ x = 0 := by
        have h1 : ∫ x in U, ρ x ^ 2 = 0 := by rw [← hs2, h0]; ring
        have h2 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (ρ x))
          (hφ2 ρ hρ).integrable_sq).1 h1
        exact h2.mono fun x hx => pow_eq_zero_iff two_ne_zero |>.1 hx
      have h3 : ∀ ω, ∫ x in U, V ω x * ρ x = 0 := fun ω =>
        integral_eq_zero_of_ae (hz.mono fun x hx => by simp [hx])
      simp [h3]
    set ψ : E4 → ℝ := fun x => s⁻¹ * ρ x with hψdef
    have hψ : IsTestFn U ψ :=
      ⟨contDiff_const.mul hρ.1, hρ.2.1.mul_left,
        (tsupport_mul_subset_right (f := fun _ : E4 => s⁻¹) (g := ρ)).trans hρ.2.2⟩
    have horth : ∫ x in U, ψ x * ψ x = 1 := by
      have : (fun x => ψ x * ψ x) = fun x => (s⁻¹) ^ 2 * ρ x ^ 2 := by
        funext x
        simp only [hψdef]
        ring
      rw [this, integral_const_mul, ← hs2]
      field_simp
    obtain ⟨hL, hsum⟩ := htest 1 (fun _ => ψ) (fun _ => hψ) fun i k => by
      rw [ite_eq_left (Subsingleton.elim i k)]
      exact horth
    have hsum' : ∫ ω, Zf ψ ω ^ 2 ∂P ≤ B ^ 2 := by simpa using hsum
    have hL' : MemLp (Zf ψ) 2 P := hL 0
    have hae : ∀ᵐ ω ∂P, (∫ x in U, V ω x * ρ x) ^ 2 = s ^ 2 * Zf ψ ω ^ 2 := by
      refine (hZV ψ hψ).mono fun ω hω => ?_
      have : (fun x => V ω x * ψ x) = fun x => s⁻¹ * (V ω x * ρ x) := by
        funext x
        simp only [hψdef]
        ring
      rw [hω, this, integral_const_mul]
      field_simp
    rw [lintegral_congr_ae (hae.mono fun ω h => by rw [h]),
      ← ofReal_integral_eq_lintegral_ofReal (hL'.integrable_sq.const_mul _)
        (Eventually.of_forall fun ω => by positivity), integral_const_mul, ← hs2, mul_comm (B ^ 2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum' (sq_nonneg _))
  have htest_memLp : ∀ φ, IsTestFn U φ → MemLp (Zf φ) 2 P := by
    intro φ hφ
    set s := Real.sqrt (∫ x in U, φ x ^ 2) with hs
    have hφ0 : 0 ≤ ∫ x in U, φ x ^ 2 := integral_nonneg fun x => sq_nonneg _
    have h1 : AEStronglyMeasurable (Zf φ) P := by
      have h2 : AEStronglyMeasurable (fun q : Ω × E4 => W T q.1 q.2)
          (P.prod (volume.restrict (closure U))) := hW.aestronglyMeasurable
      have h3 : Continuous fun x => φ x - w x * ∫ y in U, φ y :=
        hφ.1.continuous.sub (hw.1.1.continuous.mul continuous_const)
      have h4 := (h2.mul
        (h3.measurable.comp measurable_snd).aestronglyMeasurable).integral_prod_right'
      refine h4.congr (Eventually.of_forall fun ω => ?_)
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have hx' : x ∉ U := fun h => hx (subset_closure h)
      change W T ω x * (φ x - w x * ∫ y in U, φ y) = 0
      rw [image_eq_zero_of_notMem_tsupport (fun hc => hx' (hφ.2.2 hc)),
        image_eq_zero_of_notMem_tsupport (fun hc => hx' (hw.1.2.2 hc))]
      ring
    refine (memLp_two_iff_integrable_sq h1).2 ⟨h1.pow 2, ?_⟩
    have h5 := hone φ hφ
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _),
      lintegral_congr_ae ((hZV φ hφ).mono fun ω h => by rw [h])]
    exact h5.trans_lt ENNReal.ofReal_lt_top
  -- the basis and the coefficients
  obtain ⟨a, ha, _, e, hea⟩ := TestBasis_exists hU.1 hU.2.2
  set Z : ℕ → Ω → ℝ := fun k => Zf (a k) with hZdef
  have hZL : ∀ n, (∀ i : Fin n, MemLp (Z i) 2 P) ∧ ∑ i : Fin n, ∫ ω, Z i ω ^ 2 ∂P ≤ B ^ 2 := by
    intro n
    refine htest n (fun i => a i) (fun i => ha i) fun i k => ?_
    rw [TestBasis_orthonormal e hea]
    simp only [Fin.val_inj]
  have hZm : ∀ k, MemLp (Z k) 2 P := fun k => (hZL (k + 1)).1 (Fin.last k)
  have hZsum : ∫⁻ ω, ∑' k, ENNReal.ofReal (Z k ω ^ 2) ∂P ≤ ENNReal.ofReal (B ^ 2) := by
    rw [lintegral_tsum fun k =>
      ((hZm k).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal]
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    have h1 : ∀ k, ∫⁻ ω, ENNReal.ofReal (Z k ω ^ 2) ∂P
        = ENNReal.ofReal (∫ ω, Z k ω ^ 2 ∂P) := fun k =>
      (ofReal_integral_eq_lintegral_ofReal (hZm k).integrable_sq
        (Eventually.of_forall fun ω => sq_nonneg _)).symm
    simp_rw [h1]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => integral_nonneg fun ω => sq_nonneg _,
      ← Fin.sum_univ_eq_sum_range fun k => ∫ ω, Z k ω ^ 2 ∂P]
    exact ENNReal.ofReal_le_ofReal (hZL n).2
  have hZfin : ∀ᵐ ω ∂P, Summable fun k => Z k ω ^ 2 := by
    have hm : AEMeasurable (fun ω => ∑' k, ENNReal.ofReal (Z k ω ^ 2)) P :=
      AEMeasurable.tsum fun k =>
        ((hZm k).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
    refine (ae_lt_top' hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZsum)).mono
      fun ω hω => ?_
    exact (ENNReal.summable_toReal hω.ne).congr fun k => ENNReal.toReal_ofReal (sq_nonneg _)
  -- the pairing of `V` with a test is the pairing of the coefficient series
  have hpair : ∀ φ : E4 → ℝ, IsTestFn U φ → ∀ᵐ ω ∂P,
      ∀ g : Lp ℝ 2 (volume.restrict U), (∀ k, inner ℝ (e k) g = Z k ω) →
        ∫ x in U, V ω x * φ x = ∫ x in U, g x * φ x := by
    intro φ hφ
    set Φ := (hφ2 φ hφ).toLp φ with hΦ
    set co : ℕ → ℝ := fun k => inner ℝ (e k) Φ with hco
    set ρ : ℕ → E4 → ℝ := fun n x => φ x - ∑ k ∈ Finset.range n, co k * a k x with hρdef
    have hρ : ∀ n, IsTestFn U (ρ n) := by
      intro n
      have h1 : ∀ m, IsTestFn U fun x => φ x - ∑ k ∈ Finset.range m, co k * a k x := by
        intro m
        induction m with
        | zero => simpa using hφ
        | succ m ih =>
          have h2 : IsTestFn U fun x => co m * a m x :=
            ⟨contDiff_const.mul (ha m).1, (ha m).2.1.mul_left,
              (tsupport_mul_subset_right (f := fun _ : E4 => co m) (g := a m)).trans
                (ha m).2.2⟩
          have h3 : (fun x => φ x - ∑ k ∈ Finset.range (m + 1), co k * a k x)
              = (fun x => φ x - ∑ k ∈ Finset.range m, co k * a k x)
                - fun x => co m * a m x := by
            funext x
            simp only [Finset.sum_range_succ, Pi.sub_apply]
            ring
          rw [h3]
          refine ⟨ih.1.sub h2.1, ih.2.1.sub h2.2.1, ?_⟩
          exact (tsupport_sub _ _).trans (union_subset ih.2.2 h2.2.2)
      exact h1 n
    have hnorm : Tendsto (fun n => ∫ x in U, ρ n x ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => Φ - ∑ k ∈ Finset.range n, co k • e k) atTop (𝓝 0) := by
        have h2 := (e.hasSum_repr Φ).tendsto_sum_nat
        simp only [e.repr_apply_apply] at h2
        have h3 := (tendsto_const_nhds (x := Φ)).sub h2
        rwa [sub_self] at h3
      have h4 := h1.norm.pow 2
      rw [norm_zero, zero_pow two_ne_zero] at h4
      refine h4.congr fun n => ?_
      have h5 : Φ - ∑ k ∈ Finset.range n, co k • e k = (hφ2 _ (hρ n)).toLp (ρ n) := by
        refine Lp.ext ?_
        have h6 : ∀ᵐ x ∂volume.restrict U, ∀ k : ℕ, (e k : E4 → ℝ) x = a k x :=
          ae_all_iff.2 hea
        have h7 : ∀ᵐ x ∂volume.restrict U, ∀ k : ℕ, (co k • e k) x = co k * e k x :=
          ae_all_iff.2 fun k => Lp.coeFn_smul (co k) (e k)
        have h8 : ∀ᵐ x ∂volume.restrict U, (∑ k ∈ Finset.range n, co k • e k) x
            = ∑ k ∈ Finset.range n, (co k • e k) x :=
          (Lp.coeFn_finsetSum (Finset.range n) fun k => co k • e k).mono fun x hx => by
            simpa using hx
        filter_upwards [Lp.coeFn_sub Φ (∑ k ∈ Finset.range n, co k • e k),
          (hφ2 φ hφ).coeFn_toLp, (hφ2 _ (hρ n)).coeFn_toLp, h6, h7, h8]
          with x h9 h10 h11 h12 h13 h14
        rw [h9, h11, Pi.sub_apply, h14, h10]
        simp only [hρdef, h13, h12]
      rw [h5, Q7_bound_sq]
    have hD : ∀ᵐ ω ∂P, ∀ n, ∫ x in U, V ω x * ρ n x
        = (∫ x in U, V ω x * φ x) - ∑ k ∈ Finset.range n, co k * Z k ω := by
      have h1 : ∀ᵐ ω ∂P, ∀ k, Z k ω = ∫ x in U, V ω x * a k x :=
        ae_all_iff.2 fun k => hZV _ (ha k)
      filter_upwards [h1, hVi] with ω hω hV n
      have h2 : ∀ k, IntegrableOn (fun x => co k * (V ω x * a k x)) U := fun k =>
        (hmul _ _ hV (ha k)).const_mul _
      have h3 : (fun x => V ω x * ρ n x)
          = fun x => V ω x * φ x - ∑ k ∈ Finset.range n, co k * (V ω x * a k x) := by
        funext x
        simp only [hρdef, mul_sub, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
      rw [h3, integral_sub (hmul _ _ hV hφ) (integrable_finsetSum _ fun k _ => h2 k),
        integral_finsetSum _ fun k _ => h2 k]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, hω k])
    set D : ℕ → Ω → ℝ := fun n ω =>
      (∫ x in U, V ω x * φ x) - ∑ k ∈ Finset.range n, co k * Z k ω with hDdef
    have hDm : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (D n ω ^ 2)) P := by
      intro n
      have h1 : AEStronglyMeasurable (fun ω => ∫ x in U, V ω x * φ x) P :=
        (htest_memLp φ hφ).aestronglyMeasurable.congr (hZV φ hφ)
      exact ((h1.aemeasurable.sub (Finset.aemeasurable_fun_sum _ fun k _ =>
        (hZm k).aestronglyMeasurable.aemeasurable.const_mul _)).pow_const 2).ennreal_ofReal
    have hDlim : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (D n ω ^ 2) ∂P) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ENNReal.ofReal (B ^ 2 * ∫ x in U, ρ n x ^ 2)) atTop (𝓝 0) := by
        have h2 := ENNReal.tendsto_ofReal (hnorm.const_mul (B ^ 2))
        rwa [mul_zero, ENNReal.ofReal_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun n => zero_le) fun n => ?_
      refine le_of_eq_of_le (lintegral_congr_ae (hD.mono fun ω h => ?_)) (hone _ (hρ n))
      simp only [hDdef, h n]
    have hfat : ∫⁻ ω, liminf (fun n => ENNReal.ofReal (D n ω ^ 2)) atTop ∂P = 0 :=
      le_antisymm ((lintegral_liminf_le' hDm).trans_eq hDlim.liminf_eq) zero_le
    have h0 := (lintegral_eq_zero_iff' (by
      exact AEMeasurable.liminf hDm)).1 hfat
    filter_upwards [h0] with ω hω g hg
    have hS : HasSum (fun k => co k * Z k ω) (inner ℝ g Φ) := by
      refine (e.hasSum_inner_mul_inner g Φ).congr_fun fun k => ?_
      rw [real_inner_comm (e k) g, hg k, mul_comm]
    have hlim : Tendsto (fun n => ENNReal.ofReal (D n ω ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (((∫ x in U, V ω x * φ x) - inner ℝ g Φ) ^ 2))) :=
      ENNReal.tendsto_ofReal ((tendsto_const_nhds.sub hS.tendsto_sum_nat).pow 2)
    rw [hlim.liminf_eq, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hω
    have h1 : (∫ x in U, V ω x * φ x) - inner ℝ g Φ = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hω (sq_nonneg _))
    rw [sub_eq_zero.1 h1, L2.inner_def]
    refine integral_congr_ae ((hφ2 φ hφ).coeFn_toLp.mono fun x hx => ?_)
    simp only [hΦ, hx, RCLike.inner_apply, conj_trivial]
    ring
  -- `V` is the coefficient series
  obtain ⟨S, hSc, hSt, hSdet⟩ := Q7_bound_countable hU.1
  have hVn : ∀ᵐ ω ∂P, ∫⁻ x in U, ‖V ω x‖ₑ ^ 2 = ∑' k, ENNReal.ofReal (Z k ω ^ 2) := by
    have h1 := (ae_ball_iff hSc).2 fun φ hφ => hpair φ (hSt φ hφ)
    filter_upwards [h1, hZfin, hVi] with ω hω hsum hV
    have hmem : Memℓp (fun k => Z k ω) 2 := by
      refine memℓp_gen ?_
      simpa [Real.norm_eq_abs] using hsum
    set g : Lp ℝ 2 (volume.restrict U) := e.repr.symm ⟨_, hmem⟩ with hg
    have hgk : ∀ k, inner ℝ (e k) g = Z k ω := by
      intro k
      rw [← e.repr_apply_apply, hg, LinearIsometryEquiv.apply_symm_apply]
    have hgi : IntegrableOn (g : E4 → ℝ) U := (Lp.memLp g).integrable one_le_two
    have heq : ∀ᵐ x ∂volume.restrict U, V ω x - g x = 0 := by
      refine hSdet (fun x => V ω x - g x) (hV.sub hgi) fun φ hφ => ?_
      simp_rw [sub_mul]
      rw [integral_sub (hmul _ _ hV (hSt φ hφ)) (hmul _ _ hgi (hSt φ hφ)),
        hω φ hφ g hgk, sub_self]
    have hnorm : ‖g‖ ^ 2 = ∑' k, Z k ω ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← e.tsum_inner_mul_inner g g]
      exact tsum_congr fun k => by rw [real_inner_comm (e k), hgk k, pow_two]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) hsum, ← hnorm,
      ← Q7_bound_lintegral g]
    exact lintegral_congr_ae (heq.mono fun x hx => by
      change ‖V ω x‖ₑ ^ 2 = ‖g x‖ₑ ^ 2
      rw [sub_eq_zero.1 hx])
  -- conclusion
  have hWm : AEStronglyMeasurable (fun q : Ω × E4 => W T q.1 q.2)
      (P.prod (volume.restrict U)) := by
    have e1 : ∀ s : Set E4, P.prod (volume.restrict s)
        = (P.prod volume).restrict (univ ×ˢ s) := fun s => by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    refine hW.aestronglyMeasurable.mono_measure ?_
    rw [e1, e1]
    exact Measure.restrict_mono (prod_mono subset_rfl subset_closure) le_rfl
  have hdm : AEStronglyMeasurable d (P.prod (volume.restrict U)) := by
    have h1 : AEStronglyMeasurable (fun q : Ω × E4 => W T q.1 q.2 * w q.2)
        (P.prod (volume.restrict U)) :=
      hWm.mul (hw.1.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    exact (hWm.sub h1.integral_prod_right'.comp_fst).const_mul c
  have hle : eLpNorm d 2 (P.prod (volume.restrict U)) ≤ ENNReal.ofReal (|c| * B) := by
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := P.prod (volume.restrict U)) (f := d)
      (p := 2) two_ne_zero hdm
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at h1
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [h1, lintegral_prod _ (hdm.enorm.pow_const 2)]
    have h2 : ∀ᵐ ω ∂P, ∫⁻ x in U, ‖d (ω, x)‖ₑ ^ 2
        = ENNReal.ofReal (c ^ 2) * ∑' k, ENNReal.ofReal (Z k ω ^ 2) := by
      refine hVn.mono fun ω hω => ?_
      have h3 : ∀ x, ‖d (ω, x)‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) * ‖V ω x‖ₑ ^ 2 := by
        intro x
        change ‖c * V ω x‖ₑ ^ 2 = _
        rw [enorm_mul, mul_pow, Real.enorm_eq_ofReal_abs c,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      simp_rw [h3]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hω]
    rw [lintegral_congr_ae h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_pow (by positivity), mul_pow, sq_abs,
      ENNReal.ofReal_mul (sq_nonneg c)]
    exact mul_le_mul_right hZsum _
  exact ⟨hle.trans_lt ENNReal.ofReal_lt_top, hle⟩

/-! ### The statement -/

theorem Q7_bound_holds (h1 : MainTheorem) (h2 : Q7_tested) (h3 : Q7_cutoff) : Q7_bound := by
  intro ν hν U hU w hw
  obtain ⟨χ₀, hχ₀⟩ := h1.admissible_exists
  obtain ⟨Ω₀, _, P₀, _, X₀, F₀, hin₀⟩ := h1.input_exists χ₀ hχ₀
  obtain ⟨Xlim₀, D₀, v₀, W₀, hc₀⟩ := h1.construction_exists χ₀ hχ₀ Ω₀ P₀ X₀ F₀ hin₀
  obtain ⟨C₀, hC₀⟩ := h2 χ₀ hχ₀ U hU w hw
  refine ⟨|ν / nuStar| * |C₀|, fun χ hχ Ω _ P _ X F hin Xlim D v W hc T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  set B := |C₀| * T ^ (-(1 / 5 : ℝ)) with hBdef
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hT0.le _)
  have hB2 : (C₀ * T ^ (-(1 / 5 : ℝ))) ^ 2 = B ^ 2 := by
    rw [hBdef, mul_pow, mul_pow, sq_abs]
  obtain ⟨_, hlim, _⟩ := hc.limits T hT0
  have hW := (hlim _ hU.1.2.1.isCompact_closure).2.2.1
  have hwi : ∫ x, w x = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun hc => hx (hw.1.2.2 hc))]
    exact hw.2.2
  have htest : ∀ (m : ℕ) (φ : Fin m → E4 → ℝ), (∀ i, IsTestFn U (φ i)) →
      (∀ i k, ∫ x in U, φ i x * φ k x = if i = k then 1 else 0) →
      let Z : Fin m → Ω → ℝ := fun i ω =>
        ∫ x, W T ω x * (φ i x - w x * ∫ y in U, φ i y)
      (∀ i, MemLp (Z i) 2 P) ∧ ∑ i, ∫ ω, Z i ω ^ 2 ∂P ≤ B ^ 2 := by
    intro m φ hφ horth Z
    obtain ⟨hL, hsum⟩ := hC₀ Ω₀ P₀ X₀ F₀ hin₀ Xlim₀ D₀ v₀ W₀ hc₀ T hT m φ hφ horth
    set ψ : Fin m → E4 → ℝ := fun i x => φ i x - w x * ∫ y in U, φ i y with hψ
    have hψt : ∀ i, IsTestFn univ (ψ i) := fun i =>
      ⟨(hφ i).1.sub (hw.1.1.mul contDiff_const), (hφ i).2.1.sub hw.1.2.1.mul_right,
        subset_univ _⟩
    have hψ0 : ∀ i, ∫ x, ψ i x = 0 := by
      intro i
      have hi : Integrable (φ i) :=
        (hφ i).1.continuous.integrable_of_hasCompactSupport (hφ i).2.1
      have hwint : Integrable w :=
        hw.1.1.continuous.integrable_of_hasCompactSupport hw.1.2.1
      have e1 : ∫ y in U, φ i y = ∫ y, φ i y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
          image_eq_zero_of_notMem_tsupport (fun hc => hx ((hφ i).2.2 hc))
      simp only [hψ]
      rw [integral_sub hi (hwint.mul_const _), integral_mul_const, hwi, one_mul, e1, sub_self]
    have hlaw := h3 χ₀ hχ₀ χ hχ Ω₀ P₀ X₀ F₀ hin₀ Xlim₀ D₀ v₀ W₀ hc₀ Ω P X F hin Xlim D v W hc
      T hT0 m ψ hψt hψ0
    have hi : ∀ i, IdentDistrib (fun ω => ∫ x, W₀ T ω x * ψ i x) (Z i) P₀ P := fun i =>
      hlaw.comp (measurable_pi_apply i)
    refine ⟨fun i => (hi i).memLp_iff.1 (hL i), ?_⟩
    rw [← hB2]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hsum
    exact ((hi i).comp (measurable_id.pow_const 2)).integral_eq.symm
  have h := Q7_bound_space P hU.1 hw hW hB htest (ν / nuStar)
  have e : |ν / nuStar| * B = |ν / nuStar| * |C₀| * T ^ (-(1 / 5 : ℝ)) := by
    rw [hBdef]
    ring
  rw [e] at h
  exact h

end D4

#print axioms D4.Q7_bound_holds
