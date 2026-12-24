-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
`R12_tested`: `Z_N → c_0 + W(T)` on tests (l.1506-1510).
-/
import D4.Construction
import D4.Proofs.Shared.SvalRec

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

/-- A source `e^{2d} j(b + d)`, `d = A + f - v`, with `j` bounded and nondecreasing and
`f` of logarithmic growth is allowed in lem:heat. -/
private lemma R12_tested_source (j : ℝ → ℝ) (hjc : Continuous j) (hjm : Monotone j)
    (hj0 : ∀ z, 0 ≤ j z) (M : ℝ) (hjM : ∀ z, j z ≤ M) (f : E4 → ℝ) (hfc : Continuous f)
    (C : ℝ) (hfC : ∀ x, |f x| ≤ C * Real.log (2 + ‖x‖)) (A b : ℝ) :
    IsSource (fun y v => Real.exp (2 * (A + f y - v)) * j (b + (A + f y - v))) := by
  have hM : 0 ≤ M := (hj0 0).trans (hjM 0)
  have hc : Continuous fun q : E4 × ℝ => A + f q.1 - q.2 :=
    (continuous_const.add (hfc.comp continuous_fst)).sub continuous_snd
  have hcont : Continuous fun q : E4 × ℝ =>
      Real.exp (2 * (A + f q.1 - q.2)) * j (b + (A + f q.1 - q.2)) :=
    (Real.continuous_exp.comp (continuous_const.mul hc)).mul
      (hjc.comp (continuous_const.add hc))
  refine ⟨hcont.measurable, fun y => ?_, fun y => ?_, fun y v _ => ?_, ?_⟩
  · exact (hcont.comp (Continuous.prodMk_right y)).continuousOn
  · intro v _ w _ hvw
    refine mul_le_mul ?_ (hjm (by linarith)) (hj0 _) (Real.exp_pos _).le
    exact Real.exp_le_exp.2 (by linarith)
  · exact mul_nonneg (Real.exp_pos _).le (hj0 _)
  · set k : ℕ := ⌈2 * C⌉₊ with hk
    refine ⟨Real.exp (2 * A) * 2 ^ k * M, k, fun y v hv => ?_⟩
    have hlog : 0 ≤ Real.log (2 + ‖y‖) :=
      Real.log_nonneg (by linarith [norm_nonneg y])
    have h1 : 2 * f y ≤ (k : ℝ) * Real.log (2 + ‖y‖) := by
      have h2 : 2 * f y ≤ 2 * C * Real.log (2 + ‖y‖) := by
        have := (le_abs_self (f y)).trans (hfC y)
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlog)
    have h3 : Real.exp (2 * f y) ≤ 2 ^ k * (1 + ‖y‖) ^ k := by
      refine (Real.exp_le_exp.2 h1).trans ?_
      rw [Real.exp_nat_mul, Real.exp_log (by linarith [norm_nonneg y]), ← mul_pow]
      exact pow_le_pow_left₀ (by linarith [norm_nonneg y]) (by linarith [norm_nonneg y]) _
    have h4 : Real.exp (2 * (A + f y - v)) ≤ Real.exp (2 * A) * (2 ^ k * (1 + ‖y‖) ^ k) := by
      refine (Real.exp_le_exp.2 (show 2 * (A + f y - v) ≤ 2 * A + 2 * f y by linarith)).trans ?_
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    have h5 := mul_le_mul h4 (hjM (b + (A + f y - v))) (hj0 _)
      (mul_nonneg (Real.exp_pos (2 * A)).le
        (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)
          (pow_nonneg (by linarith [norm_nonneg y] : (0 : ℝ) ≤ 1 + ‖y‖) k)))
    exact h5.trans (le_of_eq (by ring))

/-- An inequality for a.e. `ω` and then a.e. `x` holds a.e. on the product. -/
private lemma R12_tested_ae_le {P : Measure Ω} [SFinite P] {ν : Measure E4} [SFinite ν]
    {f g : Ω × E4 → ℝ} (hf : AEMeasurable f (P.prod ν)) (hg : AEMeasurable g (P.prod ν))
    (h : ∀ᵐ ω ∂P, ∀ᵐ x ∂ν, f (ω, x) ≤ g (ω, x)) : ∀ᵐ q ∂P.prod ν, f q ≤ g q := by
  have h1 := Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  have h2 := Measure.ae_ae_of_ae_prod hg.ae_eq_mk
  have h3 : ∀ᵐ q ∂P.prod ν, hf.mk f q ≤ hg.mk g q := by
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_le hf.measurable_mk hg.measurable_mk)).2 ?_
    filter_upwards [h, h1, h2] with ω a b c
    filter_upwards [a, b, c] with x a b c
    rwa [← b, ← c]
  filter_upwards [h3, hf.ae_eq_mk, hg.ae_eq_mk] with q a b c
  rwa [b, c]

/-- A lattice pairing is a finite sum over the cells. -/
private lemma R12_tested_sum (N : ℝ) (φ : E4 → ℝ) (hφ : Integrable φ) (s : Finset Z4)
    (hs : ∀ z, φ z ≠ 0 → cell N z ∈ s) (g : Z4 → ℝ) :
    latticePairing N g φ = ∑ x ∈ s, g x * ∫ z in cell N ⁻¹' {x}, φ z := by
  classical
  have hcell : Measurable (cell N) := by
    refine measurable_pi_iff.2 fun i => Int.measurable_floor.comp ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).measurable).const_mul N
  have hm : ∀ x : Z4, MeasurableSet (cell N ⁻¹' {x}) := fun x =>
    hcell (measurableSet_singleton x)
  have e : ∀ z, embed N g z * φ z = ∑ x ∈ s, g x * (cell N ⁻¹' {x}).indicator φ z := by
    intro z
    show g (cell N z) * φ z = _
    by_cases hz : φ z = 0
    · rw [hz, mul_zero]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      rw [Set.indicator_apply]
      split <;> simp [hz]
    · rw [Finset.sum_eq_single (cell N z)]
      · rw [Set.indicator_of_mem (show z ∈ cell N ⁻¹' {cell N z} from rfl)]
      · intro x _ hx
        rw [Set.indicator_of_notMem (show z ∉ cell N ⁻¹' {x} from fun h => hx h.symm), mul_zero]
      · intro h
        exact absurd (hs z hz) h
  unfold latticePairing
  simp_rw [e]
  rw [integral_finsetSum _ fun x _ => (hφ.indicator (hm x)).const_mul _]
  exact Finset.sum_congr rfl fun x _ => by rw [integral_const_mul, integral_indicator (hm x)]

/-- The weights of the cells have total size at most `‖φ‖₁`. -/
private lemma R12_tested_coeff (N : ℝ) (φ : E4 → ℝ) (hφ : Integrable φ) (s : Finset Z4) :
    ∑ x ∈ s, |∫ z in cell N ⁻¹' {x}, φ z| ≤ ∫ z, |φ z| := by
  have hcell : Measurable (cell N) := by
    refine measurable_pi_iff.2 fun i => Int.measurable_floor.comp ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).measurable).const_mul N
  have hm : ∀ x : Z4, MeasurableSet (cell N ⁻¹' {x}) := fun x =>
    hcell (measurableSet_singleton x)
  have hd : (s : Set Z4).Pairwise (Function.onFun Disjoint fun x => cell N ⁻¹' {x}) := by
    intro x _ y _ hxy
    exact Set.disjoint_left.2 fun z hx hy => hxy (by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
      rw [← hx, hy])
  calc ∑ x ∈ s, |∫ z in cell N ⁻¹' {x}, φ z|
      ≤ ∑ x ∈ s, ∫ z in cell N ⁻¹' {x}, |φ z| :=
        Finset.sum_le_sum fun x _ => abs_integral_le_integral_abs
    _ = ∫ z in ⋃ x ∈ s, cell N ⁻¹' {x}, |φ z| :=
        (integral_biUnion_finset s (fun x _ => hm x) hd fun x _ => hφ.abs.integrableOn).symm
    _ ≤ ∫ z, |φ z| := setIntegral_le_integral hφ.abs (ae_of_all _ fun z => abs_nonneg _)

/-- The sites met by a ball of radius `R` lie within `(R + 2) N`. -/
private lemma R12_tested_sites (N R : ℝ) (hN : 1 ≤ N) (_hR : 0 ≤ R) (φ : E4 → ℝ)
    (hφ : ∀ z, φ z ≠ 0 → ‖z‖ ≤ R) :
    ∃ s : Finset Z4, (∀ z, φ z ≠ 0 → cell N z ∈ s) ∧ ∀ x ∈ s, ‖toE x‖ ≤ (R + 2) * N := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin 4 =>
      Finset.Icc (-⌈(R + 2) * N⌉) ⌈(R + 2) * N⌉).filter (fun x => ‖toE x‖ ≤ (R + 2) * N),
    fun z hz => ?_, fun x hx => (Finset.mem_filter.1 hx).2⟩
  have hN0 : (0 : ℝ) ≤ N := zero_le_one.trans hN
  have hd : ‖toE (cell N z) - N • z‖ ≤ 2 := by
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_)).trans ?_
    · have h1 := Int.floor_le (N * z i)
      have h2 := Int.lt_floor_add_one (N * z i)
      have e : (toE (cell N z) - N • z) i = (⌊N * z i⌋ : ℝ) - N * z i := by
        simp [toE, cell]
      rw [e, Real.norm_eq_abs, sq_abs]
      nlinarith
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [show ((4 : ℕ) • (1 : ℝ)) = 2 ^ 2 by norm_num]
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hnorm : ‖toE (cell N z)‖ ≤ (R + 2) * N := by
    have h1 : ‖toE (cell N z)‖ ≤ ‖N • z‖ + ‖toE (cell N z) - N • z‖ :=
      norm_le_norm_add_norm_sub' _ _
    rw [norm_smul, Real.norm_of_nonneg hN0] at h1
    have h2 : N * ‖z‖ ≤ N * R := mul_le_mul_of_nonneg_left (hφ z hz) hN0
    nlinarith
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_, hnorm⟩
  have h3 : |((cell N z i : ℤ) : ℝ)| ≤ (⌈(R + 2) * N⌉ : ℝ) := by
    have := PiLp.norm_apply_le (toE (cell N z)) i
    rw [Real.norm_eq_abs] at this
    exact this.trans (hnorm.trans (Int.le_ceil _))
  have h4 : |cell N z i| ≤ ⌈(R + 2) * N⌉ := by exact_mod_cast h3
  exact abs_le.1 h4

/-- `S_n` of fields that are integrable in `ω` is integrable. -/
private lemma R12_tested_integrable_sval {P : Measure Ω} (H : Ω → Z4 → ℝ)
    (hH : ∀ x, Integrable (fun ω => H ω x) P) (n : ℕ) :
    ∀ x, Integrable (fun ω => Sval (H ω) n x) P := by
  induction n with
  | zero =>
    intro x
    simp only [shared_sval_zero]
    exact hH x
  | succ n ih =>
    intro x
    have hw : Integrable (fun ω => LatticeProb.walkOp (Sval (H ω) n) x) P := by
      simp only [LatticeProb.walkOp_eq_sum_dir]
      exact (integrable_finsetSum _ fun a _ => ih _).div_const _
    simp only [shared_sval_succ]
    exact (hH x).sup hw

theorem R12_tested_holds (h06 : R06_removeBarrier) (h07 : R07_shift) (h08 : R08_default)
    (c21 : C21_coefficients) (c26 : C26_chargeLimit) (e12 : E12_evolutionLimit)
    (r04 : R04_finite) (r05 : R05_pinned) (h03 : H03_comparison) (h07m : H07_measurable)
    (s13 : S13_pinnedGrowth) (h01 : H01_finitePoints) : R12_tested := by
  intro χ hχ T hT
  obtain ⟨J, Jlim, hJ, Jinf, hpos, hlim, hpin⟩ := coefficients_of_pieces c21 c26 e12 r04 r05 χ hχ
  set c0 : ℝ := Real.log Jinf / 2 with hc0
  refine ⟨c0, ?_⟩
  intro Ω _ P _ Nk h Fl X F Xlim D hC v W hW φ hφ
  have hin := hC.coupling.input
  have hJm : Measurable Jlim := hJ.lim_continuous.measurable
  have hJ0 : ∀ z, 0 ≤ Jlim z := fun z =>
    ge_of_tendsto' ((hJ.lim_uniform |z|).tendsto_at ⟨neg_abs_le z, le_abs_self z⟩)
      fun k => hJ.nonneg _ Nat.one_le_two_pow z
  have hJle : ∀ z, Jlim z ≤ Jinf := fun z => hJ.lim_monotone.ge_of_tendsto hlim z
  have hFm : Measurable (Function.uncurry F) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => hin.pinned.continuous ω)
      (fun x => hin.pinned.measurable x)
  have hFm' : Measurable (fun q : Ω × E4 × ℝ => F q.2.1 q.1) :=
    hFm.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  have hsrc : ∀ᵐ ω ∂P, ∀ b A : ℝ, IsSource (cutSource Jlim b A fun x => F x ω) ∧
      IsSource (lawSource A fun x => F x ω) := by
    filter_upwards [s13 χ hχ Ω P X F hin] with ω hω
    intro b A
    refine ⟨?_, isSource_lawSource _ _ (hin.pinned.continuous ω) hω⟩
    obtain ⟨C, hFC⟩ := hω
    exact R12_tested_source Jlim hJ.lim_continuous hJ.lim_monotone hJ0 Jinf hJle _
      (hin.pinned.continuous ω) C hFC A b
  -- solutions of the two equations
  have hsols : ∀ g : ℕ → Ω → E4 → ℝ → ℝ,
      (∀ b, Measurable fun q : Ω × E4 × ℝ => g b q.1 q.2.1 q.2.2) →
      (∀ b, ∀ᵐ ω ∂P, IsSource (g b ω)) → ∃ u, Sols P D g u := by
    intro g hg hs
    have : ∀ b : ℕ, ∃ u : Ω → ℝ → E4 → ℝ≥0∞, 1 ≤ b →
        Measurable (fun q : Ω × ℝ × E4 => u q.1 q.2.1 q.2.2) ∧
          ∀ᵐ ω ∂P, Solves (D b ω) (g b ω) (u ω) := by
      intro b
      by_cases hb : 1 ≤ b
      · obtain ⟨u, hu⟩ := h07m Ω P (D b) (g b) (hC.barrier b hb).measurable (hg b)
          (by filter_upwards [hC.good, hs b] with ω h1 h2 using ⟨h1 b hb, h2⟩)
        exact ⟨u, fun _ => hu⟩
      · exact ⟨fun _ _ _ => 0, fun h => absurd h hb⟩
    choose u hu using this
    exact ⟨u, hu⟩
  have hu' : ∀ A : ℕ, ∃ u, Sols P D (fun b ω => cutSource Jlim b A fun x => F x ω) u := by
    intro A
    refine hsols _ (fun b => ?_) (fun b => ?_)
    · unfold cutSource
      fun_prop
    · filter_upwards [hsrc] with ω h using (h _ _).1
  have hz' : ∀ A : ℕ, ∃ z, Sols P D (fun _ ω => lawSource (A + c0) fun x => F x ω) z := by
    intro A
    refine hsols _ (fun b => ?_) (fun b => ?_)
    · unfold lawSource
      fun_prop
    · filter_upwards [hsrc] with ω h using (h 0 _).2
  choose u hu using hu'
  choose z hz using hz'
  -- the test function
  have hφc : Continuous φ := hφ.1.continuous
  have hφs : HasCompactSupport φ := hφ.2.1
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφs
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, φ x ≠ 0 → ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := (IsCompact.isBounded hφs).exists_norm_le
    exact ⟨max R 0, le_max_right _ _, fun x hx =>
      (hR x (subset_tsupport φ hx)).trans (le_max_left _ _)⟩
  obtain ⟨M, hM⟩ := hφs.exists_bound_of_continuous hφc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set K : Set E4 := Metric.closedBall 0 R with hKdef
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hφK : ∀ x, x ∉ K → φ x = 0 := by
    intro x hx
    by_contra hne
    exact hx (by simpa [hKdef] using hR x hne)
  set ν : Measure E4 := volume.restrict K with hν
  have : IsFiniteMeasure ν := ⟨by
    rw [hν, Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  have hrestrict : ∀ f : E4 → ℝ, ∫ x, f x * φ x ∂ν = ∫ x, f x * φ x := fun f =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hφK x hx, mul_zero]
  have hφae : AEStronglyMeasurable (fun q : Ω × E4 => φ q.2) (P.prod ν) :=
    (hφc.measurable.comp measurable_snd).aestronglyMeasurable
  obtain ⟨wA, hlimK, _⟩ := hW.limits T hT
  obtain ⟨hv1, hwA, hWm, hbA, hAW⟩ := hlimK K hKc
  -- the limit in `b` at the level `A`
  set Z : ℕ → Ω × E4 → ℝ := fun A q => (⨆ b, u A (b + 1) q.1 T q.2).toReal with hZ
  have humeas : ∀ A b, 1 ≤ b → Measurable (fun q : Ω × E4 => u A b q.1 T q.2) := fun A b hb =>
    (hu A b hb).1.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hzmeas : ∀ A b, 1 ≤ b → Measurable (fun q : Ω × E4 => (z A b q.1 T q.2).toReal) :=
    fun A b hb => ((hz A b hb).1.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).ennreal_toReal
  have hsupm : ∀ A, Measurable (fun q : Ω × E4 => ⨆ b, u A (b + 1) q.1 T q.2) := fun A =>
    Measurable.iSup fun b => humeas A (b + 1) (by omega)
  have hZm : ∀ A, Measurable (Z A) := fun A => (hsupm A).ennreal_toReal
  -- the sandwich between the integer levels
  have hsand : ∀ A : ℕ, 0 ≤ (A : ℝ) + c0 → ∀ᵐ q ∂P.prod ν,
      wA (⌊(A : ℝ) + c0⌋₊ + 1) q.1 q.2 ≤ Z A q - (A + c0) ∧
      Z A q - (A + c0) ≤ wA ⌊(A : ℝ) + c0⌋₊ q.1 q.2 := by
    intro A hA
    set Bm : ℕ := ⌊(A : ℝ) + c0⌋₊ with hBm
    set Bp : ℕ := Bm + 1 with hBp
    have hBm_le : (Bm : ℝ) ≤ A + c0 := Nat.floor_le hA
    have hBp_ge : (A : ℝ) + c0 ≤ (Bp : ℝ) := by
      rw [hBp]; push_cast; exact (Nat.lt_floor_add_one _).le
    have hR06 := (h06 χ hχ J Jlim hJ hpin Ω P Nk h Fl X F Xlim D hC A (u A) (hu A) T hT).2.1
    have hfin : ∀ᵐ ω ∂P, ∀ᵐ x ∂ν, (⨆ b, u A (b + 1) ω T x) < ∞ := by
      obtain ⟨C, hCne, hCle⟩ := hR06 K hKc
      have hm : Measurable fun ω => ∫⁻ x, (⨆ b, u A (b + 1) ω T x) ∂ν :=
        Measurable.lintegral_prod_right' (hsupm A)
      filter_upwards [ae_lt_top hm (ne_top_of_le_ne_top hCne hCle)] with ω hω
      exact ae_lt_top ((hsupm A).comp measurable_prodMk_left) hω.ne
    have h7 := h07 χ hχ J Jlim hJ Jinf hpos hlim Ω P X F D hin hC.barrier hC.good hC.mono A hA
      (u A) (z A) (hu A) (hz A) T hT
    have hsz : ∀ᵐ ω ∂P, ∀ b : ℕ, 1 ≤ b →
        Solves (D b ω) (lawSource (A + c0) fun x => F x ω) (z A b ω) := by
      refine ae_all_iff.2 fun b => ?_
      by_cases hb : 1 ≤ b
      · filter_upwards [(hz A b hb).2] with ω h _ using h
      · exact ae_of_all _ fun ω h => absurd h hb
    have hsv : ∀ B : ℕ, ∀ᵐ ω ∂P, ∀ b : ℕ, 1 ≤ b →
        Solves (D b ω) (lawSource B fun x => F x ω) (v b B ω) ∧
        ∀ᵐ x : E4, ∀ t, v b B ω t x ≠ ∞ := by
      intro B
      refine ae_all_iff.2 fun b => ?_
      by_cases hb : 1 ≤ b
      · filter_upwards [hW.solves b B hb, hW.finite b B hb] with ω h1 h2 _
        exact ⟨(heatSolves_iff _ _ _ _).1 h1, h2.1⟩
      · exact ae_of_all _ fun ω h => absurd h hb
    have hpoint : ∀ᵐ ω ∂P, ∀ᵐ x ∂ν,
        (∀ b : ℕ, 1 ≤ b →
          (v b Bp ω T x).toReal - Bp ≤ (z A b ω T x).toReal - (A + c0) ∧
          (z A b ω T x).toReal - (A + c0) ≤ (v b Bm ω T x).toReal - Bm) ∧
        Tendsto (fun n => (z A (n + 1) ω T x).toReal) atTop (𝓝 (Z A (ω, x))) := by
      filter_upwards [hC.good, hC.mono, hsrc, hsz, hsv Bm, hsv Bp, h7, hfin] with
        ω hg hmo hs hzω hvm hvp h7ω hfinω
      have hfp : ∀ᵐ x : E4, ∀ b : ℕ, 1 ≤ b → FinitePot (D b ω) x := by
        refine ae_all_iff.2 fun b => ?_
        by_cases hb : 1 ≤ b
        · filter_upwards [(h01 _ (hg b hb)).1] with x hx _ using hx
        · exact ae_of_all _ fun x h => absurd h hb
      have hfm : ∀ᵐ x : E4, ∀ b : ℕ, 1 ≤ b → ∀ t, v b Bm ω t x ≠ ∞ := by
        refine ae_all_iff.2 fun b => ?_
        by_cases hb : 1 ≤ b
        · filter_upwards [(hvm b hb).2] with x hx _ using hx
        · exact ae_of_all _ fun x h => absurd h hb
      filter_upwards [ae_restrict_of_ae hfp, ae_restrict_of_ae hfm, ae_restrict_of_ae h7ω, hfinω]
        with x hx hxm hx7 hxfin
      set f : E4 → ℝ := fun y => F y ω with hf
      have hsl : IsSource (lawSource (A + c0) f) := (hs 0 _).2
      have hcmp : ∀ b : ℕ, 1 ≤ b →
          v b Bp ω T x ≤ z A b ω T x + ENNReal.ofReal ((Bp : ℝ) - (A + c0)) ∧
          z A b ω T x ≤ v b Bm ω T x + ENNReal.ofReal ((A : ℝ) + c0 - Bm) := by
        intro b hb
        constructor
        · refine h03 _ _ (hg b hb) (hg b hb) le_rfl (lawSource Bp f) (lawSource (A + c0) f)
            (hs 0 _).2 hsl ((Bp : ℝ) - (A + c0)) (by linarith) (fun y w _ => le_of_eq ?_)
            T (v b Bp ω) (z A b ω) ((solves_iff_upTo _ _ _).1 (hvp b hb).1 T)
            ((solves_iff_upTo _ _ _).1 (hzω b hb) T) T le_rfl x (hx b hb)
          unfold lawSource
          congr 1
          ring
        · refine h03 _ _ (hg b hb) (hg b hb) le_rfl (lawSource (A + c0) f) (lawSource Bm f)
            hsl (hs 0 _).2 ((A : ℝ) + c0 - Bm) (by linarith) (fun y w _ => le_of_eq ?_)
            T (z A b ω) (v b Bm ω) ((solves_iff_upTo _ _ _).1 (hzω b hb) T)
            ((solves_iff_upTo _ _ _).1 (hvm b hb).1 T) T le_rfl x (hx b hb)
          unfold lawSource
          congr 1
          ring
      have hztop : ∀ b : ℕ, 1 ≤ b → z A b ω T x ≠ ∞ := fun b hb =>
        ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hxm b hb T, ENNReal.ofReal_ne_top⟩)
          (hcmp b hb).2
      refine ⟨fun b hb => ⟨?_, ?_⟩, ?_⟩
      · have h1 := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨hztop b hb, ENNReal.ofReal_ne_top⟩) (hcmp b hb).1
        rw [ENNReal.toReal_add (hztop b hb) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by linarith)] at h1
        linarith
      · have h1 := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨hxm b hb T, ENNReal.ofReal_ne_top⟩) (hcmp b hb).2
        rw [ENNReal.toReal_add (hxm b hb T) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by linarith)] at h1
        linarith
      · have hmon : Monotone fun n => z A (n + 1) ω T x := by
          intro m n hmn
          have hm1 : 1 ≤ m + 1 := by omega
          have hn1 : 1 ≤ n + 1 := by omega
          have h1 := h03 _ _ (hg _ hm1) (hg _ hn1) (hmo _ _ hm1 (by omega))
            (lawSource (A + c0) f) (lawSource (A + c0) f) hsl hsl 0 le_rfl
            (fun y w _ => by rw [add_zero]) T (z A (m + 1) ω) (z A (n + 1) ω)
            ((solves_iff_upTo _ _ _).1 (hzω _ hm1) T)
            ((solves_iff_upTo _ _ _).1 (hzω _ hn1) T) T le_rfl x (hx _ hn1)
          simpa using h1
        have h1 := tendsto_atTop_iSup hmon
        have hsup : (⨆ n, z A (n + 1) ω T x) = ⨆ n, u A (n + 1) ω T x := hx7.symm
        rw [hsup] at h1
        exact (ENNReal.tendsto_toReal hxfin.ne).comp h1
    -- pass to the product
    have hw : ∀ B : ℕ, ∀ b : ℕ, 1 ≤ b →
        AEMeasurable (fun q : Ω × E4 => (v b B q.1 T q.2).toReal - B) (P.prod ν) :=
      fun B b hb => (hv1 b B hb).aestronglyMeasurable.aemeasurable
    have hzc : ∀ b : ℕ, 1 ≤ b →
        AEMeasurable (fun q : Ω × E4 => (z A b q.1 T q.2).toReal - (A + c0)) (P.prod ν) :=
      fun b hb => ((hzmeas A b hb).sub measurable_const).aemeasurable
    have hlow : ∀ᵐ q ∂P.prod ν, ∀ n : ℕ,
        (v (n + 1) Bp q.1 T q.2).toReal - Bp ≤ (z A (n + 1) q.1 T q.2).toReal - (A + c0) := by
      refine ae_all_iff.2 fun n => ?_
      have hn : 1 ≤ n + 1 := by omega
      refine R12_tested_ae_le (hw Bp _ hn) (hzc _ hn) ?_
      filter_upwards [hpoint] with ω hω
      filter_upwards [hω] with x hx using (hx.1 _ hn).1
    have hupp : ∀ᵐ q ∂P.prod ν, ∀ n : ℕ,
        (z A (n + 1) q.1 T q.2).toReal - (A + c0) ≤ (v (n + 1) Bm q.1 T q.2).toReal - Bm := by
      refine ae_all_iff.2 fun n => ?_
      have hn : 1 ≤ n + 1 := by omega
      refine R12_tested_ae_le (hzc _ hn) (hw Bm _ hn) ?_
      filter_upwards [hpoint] with ω hω
      filter_upwards [hω] with x hx using (hx.1 _ hn).2
    have htz : ∀ᵐ q ∂P.prod ν,
        Tendsto (fun n => (z A (n + 1) q.1 T q.2).toReal) atTop (𝓝 (Z A q)) := by
      refine (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun
        (fun n => hzmeas A (n + 1) (by omega)) (hZm A))).2 ?_
      filter_upwards [hpoint] with ω hω
      filter_upwards [hω] with x hx using hx.2
    have hsub : ∀ B : ℕ, ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ q ∂P.prod ν,
        Tendsto (fun i => (v (ns i + 1) B q.1 T q.2).toReal - B) atTop (𝓝 (wA B q.1 q.2)) := by
      intro B
      have h1 := (hbA B).comp (tendsto_add_atTop_nat 1)
      exact (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
        (f := fun n (q : Ω × E4) => (v (n + 1) B q.1 T q.2).toReal - B)
        (g := fun q => wA B q.1 q.2)
        h1).exists_seq_tendsto_ae
    obtain ⟨np, hnp, htp⟩ := hsub Bp
    obtain ⟨nm, hnm, htm⟩ := hsub Bm
    filter_upwards [hlow, hupp, htz, htp, htm] with q h1 h2 h3 h4 h5
    constructor
    · exact le_of_tendsto_of_tendsto' h4
        ((h3.comp hnp.tendsto_atTop).sub_const _) fun i => h1 (np i)
    · exact le_of_tendsto_of_tendsto'
        ((h3.comp hnm.tendsto_atTop).sub_const _) h5 fun i => h2 (nm i)
  -- the error of the barrier and of the shift on the test
  set d : ℕ → Ω × E4 → ℝ := fun A q => (Z A q - (A + c0) - W T q.1 q.2) * φ q.2 with hd
  set β : ℕ → ℝ≥0∞ := fun A => ENNReal.ofReal M *
    (eLpNorm (fun q : Ω × E4 => wA (⌊(A : ℝ) + c0⌋₊ + 1) q.1 q.2 - W T q.1 q.2) 1 (P.prod ν) +
      eLpNorm (fun q : Ω × E4 => wA ⌊(A : ℝ) + c0⌋₊ q.1 q.2 - W T q.1 q.2) 1 (P.prod ν))
    with hβ
  have hβlim : Tendsto β atTop (𝓝 0) := by
    have hfl : Tendsto (fun A : ℕ => ⌊(A : ℝ) + c0⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp
        (tendsto_atTop_add_const_right _ c0 tendsto_natCast_atTop_atTop)
    have h1 := (hAW.comp ((tendsto_add_atTop_nat 1).comp hfl)).add (hAW.comp hfl)
    rw [add_zero] at h1
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) h1
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h2
    exact h2
  have hdbound : ∀ A : ℕ, 0 ≤ (A : ℝ) + c0 → ∀ᵐ q ∂P.prod ν, ‖d A q‖ ≤
      M * (‖wA (⌊(A : ℝ) + c0⌋₊ + 1) q.1 q.2 - W T q.1 q.2‖ +
        ‖wA ⌊(A : ℝ) + c0⌋₊ q.1 q.2 - W T q.1 q.2‖) := by
    intro A hA
    filter_upwards [hsand A hA] with q hq
    have h1 : |Z A q - (A + c0) - W T q.1 q.2| ≤
        |wA (⌊(A : ℝ) + c0⌋₊ + 1) q.1 q.2 - W T q.1 q.2| +
          |wA ⌊(A : ℝ) + c0⌋₊ q.1 q.2 - W T q.1 q.2| := by
      rw [abs_le]
      have a1 := neg_abs_le (wA (⌊(A : ℝ) + c0⌋₊ + 1) q.1 q.2 - W T q.1 q.2)
      have a2 := le_abs_self (wA ⌊(A : ℝ) + c0⌋₊ q.1 q.2 - W T q.1 q.2)
      have a3 := abs_nonneg (wA (⌊(A : ℝ) + c0⌋₊ + 1) q.1 q.2 - W T q.1 q.2)
      have a4 := abs_nonneg (wA ⌊(A : ℝ) + c0⌋₊ q.1 q.2 - W T q.1 q.2)
      constructor <;> linarith [hq.1, hq.2]
    simp only [hd, norm_mul, Real.norm_eq_abs]
    rw [mul_comm M]
    exact mul_le_mul h1 (by simpa using hM q.2) (abs_nonneg _)
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hdmeas : ∀ A, AEStronglyMeasurable (d A) (P.prod ν) := fun A =>
    (((hZm A).aestronglyMeasurable.sub aestronglyMeasurable_const).sub
      hWm.aestronglyMeasurable).mul hφae
  have hwAW : ∀ B : ℕ, MemLp (fun q : Ω × E4 => wA B q.1 q.2 - W T q.1 q.2) 1 (P.prod ν) :=
    fun B => (hwA B).sub hWm
  have hdint : ∀ A : ℕ, 0 ≤ (A : ℝ) + c0 → Integrable (d A) (P.prod ν) := by
    intro A hA
    refine Integrable.mono' ?_ (hdmeas A) (hdbound A hA)
    exact (((hwAW _).integrable le_rfl).norm.add ((hwAW _).integrable le_rfl).norm).const_mul M
  have hWφ : Integrable (fun q : Ω × E4 => W T q.1 q.2 * φ q.2) (P.prod ν) :=
    (hWm.integrable le_rfl).mul_bdd hφae (ae_of_all _ fun q => hM q.2)
  have hφQ : Integrable (fun q : Ω × E4 => φ q.2) (P.prod ν) :=
    Integrable.mono' (integrable_const M) hφae (ae_of_all _ fun q => hM q.2)
  have hdβ : ∀ A : ℕ, 0 ≤ (A : ℝ) + c0 → ∫⁻ q, ‖d A q‖ₑ ∂P.prod ν ≤ β A := by
    intro A hA
    have h1 : ∀ᵐ q ∂P.prod ν, ‖d A q‖ₑ ≤ ENNReal.ofReal M *
        (‖wA (⌊(A : ℝ) + c0⌋₊ + 1) q.1 q.2 - W T q.1 q.2‖ₑ +
          ‖wA ⌊(A : ℝ) + c0⌋₊ q.1 q.2 - W T q.1 q.2‖ₑ) := by
      filter_upwards [hdbound A hA] with q hq
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ← ENNReal.ofReal_mul hM0]
      exact ENNReal.ofReal_le_ofReal hq
    refine (lintegral_mono_ae h1).trans (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left' (hwAW _).aestronglyMeasurable.enorm, hβ]
    dsimp only
    rw [eLpNorm_one_eq_lintegral_enorm (hwAW _).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm (hwAW _).aestronglyMeasurable]
  -- the fields
  have hY : ∀ k (x : Z4), Integrable (fun ω => YN χ (Nk k) (h k) (Fl k) ω x) P := by
    intro k x
    have hg := (hC.coupling.lattice k).gaussian
    have h1 : Integrable (h k (Vsc χ (Nk k)) x) P :=
      (hg.hasGaussianLaw_eval (Sum.inl (Vsc χ (Nk k), x))).integrable
    have h2 : Integrable (Fl k x) P := (hg.hasGaussianLaw_eval (Sum.inr x)).integrable
    exact h1.add h2
  have hsites : ∀ k, ∃ s : Finset Z4, (∀ y, φ y ≠ 0 → cell (Nk k) y ∈ s) ∧
      ∀ x ∈ s, ‖toE x‖ ≤ (R + 2) * Nk k := fun k =>
    R12_tested_sites (Nk k) R (hC.coupling.one_le k) hR0 φ hR
  choose s hs hsR using hsites
  set j : ℕ → ℕ := fun k => ⌊T * Nk k ^ 2⌋₊ with hj
  set c : ℕ → Z4 → ℝ := fun k x => ∫ y in cell (Nk k) ⁻¹' {x}, φ y with hc
  have hpair : ∀ k (g : Z4 → ℝ), latticePairing (Nk k) g φ = ∑ x ∈ s k, g x * c k x :=
    fun k g => R12_tested_sum (Nk k) φ hφi (s k) (hs k) g
  have hone : ∀ k, ∑ x ∈ s k, c k x = ∫ y, φ y := by
    intro k
    have h1 := hpair k (fun _ => (1 : ℝ))
    simp only [one_mul] at h1
    rw [← h1]
    unfold latticePairing embed
    simp only [one_mul]
  have hfint : ∀ k, Integrable (fun ω => latticePairing (Nk k) (fun x =>
      Sval (YN χ (Nk k) (h k) (Fl k) ω) (j k) x - mlat (Vsc χ (Nk k))) φ) P := by
    intro k
    simp only [hpair k]
    exact integrable_finsetSum _ fun x _ =>
      ((R12_tested_integrable_sval _ (hY k) (j k) x).sub (integrable_const _)).mul_const _
  have hgint : Integrable (fun ω => ∫ x, (c0 + W T ω x) * φ x) P := by
    have h1 : Integrable (fun q : Ω × E4 => (c0 + W T q.1 q.2) * φ q.2) (P.prod ν) := by
      simp only [add_mul]
      exact (hφQ.const_mul c0).add hWφ
    have h2 := h1.integral_prod_left
    refine h2.congr (ae_of_all _ fun ω => ?_)
    exact hrestrict fun x => c0 + W T ω x
  refine ⟨hfint, hgint, ?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ3 : (0 : ℝ≥0∞) < δ / 3 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ3
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  set I1 : ℝ := ∫ y, |φ y| with hI1
  have hI10 : 0 ≤ I1 := integral_nonneg fun y => abs_nonneg _
  set ε : ℝ := r / (I1 + 1) with hε
  have hε0 : 0 < ε := div_pos hr0' (by linarith)
  obtain ⟨A0, hA0⟩ := h08 χ hχ T (R + 2) ε hT (by linarith) hε0
  have hev : ∀ᶠ A : ℕ in atTop, β A ≤ δ / 3 ∧ A0 ≤ (A : ℝ) ∧ 0 ≤ (A : ℝ) + c0 := by
    refine ((ENNReal.tendsto_nhds_zero.1 hβlim) _ hδ3).and
      (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop A0).and ?_)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (-c0)] with A h
    linarith
  obtain ⟨A, hAβ, hAA0, hAc⟩ := hev.exists
  have h6 := (h06 χ hχ J Jlim hJ hpin Ω P Nk h Fl X F Xlim D hC A (u A) (hu A) T hT).2.2 φ hφ
  obtain ⟨hVint, hZint, hVlim⟩ := h6
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hVlim) _ hδ3,
    hC.coupling.large.eventually (hA0 A hAA0)] with k hk1 hk2
  set e : Z4 → Ω → ℝ := fun x ω => VNA χ (Nk k) A (h k) (Fl k) ω (j k) x - A -
    (Sval (YN χ (Nk k) (h k) (Fl k) ω) (j k) x - mlat (Vsc χ (Nk k))) with he
  have heP : ∀ x ∈ s k, Integrable (e x) P ∧ (∀ᵐ ω ∂P, 0 ≤ e x ω) ∧ ∫ ω, e x ω ∂P ≤ ε :=
    fun x hx => hk2 Ω P (h k) (Fl k) (hC.coupling.lattice k) x (hsR k x hx)
  set α : Ω → ℝ := fun ω =>
    latticePairing (Nk k) (VNA χ (Nk k) A (h k) (Fl k) ω (j k)) φ -
      ∫ x, (⨆ b, u A (b + 1) ω T x).toReal * φ x with hα
  set I : Ω → ℝ := fun ω => ∫ x, d A (ω, x) ∂ν with hI
  set E : Ω → ℝ := fun ω => ∑ x ∈ s k, e x ω * c k x with hE
  have hαint : Integrable α P := (hVint k).sub hZint
  have hIint : Integrable I P := (hdint A hAc).integral_prod_left
  have hEint : Integrable E P :=
    integrable_finsetSum _ fun x hx => (heP x hx).1.mul_const _
  have hsplit : (fun ω => latticePairing (Nk k) (fun x =>
        Sval (YN χ (Nk k) (h k) (Fl k) ω) (j k) x - mlat (Vsc χ (Nk k))) φ -
      ∫ x, (c0 + W T ω x) * φ x) =ᵐ[P] fun ω => α ω + I ω - E ω := by
    filter_upwards [(hdint A hAc).prod_right_ae, hWφ.prod_right_ae] with ω h1 h2
    have h3 : Integrable (fun x => φ x) ν := hφi.restrict
    have hI' : I ω = (∫ x, (⨆ b, u A (b + 1) ω T x).toReal * φ x) - (A + c0) * (∫ x, φ x) -
        ∫ x, W T ω x * φ x := by
      have h4 : Integrable (fun x => Z A (ω, x) * φ x) ν := by
        refine ((h1.add (h3.const_mul (A + c0))).add h2).congr (ae_of_all _ fun x => ?_)
        simp only [hd, Pi.add_apply]
        ring
      have h5 : I ω = (∫ x, Z A (ω, x) * φ x ∂ν) - (A + c0) * (∫ x, φ x ∂ν) -
          ∫ x, W T ω x * φ x ∂ν := by
        have e1 : (fun x => d A (ω, x)) = fun x =>
            Z A (ω, x) * φ x - (A + c0) * φ x - W T ω x * φ x := by
          funext x
          simp only [hd]
          ring
        have i2 : Integrable (fun x => (A + c0) * φ x) ν := h3.const_mul _
        have i12 : Integrable (fun x => Z A (ω, x) * φ x - (A + c0) * φ x) ν := h4.sub i2
        simp only [hI]
        rw [e1, integral_sub i12 h2, integral_sub h4 i2, integral_const_mul]
      have h6 : ∫ x, φ x ∂ν = ∫ x, φ x := by
        simpa using hrestrict fun _ => (1 : ℝ)
      rw [h5, hrestrict (fun x => Z A (ω, x)), hrestrict (fun x => W T ω x), h6]
    have hg' : ∫ x, (c0 + W T ω x) * φ x = c0 * (∫ x, φ x) + ∫ x, W T ω x * φ x := by
      rw [← hrestrict fun x => c0 + W T ω x, ← hrestrict (fun x => W T ω x)]
      have h6 : ∫ x, φ x ∂ν = ∫ x, φ x := by
        simpa using hrestrict fun _ => (1 : ℝ)
      rw [← h6, ← integral_const_mul]
      rw [← integral_add (h3.const_mul _) h2]
      congr 1
      funext x
      ring
    have hZV : latticePairing (Nk k) (fun x =>
          Sval (YN χ (Nk k) (h k) (Fl k) ω) (j k) x - mlat (Vsc χ (Nk k))) φ =
        latticePairing (Nk k) (VNA χ (Nk k) A (h k) (Fl k) ω (j k)) φ -
          A * (∫ x, φ x) - E ω := by
      rw [hpair, hpair, ← hone k, Finset.mul_sum, hE]
      simp only
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [he]
      ring
    rw [hZV, hg', hI']
    simp only [hα]
    ring
  have hIle : eLpNorm I 1 P ≤ δ / 3 := by
    refine le_trans ?_ hAβ
    rw [eLpNorm_one_eq_lintegral_enorm hIint.aestronglyMeasurable]
    refine (lintegral_mono fun ω => enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_prod _ (hdmeas A).enorm]
    exact hdβ A hAc
  have hEle : eLpNorm E 1 P ≤ δ / 3 := by
    refine le_trans ?_ hr.le
    rw [eLpNorm_one_eq_lintegral_enorm hEint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hEint,
      ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbd : ∀ᵐ ω ∂P, ‖E ω‖ ≤ ∑ x ∈ s k, e x ω * |c k x| := by
      have : ∀ᵐ ω ∂P, ∀ x ∈ s k, 0 ≤ e x ω :=
        (ae_ball_iff (s k).countable_toSet).2 fun x hx => (heP x hx).2.1
      filter_upwards [this] with ω hω
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hω x hx), Real.norm_eq_abs]
    have hi : ∀ x ∈ s k, Integrable (fun ω => e x ω * |c k x|) P := fun x hx =>
      (heP x hx).1.mul_const _
    calc ∫ ω, ‖E ω‖ ∂P ≤ ∫ ω, ∑ x ∈ s k, e x ω * |c k x| ∂P :=
          integral_mono_ae hEint.norm (integrable_finsetSum _ hi) hbd
      _ = ∑ x ∈ s k, (∫ ω, e x ω ∂P) * |c k x| := by
          rw [integral_finsetSum _ hi]
          exact Finset.sum_congr rfl fun x _ => integral_mul_const _ _
      _ ≤ ∑ x ∈ s k, ε * |c k x| :=
          Finset.sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_right (heP x hx).2.2 (abs_nonneg _)
      _ = ε * ∑ x ∈ s k, |c k x| := (Finset.mul_sum _ _ _).symm
      _ ≤ ε * I1 := mul_le_mul_of_nonneg_left (R12_tested_coeff (Nk k) φ hφi (s k)) hε0.le
      _ ≤ r := by
          rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          exact mul_le_mul_of_nonneg_left (by linarith) hr0'.le
  have hαle : eLpNorm α 1 P ≤ δ / 3 := hk1
  rw [eLpNorm_congr_ae hsplit]
  calc eLpNorm (fun ω => α ω + I ω - E ω) 1 P
      ≤ eLpNorm (fun ω => α ω + I ω) 1 P + eLpNorm E 1 P :=
        eLpNorm_sub_le (f := fun ω => α ω + I ω) (g := E) le_rfl
    _ ≤ eLpNorm α 1 P + eLpNorm I 1 P + eLpNorm E 1 P := by
        refine add_le_add ?_ le_rfl
        exact eLpNorm_add_le (f := α) (g := I) le_rfl
    _ ≤ δ / 3 + δ / 3 + δ / 3 := add_le_add (add_le_add hαle hIle) hEle
    _ = δ := ENNReal.add_thirds δ

end D4
