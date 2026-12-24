-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The distribution `𝒳` exists (l.107-108, l.311-317): for every smooth compactly
supported test `φ`, the integrals `∫ X_l φ` are Cauchy in `L²` as `l → ∞`, by
the variance bound `C e^{-4k}` after the time `k`, which follows from the compact
support of `κ`.
-/
import D4.Pieces.Scales
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- Fubini for the square of `∫ Y φ`, when `Y` has bounded second moments. -/
private lemma S11_scaleLimit_sq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : E4 → Ω → ℝ) (φ : E4 → ℝ) (V : ℝ)
    (hYc : ∀ ω, Continuous fun x => Y x ω) (hYm : ∀ x, Measurable (Y x))
    (hY2 : ∀ x, MemLp (Y x) 2 P) (hYV : ∀ x, ∫ ω, Y x ω ^ 2 ∂P ≤ V)
    (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    MemLp (fun ω => ∫ x, Y x ω * φ x) 2 P ∧
    ∫ ω, (∫ x, Y x ω * φ x) ^ 2 ∂P =
      ∫ p : E4 × E4, (∫ ω, Y p.1 ω * Y p.2 ω ∂P) * (φ p.1 * φ p.2) := by
  set F : Ω → E4 × E4 → ℝ := fun ω p => (Y p.1 ω * φ p.1) * (Y p.2 ω * φ p.2) with hF
  have hYj : StronglyMeasurable (Function.uncurry Y) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hYc
      fun x => (hYm x).stronglyMeasurable
  have hFm : StronglyMeasurable (Function.uncurry F) := by
    have h1 : StronglyMeasurable fun q : Ω × (E4 × E4) => Y q.2.1 q.1 :=
      hYj.comp_measurable
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
    have h2 : StronglyMeasurable fun q : Ω × (E4 × E4) => Y q.2.2 q.1 :=
      hYj.comp_measurable
        ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
    have h3 : StronglyMeasurable fun q : Ω × (E4 × E4) => φ q.2.1 :=
      hφ.stronglyMeasurable.comp_measurable (measurable_fst.comp measurable_snd)
    have h4 : StronglyMeasurable fun q : Ω × (E4 × E4) => φ q.2.2 :=
      hφ.stronglyMeasurable.comp_measurable (measurable_snd.comp measurable_snd)
    exact (h1.mul h3).mul (h2.mul h4)
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφs
  have hsec : ∀ p : E4 × E4, Integrable (fun ω => F ω p) P := by
    intro p
    have h := ((hY2 p.1).integrable_mul (hY2 p.2)).mul_const (φ p.1 * φ p.2)
    refine h.congr (ae_of_all _ fun ω => ?_)
    simp only [hF, Pi.mul_apply]; ring
  have hbound : ∀ p : E4 × E4, ∫ ω, ‖F ω p‖ ∂P ≤ V * (|φ p.1| * |φ p.2|) := by
    intro p
    have hi : Integrable (fun ω => (Y p.1 ω ^ 2 + Y p.2 ω ^ 2) / 2 * (|φ p.1| * |φ p.2|)) P :=
      (((hY2 p.1).integrable_sq.add (hY2 p.2).integrable_sq).div_const 2).mul_const _
    calc ∫ ω, ‖F ω p‖ ∂P
        ≤ ∫ ω, (Y p.1 ω ^ 2 + Y p.2 ω ^ 2) / 2 * (|φ p.1| * |φ p.2|) ∂P := by
          refine integral_mono (hsec p).norm hi fun ω => ?_
          have h : |Y p.1 ω| * |Y p.2 ω| ≤ (Y p.1 ω ^ 2 + Y p.2 ω ^ 2) / 2 := by
            nlinarith [sq_nonneg (|Y p.1 ω| - |Y p.2 ω|), sq_abs (Y p.1 ω), sq_abs (Y p.2 ω)]
          have := mul_le_mul_of_nonneg_right h
            (mul_nonneg (abs_nonneg (φ p.1)) (abs_nonneg (φ p.2)))
          simp only [hF, Real.norm_eq_abs, abs_mul]
          linarith
      _ = ((∫ ω, Y p.1 ω ^ 2 ∂P) + ∫ ω, Y p.2 ω ^ 2 ∂P) / 2 * (|φ p.1| * |φ p.2|) := by
          rw [integral_mul_const, integral_div,
            integral_add (hY2 p.1).integrable_sq (hY2 p.2).integrable_sq]
      _ ≤ V * (|φ p.1| * |φ p.2|) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          linarith [hYV p.1, hYV p.2]
  have hint : Integrable (Function.uncurry F) (P.prod volume) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨ae_of_all _ hsec, ?_⟩
    have hdom : Integrable (fun p : E4 × E4 => V * (|φ p.1| * |φ p.2|)) :=
      (hφi.abs.mul_prod hφi.abs).const_mul V
    refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (hFm.norm.integral_prod_left' (μ := P)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
      exact hbound p
  have hsq : ∀ ω, (∫ x, Y x ω * φ x) ^ 2 = ∫ p, F ω p := by
    intro ω
    rw [sq]
    exact (integral_prod_mul (fun x => Y x ω * φ x) (fun x => Y x ω * φ x)).symm
  have hZm : AEStronglyMeasurable (fun ω => ∫ x, Y x ω * φ x) P := by
    have h : StronglyMeasurable (Function.uncurry fun (ω : Ω) (x : E4) => Y x ω * φ x) :=
      (hYj.comp_measurable (measurable_snd.prodMk measurable_fst)).mul
        (hφ.stronglyMeasurable.comp_measurable measurable_snd)
    exact h.integral_prod_right.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · rw [memLp_two_iff_integrable_sq hZm]
    simp_rw [hsq]
    exact hint.integral_prod_left
  · simp_rw [hsq]
    rw [integral_integral_swap hint]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have : ∀ ω, F ω p = (Y p.1 ω * Y p.2 ω) * (φ p.1 * φ p.2) := fun ω => by
      simp only [hF]; ring
    simp only [this]
    exact integral_mul_const _ _

/-- `|∫∫ φ(x) φ(y) κ(e^r (x-y))| ≤ C e^{-4r}`, by the integrability of `κ`. -/
private lemma S11_scaleLimit_kernel (k : E4 → ℝ) (hk : Continuous k) (hks : HasCompactSupport k)
    (φ : E4 → ℝ) (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ,
      |∫ p : E4 × E4, k (Real.exp r • (p.1 - p.2)) * (φ p.1 * φ p.2)| ≤
        C * Real.exp (-4 * r) := by
  obtain ⟨M, hM⟩ := hφs.exists_bound_of_continuous hφ
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφs
  have hki : Integrable k := hk.integrable_of_hasCompactSupport hks
  refine ⟨M * (∫ x, |k x|) * ∫ x, |φ x|, mul_nonneg (mul_nonneg hM0
    (integral_nonneg fun _ => abs_nonneg _)) (integral_nonneg fun _ => abs_nonneg _), fun r => ?_⟩
  have he : (0 : ℝ) < Real.exp r := Real.exp_pos r
  have hkr : ∀ x : E4, Integrable fun y => k (Real.exp r • (x - y)) := fun x =>
    (hki.comp_smul he.ne').comp_sub_left x
  have hkrI : ∀ x : E4, ∫ y, |k (Real.exp r • (x - y))| =
      Real.exp (-4 * r) * ∫ z, |k z| := by
    intro x
    rw [integral_sub_left_eq_self (fun y => |k (Real.exp r • y)|) volume x,
      Measure.integral_comp_smul volume (fun z => |k z|) (Real.exp r)]
    rw [finrank_euclideanSpace_fin, smul_eq_mul]
    congr 1
    rw [abs_of_nonneg (inv_nonneg.2 (pow_nonneg he.le 4)), ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast; ring
  obtain ⟨K, hK⟩ := hks.exists_bound_of_continuous hk
  set f : E4 × E4 → ℝ := fun p => |k (Real.exp r • (p.1 - p.2))| * (M * |φ p.1|) with hf
  have hfm : AEStronglyMeasurable f (volume : Measure (E4 × E4)) := by
    have h1 : Continuous fun p : E4 × E4 => |k (Real.exp r • (p.1 - p.2))| :=
      (hk.comp ((continuous_fst.sub continuous_snd).const_smul (Real.exp r))).abs
    have h2 : Continuous fun p : E4 × E4 => M * |φ p.1| :=
      continuous_const.mul (hφ.comp continuous_fst).abs
    exact (h1.mul h2).aestronglyMeasurable
  have hfsec : ∀ x : E4, ∫ y, f (x, y) = (M * Real.exp (-4 * r) * ∫ z, |k z|) * |φ x| := by
    intro x
    simp only [hf]
    rw [integral_mul_const, hkrI x]
    ring
  have hfi : Integrable f (volume : Measure (E4 × E4)) := by
    rw [Measure.volume_eq_prod] at hfm ⊢
    rw [integrable_prod_iff hfm]
    refine ⟨ae_of_all _ fun x => ?_, ?_⟩
    · simp only [hf]
      exact (hkr x).abs.mul_const _
    · have hn : ∀ x y : E4, ‖f (x, y)‖ = f (x, y) := fun x y =>
        Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg hM0 (abs_nonneg _)))
      simp_rw [hn, hfsec]
      exact hφi.abs.const_mul _
  calc |∫ p : E4 × E4, k (Real.exp r • (p.1 - p.2)) * (φ p.1 * φ p.2)|
      ≤ ∫ p, f p := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hfi (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs (φ p.2) ▸ hM p.2) (abs_nonneg _)
    _ = ∫ x, ∫ y, f (x, y) := by
        rw [Measure.volume_eq_prod] at hfi ⊢
        exact integral_prod f hfi
    _ = M * (∫ x, |k x|) * (∫ x, |φ x|) * Real.exp (-4 * r) := by
        simp_rw [hfsec]
        rw [integral_const_mul]
        ring

theorem S11_scaleLimit_holds (h1 : S02_range) (h2 : S07_kappa) : S11_scaleLimit := by
  intro χ hχ Ω _ P _ X F hin
  obtain ⟨R, _, _, hR⟩ := h1 χ hχ
  obtain ⟨hkc, hk0, _⟩ := h2 χ hχ
  have hX := hin.scale
  have hks : HasCompactSupport (kappa χ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) R) fun x hx => hR x ?_
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hX2 : ∀ (l : ℝ≥0) (x : E4), MemLp (X l x) 2 P := fun l x =>
    (hX.gaussian.hasGaussianLaw_eval (l, x)).memLp_two
  have hXc : ∀ (l : ℝ≥0) (ω : Ω), Continuous fun x => X l x ω := fun l ω =>
    (hX.continuous ω).comp (continuous_const.prodMk continuous_id)
  -- the covariance of an increment in the scale parameter
  have hii : ∀ (z : E4) (a b : ℝ), IntervalIntegrable
      (fun r => kappa χ (Real.exp r • z)) volume a b := fun z a b =>
    (hkc.comp (Real.continuous_exp.smul continuous_const)).intervalIntegrable a b
  have hcov : ∀ (k l : ℝ≥0), k ≤ l → ∀ x y : E4,
      ∫ ω, (X l x ω - X k x ω) * (X l y ω - X k y ω) ∂P =
        ∫ r in (k : ℝ)..(l : ℝ), kappa χ (Real.exp r • (x - y)) := by
    intro k l hkl x y
    have hm : ∀ a b : ℝ≥0, Integrable (fun ω => X a x ω * X b y ω) P := fun a b =>
      (hX2 a x).integrable_mul (hX2 b y)
    have e : (fun ω => (X l x ω - X k x ω) * (X l y ω - X k y ω)) =
        fun ω => (X l x ω * X l y ω - X l x ω * X k y ω) -
          (X k x ω * X l y ω - X k x ω * X k y ω) := by
      funext ω; ring
    have i1 : Integrable (fun ω => X l x ω * X l y ω - X l x ω * X k y ω) P :=
      (hm l l).sub (hm l k)
    have i2 : Integrable (fun ω => X k x ω * X l y ω - X k x ω * X k y ω) P :=
      (hm k l).sub (hm k k)
    rw [e, integral_sub i1 i2, integral_sub (hm l l) (hm l k), integral_sub (hm k l) (hm k k),
      hX.covariance, hX.covariance, hX.covariance, hX.covariance,
      min_self, min_self, min_eq_right hkl, min_eq_left hkl, sub_self, sub_zero,
      intervalIntegral.integral_interval_sub_left (hii _ _ _) (hii _ _ _)]
  have key : ∀ φ : E4 → ℝ, ∃ Y : Ω → ℝ, IsTestFn Set.univ φ → MemLp Y 2 P ∧
      Tendsto (fun l : ℝ≥0 => eLpNorm (fun ω => (∫ x, X l x ω * φ x) - Y ω) 2 P)
        atTop (𝓝 0) := by
    intro φ
    by_cases hφ : IsTestFn Set.univ φ
    swap
    · exact ⟨0, fun h => absurd h hφ⟩
    have hφc : Continuous φ := hφ.1.continuous
    have hφs : HasCompactSupport φ := hφ.2.1
    have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφs
    obtain ⟨C, hC0, hC⟩ := S11_scaleLimit_kernel (kappa χ) hkc hks φ hφc hφs
    have hvar : ∀ (l : ℝ≥0) (x : E4), ∫ ω, X l x ω ^ 2 ∂P ≤ (l : ℝ) := by
      intro l x
      simp_rw [sq]
      rw [hX.covariance, min_self, sub_self]
      simp [hk0]
    have hZ : ∀ l : ℝ≥0, MemLp (fun ω => ∫ x, X l x ω * φ x) 2 P := fun l =>
      (S11_scaleLimit_sq P (X l) φ l (hXc l) (hX.measurable l) (hX2 l) (hvar l) hφc hφs).1
    have hZi : ∀ (l : ℝ≥0) (ω : Ω), Integrable fun x => X l x ω * φ x := fun l ω =>
      ((hXc l ω).mul hφc).integrable_of_hasCompactSupport hφs.mul_left
    -- the variance after the time `k`
    have hinc : ∀ k l : ℝ≥0, k ≤ l →
        ∫ ω, ((∫ x, X l x ω * φ x) - ∫ x, X k x ω * φ x) ^ 2 ∂P ≤
          C * Real.exp (-4 * k) / 4 := by
      intro k l hkl
      set D : E4 → Ω → ℝ := fun x ω => X l x ω - X k x ω with hD
      have hDZ : ∀ ω, (∫ x, X l x ω * φ x) - (∫ x, X k x ω * φ x) = ∫ x, D x ω * φ x := by
        intro ω
        rw [← integral_sub (hZi l ω) (hZi k ω)]
        simp only [hD, sub_mul]
      have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
      have hD2 : ∀ x, ∫ ω, D x ω ^ 2 ∂P ≤ (l : ℝ) - k := by
        intro x
        simp_rw [sq, hD]
        rw [hcov k l hkl, sub_self]
        simp [hk0]
      have h := (S11_scaleLimit_sq P D φ ((l : ℝ) - k) (fun ω => (hXc l ω).sub (hXc k ω))
        (fun x => (hX.measurable l x).sub (hX.measurable k x))
        (fun x => (hX2 l x).sub (hX2 k x)) hD2 hφc hφs).2
      simp_rw [hDZ]
      rw [h]
      set μ : Measure ℝ := volume.restrict (Set.Ioc (k : ℝ) l) with hμ
      have : IsFiniteMeasure μ := by rw [hμ]; infer_instance
      set G : E4 × E4 → ℝ → ℝ := fun p r =>
        kappa χ (Real.exp r • (p.1 - p.2)) * (φ p.1 * φ p.2) with hG
      have hGi : Integrable (Function.uncurry G) ((volume : Measure (E4 × E4)).prod μ) := by
        obtain ⟨K, hK⟩ := hks.exists_bound_of_continuous hkc
        have hdom : Integrable (fun q : (E4 × E4) × ℝ => K * (|φ q.1.1| * |φ q.1.2|) * 1)
            ((volume : Measure (E4 × E4)).prod μ) :=
          Integrable.mul_prod (f := fun p : E4 × E4 => K * (|φ p.1| * |φ p.2|))
            (g := fun _ : ℝ => (1 : ℝ))
            ((hφi.abs.mul_prod hφi.abs).const_mul K) (integrable_const 1)
        have hGc : Continuous (Function.uncurry G) := by
          have h1 : Continuous fun q : (E4 × E4) × ℝ =>
              kappa χ (Real.exp q.2 • (q.1.1 - q.1.2)) :=
            hkc.comp ((Real.continuous_exp.comp continuous_snd).smul
              ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)))
          have h2 : Continuous fun q : (E4 × E4) × ℝ => φ q.1.1 * φ q.1.2 :=
            (hφc.comp (continuous_fst.comp continuous_fst)).mul
              (hφc.comp (continuous_snd.comp continuous_fst))
          exact h1.mul h2
        refine hdom.mono' hGc.aestronglyMeasurable (ae_of_all _ fun q => ?_)
        simp only [Function.uncurry, hG]
        rw [norm_mul, mul_one, Real.norm_eq_abs (φ q.1.1 * φ q.1.2), abs_mul]
        exact mul_le_mul_of_nonneg_right (hK _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hswap : (∫ p : E4 × E4, (∫ ω, D p.1 ω * D p.2 ω ∂P) * (φ p.1 * φ p.2)) =
          ∫ r, (∫ p : E4 × E4, G p r) ∂μ := by
        rw [← integral_integral_swap hGi]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [hD, hG]
        rw [hcov k l hkl, intervalIntegral.integral_of_le hkl', ← hμ, integral_mul_const]
      rw [hswap]
      have hexp : ∫ r in (k : ℝ)..(l : ℝ), C * Real.exp (-4 * r) =
          C * (Real.exp (-4 * k) - Real.exp (-4 * l)) / 4 := by
        have hd : ∀ r : ℝ, HasDerivAt (fun r => -(C * Real.exp (-4 * r)) / 4)
            (C * Real.exp (-4 * r)) r := by
          intro r
          have h := ((((hasDerivAt_id r).const_mul (-4 : ℝ)).exp.const_mul C).neg).div_const 4
          simp only [id_eq, mul_one] at h
          exact h.congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
        ring
      calc ∫ r, (∫ p : E4 × E4, G p r) ∂μ
          ≤ ∫ r, C * Real.exp (-4 * r) ∂μ := by
            refine integral_mono hGi.integral_prod_right ?_ fun r =>
              (le_abs_self _).trans (hC r)
            exact ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).integrableOn_Ioc)
        _ = C * (Real.exp (-4 * k) - Real.exp (-4 * l)) / 4 := by
            rw [hμ, ← intervalIntegral.integral_of_le hkl', hexp]
        _ ≤ C * Real.exp (-4 * k) / 4 := by
            have : 0 ≤ C * Real.exp (-4 * l) := mul_nonneg hC0 (Real.exp_pos _).le
            linarith
    -- completeness of `L²`
    set G : ℝ≥0 → Lp ℝ 2 P := fun l => (hZ l).toLp _ with hG
    have hdist : ∀ k l : ℝ≥0, k ≤ l → dist (G l) (G k) ^ 2 ≤ C * Real.exp (-4 * k) / 4 := by
      intro k l hkl
      have hsub : G l - G k = ((hZ l).sub (hZ k)).toLp _ := ((hZ l).toLp_sub (hZ k)).symm
      have hn : ‖G l - G k‖ ^ 2 =
          ∫ ω, ((∫ x, X l x ω * φ x) - ∫ x, X k x ω * φ x) ^ 2 ∂P := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        rw [hsub]
        filter_upwards [((hZ l).sub (hZ k)).coeFn_toLp] with ω hω
        rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
      rw [dist_eq_norm, hn]
      exact hinc k l hkl
    have hcauchy : CauchySeq G := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      have ht : Tendsto (fun k : ℝ≥0 => C * Real.exp (-4 * (k : ℝ)) / 4) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℝ≥0 => -4 * (k : ℝ)) atTop atBot :=
          (NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop_of_neg (by norm_num)
        have h2 := ((Real.tendsto_exp_atBot.comp h1).const_mul C).div_const 4
        simpa using h2
      obtain ⟨N, hN⟩ := (ht.eventually_lt_const (show (0 : ℝ) < ε ^ 2 by positivity)).exists
      refine ⟨N, fun n hn => ?_⟩
      exact (sq_lt_sq₀ dist_nonneg hε.le).1 ((hdist N n hn).trans_lt hN)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨L, fun _ => ⟨Lp.memLp L, ?_⟩⟩
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' G L).1 hL
    refine h.congr fun l => eLpNorm_congr_ae ?_
    filter_upwards [(hZ l).coeFn_toLp] with ω hω
    simp only [Pi.sub_apply, hG, hω]
  choose Y hY using key
  exact ⟨Y, fun φ hφ => hY φ hφ⟩

end D4
