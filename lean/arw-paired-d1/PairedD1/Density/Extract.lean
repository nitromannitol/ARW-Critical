/-
The compactness step of paired.tex, l.342-344: along a subsequence the rescaled odometers
converge locally uniformly, the rescaled windows and added intervals converge, and the occupation
field converges weakly.  The weak limit is taken in `L²` of a bounded interval.
-/
import PairedD1.Density.LimitStatements

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical InnerProductSpace

namespace ArwPaired

namespace ExtractProof

/-! ### Integrals of bounded functions on intervals -/

lemma ii_bdd {g : ℝ → ℝ} (hg : Measurable g) {S : ℝ} (hS : ∀ x, |g x| ≤ S) (a b : ℝ) :
    IntervalIntegrable g volume a b :=
  (intervalIntegrable_const (c := S)).mono_fun' hg.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hS x)

/-- Moving the ends of an interval of integration. -/
lemma integral_ends {g : ℝ → ℝ} (hg : Measurable g) {S : ℝ} (hS : ∀ x, |g x| ≤ S)
    (α β a b : ℝ) :
    |(∫ x in α..β, g x) - ∫ x in a..b, g x| ≤ S * (|α - a| + |β - b|) := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (ii_bdd hg hS α a) (ii_bdd hg hS a b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (ii_bdd hg hS α b) (ii_bdd hg hS b β)
  have h3 : (∫ x in α..β, g x) - ∫ x in a..b, g x = (∫ x in α..a, g x) + ∫ x in b..β, g x := by
    linarith
  have h4 : ∀ c d : ℝ, |∫ x in c..d, g x| ≤ S * |d - c| := fun c d => by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := S) (f := g)
        (fun x _ => by simpa [Real.norm_eq_abs] using hS x)
  rw [h3, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h4 b β))
  rw [abs_sub_comm α a]
  exact h4 α a

/-! ### Riemann sums -/

lemma sum_Ico_shift (g : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ k ∈ Finset.Ico m (m + N), g k = ∑ i ∈ Finset.range N, g (m + i) := by
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  simp

lemma riemann_bound {f : ℝ → ℝ} (hf : Continuous f) (c : ℤ → ℝ) {C ε : ℝ} (R : ℕ) (hR : 1 ≤ R)
    (m : ℤ) (N : ℕ) (hC : ∀ k, |c k| ≤ C)
    (hε : ∀ x y : ℝ, |x - y| ≤ 1 / (R : ℝ) → |f x - f y| ≤ ε) :
    |(∑ k ∈ Finset.Ico m (m + N), c k * f ((k : ℝ) / R)) / R
        - ∫ x in ((m : ℝ) / R)..(((m + N : ℤ) : ℝ) / R), c ⌊(R : ℝ) * x⌋ * f x|
      ≤ C * N / R * ε := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set F : ℝ → ℝ := fun x => c ⌊(R : ℝ) * x⌋ * f x with hF
  set a : ℕ → ℝ := fun i => (((m + i : ℤ)) : ℝ) / R with ha
  have hstep : ∀ i, a (i + 1) - a i = 1 / (R : ℝ) := fun i => by
    simp only [ha]; push_cast; ring
  have hle : ∀ i, a i ≤ a (i + 1) := fun i => by
    have := hstep i
    have : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
    linarith
  have hae : ∀ i, ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc (a i) (a (i + 1)) →
      F x = c (m + i) * f x := by
    intro i
    filter_upwards [Measure.ae_ne volume (a (i + 1))] with x hx hmem
    rw [Set.uIoc_of_le (hle i)] at hmem
    have hlt : x < a (i + 1) := lt_of_le_of_ne hmem.2 hx
    have hfl : ⌊(R : ℝ) * x⌋ = m + i := by
      rw [Int.floor_eq_iff]
      have h1 := hmem.1
      simp only [ha] at h1 hlt
      rw [div_lt_iff₀ hR0] at h1
      rw [lt_div_iff₀ hR0] at hlt
      push_cast at h1 hlt ⊢
      constructor <;> nlinarith
    simp only [hF, hfl]
  have hint : ∀ i, IntervalIntegrable F volume (a i) (a (i + 1)) := fun i => by
    have h1 : IntervalIntegrable (fun x => c (m + i) * f x) volume (a i) (a (i + 1)) :=
      (continuous_const.mul hf).intervalIntegrable _ _
    refine h1.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae i] with x hx hmem using (hx hmem).symm
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N)
    (f := F) (μ := volume) (fun i _ => hint i)
  have ha0 : a 0 = (m : ℝ) / R := by simp [ha]
  have haN : a N = (((m + N : ℤ)) : ℝ) / R := rfl
  rw [ha0, haN] at hsum
  rw [← hsum, sum_Ico_shift (fun k => c k * f ((k : ℝ) / R)), Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ Finset.range N,
      |c (m + i) * f ((((m + i : ℤ)) : ℝ) / R) / R - ∫ x in a i..a (i + 1), F x|
        ≤ C * ε / R := by
    intro i _
    have hI : ∫ x in a i..a (i + 1), F x = ∫ x in a i..a (i + 1), c (m + i) * f x :=
      intervalIntegral.integral_congr_ae (hae i)
    have hK : c (m + i) * f ((((m + i : ℤ)) : ℝ) / R) / R
        = ∫ x in a i..a (i + 1), c (m + i) * f (a i) := by
      rw [intervalIntegral.integral_const, hstep i, smul_eq_mul]
      simp only [ha]
      ring
    rw [hI, hK, ← intervalIntegral.integral_sub intervalIntegrable_const
      (f := fun _ => c (m + i) * f (a i)) (g := fun x => c (m + i) * f x)
      ((continuous_const.mul hf).intervalIntegrable _ _)]
    have hb : ∀ x ∈ Set.uIoc (a i) (a (i + 1)),
        ‖c (m + i) * f (a i) - c (m + i) * f x‖ ≤ C * ε := by
      intro x hx
      rw [Set.uIoc_of_le (hle i)] at hx
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      refine mul_le_mul (hC _) (hε _ _ ?_) (abs_nonneg _) hC0
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2, hstep i]
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, hstep i, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (R : ℝ))] at this
    refine this.trans_eq ?_
    ring
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Riemann sums with bounded coefficients have the limit of the integrals against the step
functions of the coefficients. -/
lemma sum_tendsto {f : ℝ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (R : ℕ → ℕ) (hR : ∀ j, 1 ≤ R j) (hRt : Tendsto R atTop atTop)
    (m n : ℕ → ℤ) (hmn : ∀ j, m j ≤ n j) (c : ℕ → ℤ → ℝ) (C : ℝ) (hC : ∀ j k, |c j k| ≤ C)
    (α β : ℝ) (hα : Tendsto (fun j => (m j : ℝ) / R j) atTop (𝓝 α))
    (hβ : Tendsto (fun j => (n j : ℝ) / R j) atTop (𝓝 β)) (V : ℝ)
    (hV : Tendsto (fun j => ∫ x in α..β, c j ⌊(R j : ℝ) * x⌋ * f x) atTop (𝓝 V)) :
    Tendsto (fun j => (∑ k ∈ Finset.Ico (m j) (n j), c j k * f ((k : ℝ) / R j)) / R j)
      atTop (𝓝 V) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  obtain ⟨S, hS⟩ := hf.bounded_above_of_compact_support hfs
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hmeas : ∀ j, Measurable fun x => c j ⌊(R j : ℝ) * x⌋ * f x := fun j =>
    ((measurable_from_top (f := c j)).comp
      (Int.measurable_floor.comp (measurable_const_mul _))).mul hf.measurable
  have hbd : ∀ j x, |c j ⌊(R j : ℝ) * x⌋ * f x| ≤ C * S := fun j x => by
    rw [abs_mul]
    exact mul_le_mul (hC _ _) (by simpa [Real.norm_eq_abs] using hS x) (abs_nonneg _) hC0
  -- the integrals between the true ends have the same limit
  have hE : Tendsto (fun j => ∫ x in ((m j : ℝ) / R j)..((n j : ℝ) / R j),
      c j ⌊(R j : ℝ) * x⌋ * f x) atTop (𝓝 V) := by
    have h0 : Tendsto (fun j => (∫ x in ((m j : ℝ) / R j)..((n j : ℝ) / R j),
        c j ⌊(R j : ℝ) * x⌋ * f x) - ∫ x in α..β, c j ⌊(R j : ℝ) * x⌋ * f x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j => ?_) (?_ : Tendsto (fun j =>
        C * S * (|(m j : ℝ) / R j - α| + |(n j : ℝ) / R j - β|)) atTop (𝓝 0))
      · rw [Real.norm_eq_abs]
        exact integral_ends (hmeas j) (hbd j) _ _ _ _
      · have := ((hα.sub_const α).abs.add (hβ.sub_const β).abs).const_mul (C * S)
        simpa using this
    simpa using h0.add hV
  have hD : Tendsto (fun j => (∑ k ∈ Finset.Ico (m j) (n j), c j k * f ((k : ℝ) / R j)) / R j
      - ∫ x in ((m j : ℝ) / R j)..((n j : ℝ) / R j), c j ⌊(R j : ℝ) * x⌋ * f x)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set L : ℝ := |β - α| + 1 with hL
    have hL0 : 0 < L := by positivity
    set ε' : ℝ := ε / (C * L + 1) with hε'
    have hε'0 : 0 < ε' := by positivity
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1
      (hfs.uniformContinuous_of_continuous hf) ε' hε'0
    have hlen : ∀ᶠ j in atTop, (n j : ℝ) / R j - (m j : ℝ) / R j ≤ L := by
      have := (hβ.sub hα).eventually_le_const (u := L)
        (lt_of_le_of_lt (le_abs_self _) (lt_add_one _))
      exact this
    have hsmall : ∀ᶠ j in atTop, 1 / (R j : ℝ) < δ := by
      have h1 : Tendsto (fun j => (R j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hRt
      have h2 : Tendsto (fun j => 1 / (R j : ℝ)) atTop (𝓝 0) := by
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
      exact h2.eventually_lt_const hδ
    filter_upwards [hlen, hsmall] with j hj hjs
    obtain ⟨N, hN⟩ := Int.le.dest (hmn j)
    have hR0 : (0 : ℝ) < R j := by exact_mod_cast hR j
    have hosc : ∀ x y : ℝ, |x - y| ≤ 1 / (R j : ℝ) → |f x - f y| ≤ ε' := fun x y hxy => by
      have := huc (a := x) (b := y) (by rw [Real.dist_eq]; exact lt_of_le_of_lt hxy hjs)
      rw [Real.dist_eq] at this
      exact this.le
    have key := riemann_bound hf (c j) (R j) (hR j) (m j) N (hC j) hosc
    rw [hN] at key
    have hNL : (N : ℝ) / R j ≤ L := by
      have : (n j : ℝ) = (m j : ℝ) + N := by rw [← hN]; push_cast; ring
      rw [this] at hj
      have e : ((m j : ℝ) + N) / R j - (m j : ℝ) / R j = (N : ℝ) / R j := by ring
      linarith
    rw [Real.dist_eq, sub_zero]
    refine lt_of_le_of_lt key ?_
    have h1 : C * N / R j * ε' ≤ C * L * ε' := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNL hC0) hε'0.le
    have h2 : C * L * ε' < ε := by
      have h3 : (C * L + 1) * ε' = ε := by
        rw [hε']; field_simp
      nlinarith
    exact lt_of_le_of_lt h1 h2
  simpa using hD.add hE

/-! ### Weak limits of bounded functions -/

/-- A sequence of functions with values in `[0, 1]` has a subsequence which converges weakly
against bounded measurable functions on `[-B, B]`, to a function with values in `[0, 1]`. -/
lemma weak_limit (B : ℝ) (g : ℕ → ℝ → ℝ) (hg : ∀ j, Measurable (g j))
    (h0 : ∀ j x, 0 ≤ g j x) (h1 : ∀ j x, g j x ≤ 1) :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ u : ℝ → ℝ, Measurable u → ∀ S : ℝ, (∀ x, |u x| ≤ S) →
        Tendsto (fun j => ∫ x in Set.Icc (-B) B, g (ψ j) x * u x) atTop
          (𝓝 (∫ x in Set.Icc (-B) B, h x * u x)) := by
  set μ : Measure ℝ := volume.restrict (Set.Icc (-B) B) with hμ
  have : IsFiniteMeasure μ := by
    rw [hμ]
    exact isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have habs : ∀ j x, ‖g j x‖ ≤ 1 := fun j x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 j x)]; exact h1 j x
  have hmem : ∀ j, MemLp (g j) 2 μ := fun j =>
    MemLp.of_bound (hg j).aestronglyMeasurable 1 (ae_of_all _ (habs j))
  have hmemu : ∀ u : ℝ → ℝ, Measurable u → ∀ S : ℝ, (∀ x, |u x| ≤ S) → MemLp u 2 μ :=
    fun u hu S hS => MemLp.of_bound hu.aestronglyMeasurable S
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hS x)
  set G : ℕ → Lp ℝ 2 μ := fun j => (hmem j).toLp (g j) with hG
  set r : ℝ := (measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * 1 with hr
  have hnorm : ∀ j, ‖G j‖ ≤ r := fun j => by
    refine Lp.norm_le_of_ae_bound zero_le_one ?_
    filter_upwards [(hmem j).coeFn_toLp] with x hx
    rw [hG]
    simp only
    rw [hx]
    exact habs j x
  set x : ℕ → WeakDual ℝ (Lp ℝ 2 μ) := fun j =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (G j)) with hx
  have hxm : ∀ j, x j ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall
      (0 : StrongDual ℝ (Lp ℝ 2 μ)) r := fun j => by
    rw [Set.mem_preimage, mem_closedBall_zero_iff]
    show ‖InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (G j)‖ ≤ r
    rw [LinearIsometryEquiv.norm_map]
    exact hnorm j
  obtain ⟨Φ, -, ψ, hψ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 μ) 0 r hxm
  set H : Lp ℝ 2 μ :=
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (WeakDual.toStrongDual Φ) with hH
  have hpair : ∀ F : Lp ℝ 2 μ, Tendsto (fun j => ⟪G (ψ j), F⟫_ℝ) atTop (𝓝 ⟪H, F⟫_ℝ) := by
    intro F
    have := ((WeakDual.eval_continuous F).tendsto Φ).comp hlim
    have e : ⟪H, F⟫_ℝ = Φ F := by
      rw [hH, InnerProductSpace.toDual_symm_apply]
      rfl
    rw [e]
    exact this
  have hinner : ∀ (v : Lp ℝ 2 μ) (w : ℝ → ℝ), (v : ℝ → ℝ) =ᵐ[μ] w →
      ∀ (u : ℝ → ℝ) (hu : MemLp u 2 μ), ⟪v, hu.toLp u⟫_ℝ = ∫ x, w x * u x ∂μ := by
    intro v w hv u hu
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv, hu.coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2, RCLike.inner_apply, conj_trivial, mul_comm]
  set h₁ : ℝ → ℝ := (Lp.aestronglyMeasurable H).mk (H : ℝ → ℝ) with hh₁
  have hh₁m : Measurable h₁ := (Lp.aestronglyMeasurable H).stronglyMeasurable_mk.measurable
  have hh₁ae : (H : ℝ → ℝ) =ᵐ[μ] h₁ := (Lp.aestronglyMeasurable H).ae_eq_mk
  have hweak : ∀ u : ℝ → ℝ, Measurable u → ∀ S : ℝ, (∀ x, |u x| ≤ S) →
      Tendsto (fun j => ∫ x, g (ψ j) x * u x ∂μ) atTop (𝓝 (∫ x, h₁ x * u x ∂μ)) := by
    intro u hu S hS
    have hu2 := hmemu u hu S hS
    have := hpair (hu2.toLp u)
    rw [hinner H h₁ hh₁ae u hu2] at this
    refine this.congr fun j => ?_
    exact hinner (G (ψ j)) (g (ψ j)) (hmem (ψ j)).coeFn_toLp u hu2
  -- the values of the limit lie in [0, 1]
  have hint : Integrable h₁ μ := ((Lp.memLp H).integrable one_le_two).congr hh₁ae
  have hset : ∀ s : Set ℝ, MeasurableSet s →
      0 ≤ ∫ x in s, h₁ x ∂μ ∧ ∫ x in s, h₁ x ∂μ ≤ ∫ x in s, (1 : ℝ) ∂μ := by
    intro s hs
    have hu : Measurable (s.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hs
    have huS : ∀ x, |s.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := fun x => by
      by_cases hxs : x ∈ s <;> simp [hxs]
    have key := hweak _ hu 1 huS
    have e : ∀ w : ℝ → ℝ, ∫ x, w x * s.indicator (fun _ => (1 : ℝ)) x ∂μ = ∫ x in s, w x ∂μ := by
      intro w
      rw [← integral_indicator hs]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hys : y ∈ s <;> simp [hys]
    rw [e h₁] at key
    simp only [e] at key
    refine ⟨ge_of_tendsto' key fun j => integral_nonneg fun y => h0 _ y,
      le_of_tendsto' key fun j => ?_⟩
    have hgi : Integrable (g (ψ j)) μ := (hmem (ψ j)).integrable one_le_two
    exact integral_mono hgi.integrableOn (integrable_const 1).integrableOn fun y => h1 _ y
  have hnn : 0 ≤ᵐ[μ] h₁ :=
    ae_nonneg_of_forall_setIntegral_nonneg hint fun s hs _ => (hset s hs).1
  have hle1 : 0 ≤ᵐ[μ] fun x => 1 - h₁ x := by
    refine ae_nonneg_of_forall_setIntegral_nonneg (f := fun x => 1 - h₁ x)
      ((integrable_const 1).sub hint) fun s hs _ => ?_
    rw [integral_sub (integrable_const 1).integrableOn hint.integrableOn]
    linarith [(hset s hs).2]
  refine ⟨fun x => max 0 (min 1 (h₁ x)), measurable_const.max (measurable_const.min hh₁m),
    fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ψ, hψ, fun u hu S hS => ?_⟩
  have e : ∫ x, max 0 (min 1 (h₁ x)) * u x ∂μ = ∫ x, h₁ x * u x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hnn, hle1] with y hy1 hy2
    have hy1' : 0 ≤ h₁ y := hy1
    have hy2' : 0 ≤ 1 - h₁ y := hy2
    rw [min_eq_right (by linarith), max_eq_right hy1']
  rw [e]
  exact hweak u hu S hS

/-! ### The limit of the odometers -/

/-- Asymptotically equicontinuous step functions which converge at the rationals converge
locally uniformly to a continuous function. -/
lemma uniform_limit (A : ℝ) (v : ℕ → ℝ → ℝ)
    (heq : ∀ κ : ℝ, 0 < κ → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ x y : ℝ,
      |x| ≤ A - κ → |y| ≤ A - κ → |x - y| ≤ δ → |v j x - v j y| ≤ η)
    (hq : ∀ q : ℚ, ∃ l : ℝ, Tendsto (fun j => v j q) atTop (𝓝 l)) :
    ∃ U : ℝ → ℝ, (∀ x ∈ Set.Ioo (-A) A, Tendsto (fun j => v j x) atTop (𝓝 (U x))) ∧
      ContinuousOn U (Set.Ioo (-A) A) ∧
      ∀ κ : ℝ, 0 < κ → ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
        ∀ x ∈ Set.Icc (-(A - κ)) (A - κ), |v j x - U x| ≤ η := by
  set U : ℝ → ℝ := fun x => limUnder atTop (fun j => v j x) with hU
  have hconv : ∀ x ∈ Set.Ioo (-A) A, Tendsto (fun j => v j x) atTop (𝓝 (U x)) := by
    intro x hx
    have hxA : |x| < A := abs_lt.2 hx
    have hcau : CauchySeq (fun j => v j x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      set κ : ℝ := (A - |x|) / 2 with hκ
      have hκ0 : 0 < κ := by rw [hκ]; linarith
      obtain ⟨δ, hδ, hev⟩ := heq κ hκ0 (ε / 4) (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + min δ κ by
        linarith [lt_min hδ hκ0])
      have hxq : |x - (q : ℝ)| ≤ min δ κ := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      have hx1 : |x| ≤ A - κ := by rw [hκ]; linarith
      have hq3 : |(q : ℝ)| ≤ A - κ := by
        have h1 : |(q : ℝ)| ≤ |x| + |x - (q : ℝ)| := by
          have := abs_sub_abs_le_abs_sub (q : ℝ) x
          rw [abs_sub_comm (q : ℝ) x] at this
          linarith
        have h2 : |x - (q : ℝ)| ≤ κ := hxq.trans (min_le_right _ _)
        have h3 : |x| = A - 2 * κ := by rw [hκ]; ring
        linarith
      obtain ⟨l, hl⟩ := hq q
      obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.1 hl.cauchySeq (ε / 4) (by linarith)
      obtain ⟨N2, hN2⟩ := eventually_atTop.1 hev
      refine ⟨max N1 N2, fun j hj k hk => ?_⟩
      have e1 := hN2 j (le_trans (le_max_right _ _) hj) x q hx1 hq3 (hxq.trans (min_le_left _ _))
      have e2 := hN2 k (le_trans (le_max_right _ _) hk) x q hx1 hq3 (hxq.trans (min_le_left _ _))
      have e3 := hN1 j (le_trans (le_max_left _ _) hj) k (le_trans (le_max_left _ _) hk)
      rw [Real.dist_eq] at e3 ⊢
      have t1 := abs_sub_le (v j x) (v j q) (v k x)
      have t2 := abs_sub_le (v j q) (v k q) (v k x)
      rw [abs_sub_comm (v k q) (v k x)] at t2
      linarith
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcau
    exact tendsto_nhds_limUnder ⟨l, hl⟩
  have hmod : ∀ κ : ℝ, 0 < κ → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ (∀ᶠ j in atTop, ∀ x y : ℝ,
      |x| ≤ A - κ → |y| ≤ A - κ → |x - y| ≤ δ → |v j x - v j y| ≤ η) ∧
      ∀ x y : ℝ, |x| ≤ A - κ → |y| ≤ A - κ → |x - y| ≤ δ → |U x - U y| ≤ η := by
    intro κ hκ η hη
    obtain ⟨δ, hδ, hev⟩ := heq κ hκ η hη
    refine ⟨δ, hδ, hev, fun x y hx hy hxy => ?_⟩
    have hx' : x ∈ Set.Ioo (-A) A := abs_lt.1 (by linarith)
    have hy' : y ∈ Set.Ioo (-A) A := abs_lt.1 (by linarith)
    refine le_of_tendsto ((hconv x hx').sub (hconv y hy')).abs ?_
    filter_upwards [hev] with j hj using hj x y hx hy hxy
  refine ⟨U, hconv, ?_, ?_⟩
  · rw [Metric.continuousOn_iff]
    intro x hx ε hε
    have hxA : |x| < A := abs_lt.2 hx
    set κ : ℝ := (A - |x|) / 2 with hκ
    have hκ0 : 0 < κ := by rw [hκ]; linarith
    obtain ⟨δ, hδ, -, hUm⟩ := hmod κ hκ0 (ε / 2) (by linarith)
    refine ⟨min δ κ, lt_min hδ hκ0, fun y _ hyx => ?_⟩
    rw [Real.dist_eq] at hyx ⊢
    have hx1 : |x| ≤ A - κ := by rw [hκ]; linarith
    have hy1 : |y| ≤ A - κ := by
      have h1 := abs_sub_abs_le_abs_sub y x
      have h2 : |y - x| ≤ κ := le_of_lt (lt_of_lt_of_le hyx (min_le_right _ _))
      have h3 : |x| = A - 2 * κ := by rw [hκ]; ring
      linarith
    have := hUm y x hy1 hx1 (le_of_lt (lt_of_lt_of_le hyx (min_le_left _ _)))
    linarith
  · intro κ hκ η hη
    obtain ⟨δ, hδ, hev, hUm⟩ := hmod κ hκ (η / 3) (by linarith)
    obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact
      (isCompact_Icc (a := -(A - κ)) (b := A - κ)) hδ
    have hin : ∀ y ∈ t, ∀ᶠ j in atTop, |v j y - U y| ≤ η / 3 := by
      intro y hy
      have hy1 := hts hy
      have hy2 : y ∈ Set.Ioo (-A) A := ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
      have := Metric.tendsto_nhds.1 (hconv y hy2) (η / 3) (by linarith)
      filter_upwards [this] with j hj
      rw [Real.dist_eq] at hj
      exact hj.le
    filter_upwards [hev, (htf.eventually_all).2 hin] with j hj1 hj2 x hx
    have hxc := hcov hx
    rw [Set.mem_iUnion₂] at hxc
    obtain ⟨y, hy, hxy⟩ := hxc
    rw [Metric.mem_ball, Real.dist_eq] at hxy
    have hx1 : |x| ≤ A - κ := abs_le.2 hx
    have hy1 : |y| ≤ A - κ := abs_le.2 (hts hy)
    have e1 := hj1 x y hx1 hy1 hxy.le
    have e2 := hj2 y hy
    have e3 := hUm x y hx1 hy1 hxy.le
    rw [abs_sub_comm] at e3
    have t1 := abs_sub_le (v j x) (v j y) (U x)
    have t2 := abs_sub_le (v j y) (U y) (U x)
    linarith

end ExtractProof

open ExtractProof

/-- Compactness (l.342-344). -/
theorem Extract_holds : Extract := by
  intro hWB hSO hOB A M _ _ s hs
  have hR0 : ∀ j, (0 : ℝ) < s.R j := fun j => by exact_mod_cast s.R_pos j
  -- the windows
  have hfin : ∀ j v, sOdoV 1 (s.w j).sites ((s.w j).data (s.ω j)) v ≠ ⊤ := fun j v =>
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (s.bdd j v)
  have hocc : ∀ j k, (s.w j).lo ≤ k → k ≤ (s.w j).hi → (s.w j).occ (s.ω j) k ≤ 1 :=
    fun j k h1 h2 => (hWB hSO hOB (s.w j) (s.ω j) (hfin j) k h1 h2).1
  have hub : ∀ j k, s.u j k ≤ M * s.R j ^ 2 := fun j k =>
    ENat.toNat_le_of_le_natCast (s.bdd j (pt k))
  have hout : ∀ j k, s.u j k ≠ 0 → (s.w j).lo ≤ k ∧ k ≤ (s.w j).hi := by
    intro j k hk
    by_contra hc
    apply hk
    have hnot : pt k ∉ (↑(s.w j).sites : Set (Site 1)) := by
      intro hm
      rw [Finset.mem_coe, Win.sites, lineIcc, Finset.mem_image] at hm
      obtain ⟨k', hk', e⟩ := hm
      have : k' = k := congrFun e 0
      rw [this, Finset.mem_Icc] at hk'
      exact hc hk'
    have h0 : sOdoV 1 (s.w j).sites ((s.w j).data (s.ω j)) (pt k) = 0 :=
      (hOB.2.1 _ _ _).symm.trans (hOB.2.2.2 _ _ _ hnot)
    show (sOdoV 1 (s.w j).sites ((s.w j).data (s.ω j)) (pt k)).toNat = 0
    rw [h0]
    rfl
  -- the rescaled fields
  set v : ℕ → ℝ → ℝ := fun j x => (s.u j ⌊(s.R j : ℝ) * x⌋ : ℝ) / (s.R j : ℝ) ^ 2 with hv
  have hvm : ∀ j x, v j x ∈ Set.Icc (0 : ℝ) M := by
    intro j x
    have h2 : (0 : ℝ) < (s.R j : ℝ) ^ 2 := pow_pos (hR0 j) 2
    refine ⟨by positivity, ?_⟩
    simp only [hv]
    rw [div_le_iff₀ h2]
    exact_mod_cast hub j _
  set m' : ℕ → ℤ := fun j => if (s.w j).qlen = 0 then 0 else (s.w j).qlo with hm'
  set n' : ℕ → ℤ := fun j => m' j + (s.w j).qlen with hn'
  have hmn' : ∀ j, m' j ≤ n' j := fun j => by simp only [hn']; omega
  -- the window at scale `R`
  have hwin : ∀ j, -((A : ℝ) * s.R j) ≤ ((s.w j).lo : ℝ) ∧ ((s.w j).lo : ℝ) ≤ 0 ∧
      (0 : ℝ) ≤ ((s.w j).hi : ℝ) ∧ ((s.w j).hi : ℝ) ≤ (A : ℝ) * s.R j := by
    intro j
    obtain ⟨h1, h2, h3, h4, -⟩ := s.ok j
    unfold radius at h1 h4
    have e1 : -((A : ℤ) * s.R j) ≤ (s.w j).lo := by omega
    have e4 : (s.w j).hi ≤ (A : ℤ) * s.R j := by omega
    exact ⟨by exact_mod_cast e1, by exact_mod_cast h2, by exact_mod_cast h3,
      by exact_mod_cast e4⟩
  have hqwin : ∀ j, -((A : ℝ) * s.R j) ≤ (m' j : ℝ) ∧ (n' j : ℝ) ≤ (A : ℝ) * s.R j := by
    intro j
    have key : -((A : ℤ) * s.R j) ≤ m' j ∧ n' j ≤ (A : ℤ) * s.R j := by
      obtain ⟨h1, -, -, h4, -, -, -, -, h9⟩ := s.ok j
      unfold radius at h1 h4
      have h0 : (0 : ℤ) ≤ (A : ℤ) * s.R j := by positivity
      by_cases hq : (s.w j).qlen = 0
      · simp only [hn', hm', hq, ite_true, Nat.cast_zero, add_zero]
        omega
      · have := h9 hq
        simp only [hn', hm', hq, ite_false]
        omega
    exact ⟨by exact_mod_cast key.1, by exact_mod_cast key.2⟩
  -- first subsequence
  set P : ℕ → ℝ × ℝ × ℝ × ℝ × (ℚ → ℝ) := fun j =>
    (((s.w j).lo : ℝ) / s.R j, ((s.w j).hi : ℝ) / s.R j, (m' j : ℝ) / s.R j,
      (n' j : ℝ) / s.R j, fun q : ℚ => v j q) with hP
  have hK : IsCompact ((Set.Icc (-(A : ℝ)) 0) ×ˢ (Set.Icc (0 : ℝ) A) ×ˢ
      (Set.Icc (-(A : ℝ)) A) ×ˢ (Set.Icc (-(A : ℝ)) A) ×ˢ
      (Set.univ.pi fun _ : ℚ => Set.Icc (0 : ℝ) M)) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_univ_pi fun _ => isCompact_Icc))))
  have hPm : ∀ j, P j ∈ (Set.Icc (-(A : ℝ)) 0) ×ˢ (Set.Icc (0 : ℝ) A) ×ˢ
      (Set.Icc (-(A : ℝ)) A) ×ˢ (Set.Icc (-(A : ℝ)) A) ×ˢ
      (Set.univ.pi fun _ : ℚ => Set.Icc (0 : ℝ) M) := by
    intro j
    obtain ⟨h1, h2, h3, h4⟩ := hwin j
    obtain ⟨q1, q2⟩ := hqwin j
    have hmn : (m' j : ℝ) ≤ n' j := by exact_mod_cast hmn' j
    have hdiv : ∀ z : ℝ, -((A : ℝ) * s.R j) ≤ z → z ≤ (A : ℝ) * s.R j →
        z / s.R j ∈ Set.Icc (-(A : ℝ)) A := fun z hz1 hz2 => by
      constructor
      · rw [le_div_iff₀ (hR0 j)]; linarith
      · rw [div_le_iff₀ (hR0 j)]; exact hz2
    have hAR : (0 : ℝ) ≤ (A : ℝ) * s.R j := by positivity
    refine ⟨⟨(hdiv _ h1 (h2.trans hAR)).1, div_nonpos_of_nonpos_of_nonneg h2 (hR0 j).le⟩,
      ⟨div_nonneg h3 (hR0 j).le, (hdiv _ (le_trans (neg_nonpos.2 hAR) h3) h4).2⟩,
      hdiv _ q1 (hmn.trans q2), hdiv _ (q1.trans hmn) q2, fun q _ => hvm j q⟩
  obtain ⟨p, hp, φ₁, hφ₁, hlim⟩ := hK.tendsto_subseq hPm
  obtain ⟨a, b, qa, qb, V⟩ := p
  obtain ⟨hpa, hpb, -, -, -⟩ := hp
  have hta : Tendsto (fun j => ((s.w (φ₁ j)).lo : ℝ) / s.R (φ₁ j)) atTop (𝓝 a) :=
    (continuous_fst.tendsto _).comp hlim
  have htb : Tendsto (fun j => ((s.w (φ₁ j)).hi : ℝ) / s.R (φ₁ j)) atTop (𝓝 b) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have htqa : Tendsto (fun j => (m' (φ₁ j) : ℝ) / s.R (φ₁ j)) atTop (𝓝 qa) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have htqb : Tendsto (fun j => (n' (φ₁ j) : ℝ) / s.R (φ₁ j)) atTop (𝓝 qb) :=
    ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto
      _).comp hlim
  have htV : ∀ q : ℚ, Tendsto (fun j => v (φ₁ j) q) atTop (𝓝 (V q)) := fun q =>
    (((continuous_apply q).comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))).tendsto _).comp hlim
  -- second subsequence: the occupation field
  set c : ℕ → ℤ → ℝ := fun j k =>
    if (s.w j).lo ≤ k ∧ k ≤ (s.w j).hi then ((s.w j).occ (s.ω j) k : ℝ) else 0 with hc
  have hc0 : ∀ j k, 0 ≤ c j k := fun j k => by
    simp only [hc]; split <;> positivity
  have hc1 : ∀ j k, c j k ≤ 1 := fun j k => by
    simp only [hc]
    split
    · rename_i h; exact_mod_cast hocc j k h.1 h.2
    · exact zero_le_one
  obtain ⟨h, hhm, hh01, ψ, hψ, hweak⟩ := weak_limit ((A : ℝ) + 1)
    (fun j x => c (φ₁ j) ⌊(s.R (φ₁ j) : ℝ) * x⌋)
    (fun j => (measurable_from_top (f := c (φ₁ j))).comp
      (Int.measurable_floor.comp (measurable_const_mul _)))
    (fun j x => hc0 _ _) (fun j x => hc1 _ _)
  set φ : ℕ → ℕ := fun j => φ₁ (ψ j) with hφ
  have hφm : StrictMono φ := hφ₁.comp hψ
  have hRt : Tendsto (fun j => s.R (φ j)) atTop atTop := s.R_top.comp hφm.tendsto_atTop
  have hRr : Tendsto (fun j => (s.R (φ j) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hRt
  have hinv : Tendsto (fun j => 1 / (s.R (φ j) : ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hRr
  have hta' : Tendsto (fun j => ((s.w (φ j)).lo : ℝ) / s.R (φ j)) atTop (𝓝 a) :=
    hta.comp hψ.tendsto_atTop
  have htb' : Tendsto (fun j => ((s.w (φ j)).hi : ℝ) / s.R (φ j)) atTop (𝓝 b) :=
    htb.comp hψ.tendsto_atTop
  have htqa' : Tendsto (fun j => (m' (φ j) : ℝ) / s.R (φ j)) atTop (𝓝 qa) :=
    htqa.comp hψ.tendsto_atTop
  have htqb' : Tendsto (fun j => (n' (φ j) : ℝ) / s.R (φ j)) atTop (𝓝 qb) :=
    htqb.comp hψ.tendsto_atTop
  have hab : a ≤ b := hpa.2.trans hpb.1
  have hqab : qa ≤ qb := by
    refine le_of_tendsto_of_tendsto' htqa htqb fun j => ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmn' _) (hR0 _).le
  -- the limit of the odometer
  have heq : ∀ κ : ℝ, 0 < κ → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ x y : ℝ,
      |x| ≤ (A : ℝ) - κ → |y| ≤ (A : ℝ) - κ → |x - y| ≤ δ →
        |v (φ j) x - v (φ j) y| ≤ η := by
    intro κ hκ η hη
    obtain ⟨δ, hδ, hev⟩ := hs (κ / 2) (by linarith) η hη
    refine ⟨δ / 2, by linarith, ?_⟩
    filter_upwards [hφm.tendsto_atTop.eventually hev, hRr.eventually_ge_atTop (2 / κ),
      hRr.eventually_ge_atTop (2 / δ)] with j hj hRκ hRδ x y hx hy hxy
    have hR := hR0 (φ j)
    have hκR : 2 ≤ κ * s.R (φ j) := by
      rw [div_le_iff₀ hκ] at hRκ; linarith
    have hδR : 2 ≤ δ * s.R (φ j) := by
      rw [div_le_iff₀ hδ] at hRδ; linarith
    have hfl : ∀ z : ℝ, |z| ≤ (A : ℝ) - κ →
        |((⌊(s.R (φ j) : ℝ) * z⌋ : ℤ) : ℝ)| ≤ ((A : ℝ) - κ / 2) * s.R (φ j) := by
      intro z hz
      have h1 := Int.floor_le ((s.R (φ j) : ℝ) * z)
      have h2 := Int.lt_floor_add_one ((s.R (φ j) : ℝ) * z)
      have h3 := abs_le.1 hz
      have h4 : (s.R (φ j) : ℝ) * z ≤ (s.R (φ j) : ℝ) * ((A : ℝ) - κ) :=
        mul_le_mul_of_nonneg_left h3.2 hR.le
      have h5 : (s.R (φ j) : ℝ) * (-((A : ℝ) - κ)) ≤ (s.R (φ j) : ℝ) * z :=
        mul_le_mul_of_nonneg_left h3.1 hR.le
      rw [abs_le]
      constructor <;> nlinarith
    have hd : |((⌊(s.R (φ j) : ℝ) * x⌋ : ℤ) : ℝ) - ((⌊(s.R (φ j) : ℝ) * y⌋ : ℤ) : ℝ)|
        ≤ δ * s.R (φ j) := by
      have h1 := Int.floor_le ((s.R (φ j) : ℝ) * x)
      have h2 := Int.lt_floor_add_one ((s.R (φ j) : ℝ) * x)
      have h3 := Int.floor_le ((s.R (φ j) : ℝ) * y)
      have h4 := Int.lt_floor_add_one ((s.R (φ j) : ℝ) * y)
      have h5 := abs_le.1 hxy
      have h6 : (s.R (φ j) : ℝ) * (x - y) ≤ (s.R (φ j) : ℝ) * (δ / 2) :=
        mul_le_mul_of_nonneg_left h5.2 hR.le
      have h7 : (s.R (φ j) : ℝ) * (-(δ / 2)) ≤ (s.R (φ j) : ℝ) * (x - y) :=
        mul_le_mul_of_nonneg_left h5.1 hR.le
      rw [abs_le]
      constructor <;> nlinarith
    have key := hj _ _ (hfl x hx) (hfl y hy) hd
    have h2 : (0 : ℝ) < (s.R (φ j) : ℝ) ^ 2 := pow_pos hR 2
    simp only [hv]
    rw [← sub_div, abs_div, abs_of_pos h2, div_le_iff₀ h2]
    exact key
  obtain ⟨U, hconv, hUc, hunif⟩ := uniform_limit (A : ℝ) (fun j => v (φ j)) heq
    (fun q => ⟨V q, (htV q).comp hψ.tendsto_atTop⟩)
  refine ⟨⟨φ, U, h, a, b, qa, qb⟩, ?_⟩
  refine
    { mono := hφm
      cont := hUc
      bounds := fun x hx => ⟨ge_of_tendsto' (hconv x hx) fun j => (hvm _ x).1,
        le_of_tendsto' (hconv x hx) fun j => (hvm _ x).2⟩
      ends := ⟨hpa.1, hpa.2, hpb.1, hpb.2⟩
      pos := ?_
      meas := hhm
      dens := hh01
      unif := hunif
      lo_lim := hta'
      hi_lim := htb'
      occ_lim := ?_
      q_lim := ?_
      q_none := ?_ }
  · -- the positivity set lies in the limit of the windows
    intro x hx hU
    show x ∈ Set.Ioo a b
    have hcont : ContinuousAt U x := hUc.continuousAt (isOpen_Ioo.mem_nhds hx)
    have hnear : ∀ᶠ y in 𝓝 x, 0 < U y ∧ y ∈ Set.Ioo (-(A : ℝ)) A :=
      (hcont.eventually_const_lt hU).and (isOpen_Ioo.mem_nhds hx)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    have hmain : ∀ y : ℝ, dist y x < ε → a ≤ y ∧ y ≤ b := by
      intro y hy
      obtain ⟨hUy, hyA⟩ := hball hy
      have hev : ∀ᶠ j in atTop, ((s.w (φ j)).lo : ℝ) / s.R (φ j) ≤ y ∧
          y ≤ ((s.w (φ j)).hi : ℝ) / s.R (φ j) + 1 / s.R (φ j) := by
        filter_upwards [(hconv y hyA).eventually_const_lt hUy] with j hj
        have hR := hR0 (φ j)
        have hne : s.u (φ j) ⌊(s.R (φ j) : ℝ) * y⌋ ≠ 0 := by
          intro h0
          simp only [hv, h0, Nat.cast_zero, zero_div, lt_self_iff_false] at hj
        obtain ⟨h1, h2⟩ := hout _ _ hne
        have h3 := Int.floor_le ((s.R (φ j) : ℝ) * y)
        have h4 := Int.lt_floor_add_one ((s.R (φ j) : ℝ) * y)
        have h1' : ((s.w (φ j)).lo : ℝ) ≤ (⌊(s.R (φ j) : ℝ) * y⌋ : ℝ) := by exact_mod_cast h1
        have h2' : (⌊(s.R (φ j) : ℝ) * y⌋ : ℝ) ≤ ((s.w (φ j)).hi : ℝ) := by exact_mod_cast h2
        constructor
        · rw [div_le_iff₀ hR]; linarith
        · rw [← add_div, le_div_iff₀ hR]; linarith
      refine ⟨le_of_tendsto hta' (hev.mono fun j hj => hj.1), ?_⟩
      have := htb'.add hinv
      rw [add_zero] at this
      exact ge_of_tendsto this (hev.mono fun j hj => hj.2)
    have hl := (hmain (x - ε / 2) (by
      rw [Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]; linarith)).1
    have hr := (hmain (x + ε / 2) (by
      rw [Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
        abs_of_pos (by linarith)]; linarith)).2
    exact ⟨by linarith, by linarith⟩
  · -- the occupation field
    intro f hf hfs
    show Tendsto (fun j => (∑ k ∈ Finset.Icc (s.w (φ j)).lo (s.w (φ j)).hi,
        ((s.w (φ j)).occ (s.ω (φ j)) k : ℝ) * f ((k : ℝ) / s.R (φ j))) / s.R (φ j))
      atTop (𝓝 (∫ x in Set.Ioo a b, h x * f x))
    have hsum : ∀ j, ∑ k ∈ Finset.Icc (s.w (φ j)).lo (s.w (φ j)).hi,
        ((s.w (φ j)).occ (s.ω (φ j)) k : ℝ) * f ((k : ℝ) / s.R (φ j))
        = ∑ k ∈ Finset.Ico (s.w (φ j)).lo ((s.w (φ j)).hi + 1),
          c (φ j) k * f ((k : ℝ) / s.R (φ j)) := by
      intro j
      have e : Finset.Ico (s.w (φ j)).lo ((s.w (φ j)).hi + 1)
          = Finset.Icc (s.w (φ j)).lo (s.w (φ j)).hi := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [e]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      simp only [hc, ite_eq_left hk]
    simp only [hsum]
    obtain ⟨S, hS⟩ := hf.bounded_above_of_compact_support hfs
    have hsub : Set.Ioc a b ⊆ Set.Icc (-((A : ℝ) + 1)) ((A : ℝ) + 1) := fun x hx =>
      ⟨by linarith [hx.1, hpa.1], by linarith [hx.2, hpb.2]⟩
    have hind : ∀ w : ℝ → ℝ, ∫ x in Set.Icc (-((A : ℝ) + 1)) ((A : ℝ) + 1),
        w x * (Set.Ioc a b).indicator f x = ∫ x in a..b, w x * f x := by
      intro w
      have e : (fun x => w x * (Set.Ioc a b).indicator f x)
          = (Set.Ioc a b).indicator fun x => w x * f x := by
        funext x
        by_cases hx : x ∈ Set.Ioc a b <;> simp [hx]
      rw [e, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
        intervalIntegral.integral_of_le hab]
    have hIoo : ∫ x in Set.Ioo a b, h x * f x = ∫ x in a..b, h x * f x := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    rw [hIoo]
    refine sum_tendsto hf hfs (fun j => s.R (φ j)) (fun j => s.R_pos _) hRt
      (fun j => (s.w (φ j)).lo) (fun j => (s.w (φ j)).hi + 1) (fun j => ?_)
      (fun j => c (φ j)) 1 (fun j k => ?_) a b hta' ?_ _ ?_
    · obtain ⟨-, h2, h3, -⟩ := s.ok (φ j)
      omega
    · rw [abs_of_nonneg (hc0 _ _)]
      exact hc1 _ _
    · have := htb'.add hinv
      rw [add_zero] at this
      refine this.congr fun j => ?_
      push_cast
      ring
    · have hSu : ∀ x, |(Set.Ioc a b).indicator f x| ≤ S := fun x => by
        have hx := hS x
        rw [Real.norm_eq_abs] at hx
        by_cases hm : x ∈ Set.Ioc a b
        · simpa [hm] using hx
        · simpa [hm] using (abs_nonneg _).trans hx
      have := hweak _ (hf.measurable.indicator measurableSet_Ioc) S hSu
      rw [hind] at this
      refine this.congr fun j => ?_
      exact hind _
  · -- the added interval
    intro f hf hfs
    show Tendsto (fun j => (∑ k ∈ Finset.Ico (s.w (φ j)).qlo
          ((s.w (φ j)).qlo + (s.w (φ j)).qlen), 2 * f ((k : ℝ) / s.R (φ j))) / s.R (φ j))
      atTop (𝓝 (∫ x, qstar qa qb x * f x))
    have hsum : ∀ j, ∑ k ∈ Finset.Ico (s.w (φ j)).qlo ((s.w (φ j)).qlo + (s.w (φ j)).qlen),
        2 * f ((k : ℝ) / s.R (φ j))
        = ∑ k ∈ Finset.Ico (m' (φ j)) (n' (φ j)), 2 * f ((k : ℝ) / s.R (φ j)) := by
      intro j
      by_cases hq : (s.w (φ j)).qlen = 0
      · simp only [hn', hq, Nat.cast_zero, add_zero, Finset.Ico_self]
      · simp only [hn', hm', ite_eq_right hq]
    simp only [hsum]
    have hint : ∫ x, qstar qa qb x * f x = ∫ x in qa..qb, 2 * f x := by
      have e : (fun x => qstar qa qb x * f x) = (Set.Icc qa qb).indicator fun x => 2 * f x := by
        funext x
        by_cases hx : x ∈ Set.Icc qa qb <;> simp [qstar, hx]
      rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hqab]
    rw [hint]
    exact sum_tendsto hf hfs (fun j => s.R (φ j)) (fun j => s.R_pos _) hRt
      (fun j => m' (φ j)) (fun j => n' (φ j)) (fun j => hmn' _)
      (fun _ _ => 2) 2 (fun _ _ => by norm_num) qa qb htqa' htqb' _ tendsto_const_nhds
  · -- no added interval
    intro hq
    show qa = qb
    have e : ∀ j, n' j = m' j := fun j => by simp only [hn', hq j, Nat.cast_zero, add_zero]
    refine tendsto_nhds_unique htqa (htqb.congr fun j => ?_)
    rw [e]

end ArwPaired
