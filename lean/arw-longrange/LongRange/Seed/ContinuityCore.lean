/-
The continuity theorem for the tail measures.

With `w = e^{-X/n}` the finite measures `√n (1 - w) dμ` on `w ∈ [0, 1]` have convergent moments:
the moment `k` is a difference of two values of the Laplace transform. By the approximation theorem
of Weierstrass their integrals converge for every continuous function, and the limit is the image of
`max(a,0)/s δ_0 + c y^{-3/2} e^{-by} (1 - e^{-y}) dy`. The tail is squeezed between two continuous
functions.

Taken from the library on the activated random walk in high dimension (see NOTICE.md).
-/
import LongRange.StageBSeed

set_option autoImplicit false

namespace ArwLongrange.Continuity

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-! ## The statement -/

/-- `e^{-zX}` with `e^{-∞} = 0`. -/
noncomputable def expNeg (z : ℝ) (X : ℝ≥0∞) : ℝ := if X = ⊤ then 0 else Real.exp (-z * X.toReal)

/-- The continuity theorem for the tail measures, with `∫ (1 - e^{-ty}) dμ_a = F(t)`.
No property of the walk enters. -/
def ContinuityStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ a : ℝ, ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
    ∀ μ : ℕ → Measure ℝ≥0∞, (∀ d, IsProbabilityMeasure (μ d)) →
    (∀ t : ℝ, 0 < t → Tendsto (fun d => Real.sqrt (n d) * ∫ X, 1 - expNeg (t / n d) X ∂μ d)
      atTop (𝓝 ((a + Real.sqrt (a ^ 2 + 4 * sOf lam * uOf lam * t)) / (2 * sOf lam)))) →
    ∀ x : ℝ, 0 < x →
      Tendsto (fun d => Real.sqrt (n d) * (μ d).real {X | ENNReal.ofReal (x * n d) ≤ X})
        atTop (𝓝 (tailLimit lam a x))

/-! ## The integral of the Lévy density -/

/-- The density `y^{-3/2} e^{-by}`. -/
private noncomputable def Continuity_dens (b y : ℝ) : ℝ := y ^ (-(3 / 2) : ℝ) * Real.exp (-b * y)

private lemma Continuity_gamma_half (r : ℝ) (hr : 0 < r) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (-(1 / 2) : ℝ) * Real.exp (-(r * y)))
      = ENNReal.ofReal (Real.sqrt Real.pi * r ^ (-(1 / 2) : ℝ)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := r) (by norm_num) hr
  have he : ((1 : ℝ) / 2 - 1) = -(1 / 2) := by norm_num
  rw [he, Real.Gamma_one_half_eq] at h
  have hval : (1 / r) ^ ((1 : ℝ) / 2) * Real.sqrt Real.pi
      = Real.sqrt Real.pi * r ^ (-(1 / 2) : ℝ) := by
    rw [one_div r, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, mul_comm]
  rw [hval] at h
  rw [← h]
  refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
  · refine Integrable.of_integral_ne_zero ?_
    rw [h]
    have : 0 < Real.sqrt Real.pi * r ^ (-(1 / 2) : ℝ) :=
      mul_pos (Real.sqrt_pos.2 Real.pi_pos) (Real.rpow_pos_of_pos hr _)
    exact this.ne'
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hy) _) (Real.exp_nonneg _)

private lemma Continuity_inner (b t y : ℝ) (ht : 0 ≤ t) (hy : 0 < y) :
    ∫⁻ r in Ioc b (b + t), ENNReal.ofReal (y ^ (-(1 / 2) : ℝ) * Real.exp (-(r * y)))
      = ENNReal.ofReal ((1 - Real.exp (-t * y)) * Continuity_dens b y) := by
  have hcont : Continuous fun r : ℝ => y ^ (-(1 / 2) : ℝ) * Real.exp (-(r * y)) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Ioc)
    (Eventually.of_forall fun r => mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_nonneg _))]
  congr 1
  rw [← intervalIntegral.integral_of_le (by linarith)]
  have hd : ∀ r : ℝ, HasDerivAt (fun r => -(y ^ (-(3 / 2) : ℝ) * Real.exp (-(r * y))))
      (y ^ (-(1 / 2) : ℝ) * Real.exp (-(r * y))) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => -(r * y)) (-(1 * y)) r :=
      ((hasDerivAt_id' r).mul_const y).neg
    rw [one_mul] at h1
    have h2 := (h1.exp.const_mul (y ^ (-(3 / 2) : ℝ))).neg
    have he : y ^ (-(1 / 2) : ℝ) = y ^ (-(3 / 2) : ℝ) * y := by
      rw [← Real.rpow_add_one hy.ne']; norm_num
    have : -(y ^ (-(3 / 2) : ℝ) * (Real.exp (-(r * y)) * -y))
        = y ^ (-(1 / 2) : ℝ) * Real.exp (-(r * y)) := by rw [he]; ring
    rw [this] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hcont.intervalIntegrable _ _), Continuity_dens]
  have h1 : Real.exp (-((b + t) * y)) = Real.exp (-b * y) * Real.exp (-t * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(b * y)) = Real.exp (-b * y) := by rw [neg_mul]
  rw [h1, h2]; ring

private lemma Continuity_levy_lintegral (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-t * y)) * Continuity_dens b y)
      = ENNReal.ofReal (2 * Real.sqrt Real.pi * (Real.sqrt (b + t) - Real.sqrt b)) := by
  have h1 : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-t * y)) * Continuity_dens b y)
      = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ r in Ioc b (b + t),
          ENNReal.ofReal (y ^ (-(1 / 2) : ℝ) * Real.exp (-(r * y))) :=
    setLIntegral_congr_fun measurableSet_Ioi fun y hy => (Continuity_inner b t y ht hy).symm
  rw [h1, lintegral_lintegral_swap]
  swap
  · have : Measurable fun p : ℝ × ℝ => p.1 ^ (-(1 / 2) : ℝ) * Real.exp (-(p.2 * p.1)) :=
      (measurable_fst.pow_const _).mul ((measurable_snd.mul measurable_fst).neg.exp)
    exact this.ennreal_ofReal.aemeasurable
  have h2 : ∫⁻ r in Ioc b (b + t), ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (y ^ (-(1 / 2) : ℝ) * Real.exp (-(r * y)))
      = ∫⁻ r in Ioc b (b + t), ENNReal.ofReal (Real.sqrt Real.pi * r ^ (-(1 / 2) : ℝ)) :=
    setLIntegral_congr_fun measurableSet_Ioc fun r hr =>
      Continuity_gamma_half r (lt_of_le_of_lt hb hr.1)
  rw [h2]
  have hint : IntervalIntegrable (fun r : ℝ => Real.sqrt Real.pi * r ^ (-(1 / 2) : ℝ)) volume b
      (b + t) := (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hint)]
  swap
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_)
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (lt_of_le_of_lt hb hr.1).le _)
  congr 1
  rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num))]
  have he : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by norm_num
  rw [he, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  ring

private lemma Continuity_dens_nonneg (b : ℝ) {y : ℝ} (hy : 0 < y) : 0 ≤ Continuity_dens b y :=
  mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_nonneg _)

private lemma Continuity_levy (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    IntegrableOn (fun y => (1 - Real.exp (-t * y)) * Continuity_dens b y) (Ioi 0) ∧
    ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-t * y)) * Continuity_dens b y
      = 2 * Real.sqrt Real.pi * (Real.sqrt (b + t) - Real.sqrt b) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (1 - Real.exp (-t * y)) * Continuity_dens b y := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : 0 < y) => ?_)
    refine mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_)) (Continuity_dens_nonneg b hy)
    have := mul_nonneg ht hy.le
    linarith [neg_mul t y]
  have hm : AEStronglyMeasurable (fun y => (1 - Real.exp (-t * y)) * Continuity_dens b y)
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold Continuity_dens
    exact ((measurable_const.sub ((measurable_const.mul measurable_id).exp))).mul
      ((measurable_id.pow_const _).mul ((measurable_const.mul measurable_id).exp))
  have hval := Continuity_levy_lintegral b t hb ht
  have hi : IntegrableOn (fun y => (1 - Real.exp (-t * y)) * Continuity_dens b y) (Ioi 0) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, hval]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm, hval, ENNReal.toReal_ofReal]
  refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith)))

/-! ## The variable `w = e^{-X/n}` -/

private lemma Continuity_expNeg_meas (z : ℝ) : Measurable (expNeg z) := by
  unfold expNeg
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const
    ((measurable_const.mul ENNReal.measurable_toReal).exp)

private lemma Continuity_expNeg_mem {z : ℝ} (hz : 0 ≤ z) (X : ℝ≥0∞) : expNeg z X ∈ Icc (0 : ℝ) 1 := by
  unfold expNeg
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨Real.exp_nonneg _, Real.exp_le_one_iff.2 ?_⟩
    have := mul_nonneg hz (ENNReal.toReal_nonneg (a := X))
    linarith [neg_mul z X.toReal]

private lemma Continuity_expNeg_pow (z : ℝ) (k : ℕ) (hk : k ≠ 0) (X : ℝ≥0∞) :
    expNeg z X ^ k = expNeg (k * z) X := by
  unfold expNeg
  split
  · exact zero_pow hk
  · rw [← Real.exp_nat_mul]; congr 1; ring

private lemma Continuity_integrable (ρ : Measure ℝ≥0∞) [IsFiniteMeasure ρ] {f : ℝ≥0∞ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ X, |f X| ≤ C) : Integrable f ρ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun X => hC X)

/-! ## The theorem -/

theorem ContinuityStmt_holds : ContinuityStmt := by
  intro lam hlam a n hn μ hμ hF x hx
  -- constants
  have hs : 0 < sOf lam := div_pos hlam (by linarith)
  have hu : 0 < uOf lam := by
    unfold uOf sOf
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  set s := sOf lam with hsdef
  set u := uOf lam with hudef
  set b := a ^ 2 / (4 * s * u) with hbdef
  have hb : 0 ≤ b := by positivity
  set c := Real.sqrt (u / s) / (2 * Real.sqrt Real.pi) with hcdef
  have hc : 0 ≤ c := by positivity
  set A := max a 0 / s with hAdef
  have hA : 0 ≤ A := div_nonneg (le_max_right _ _) hs.le
  set F : ℝ → ℝ := fun t => (a + Real.sqrt (a ^ 2 + 4 * s * u * t)) / (2 * s) with hFdef
  -- the Levy integral in the constants of the statement
  have hlevy : ∀ t : ℝ, 0 ≤ t →
      A + c * ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-t * y)) * Continuity_dens b y = F t := by
    intro t ht
    rw [(Continuity_levy b t hb ht).2]
    have hsu : 0 < s * u := mul_pos hs hu
    have h1 : Real.sqrt (b + t) = Real.sqrt (a ^ 2 + 4 * s * u * t) / (2 * Real.sqrt (s * u)) := by
      have : b + t = (a ^ 2 + 4 * s * u * t) / (2 ^ 2 * (s * u)) := by
        rw [hbdef]; field_simp; ring
      rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt b = |a| / (2 * Real.sqrt (s * u)) := by
      have : b = a ^ 2 / (2 ^ 2 * (s * u)) := by rw [hbdef]; ring
      rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs]
    have h3 : Real.sqrt (u / s) / Real.sqrt (s * u) = 1 / s := by
      rw [← Real.sqrt_div' _ hsu.le]
      have : u / s / (s * u) = (1 / s) ^ 2 := by field_simp
      rw [this, Real.sqrt_sq (by positivity)]
    have h4 : max a 0 = (a + |a|) / 2 := by
      rcases le_total 0 a with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have h5 : c * (2 * Real.sqrt Real.pi * (Real.sqrt (b + t) - Real.sqrt b))
        = (Real.sqrt (a ^ 2 + 4 * s * u * t) - |a|) / (2 * s) := by
      have h6 : c * (2 * Real.sqrt Real.pi * (Real.sqrt (b + t) - Real.sqrt b))
          = (Real.sqrt (u / s) / Real.sqrt (s * u))
            * ((Real.sqrt (a ^ 2 + 4 * s * u * t) - |a|) / 2) := by
        rw [h1, h2, hcdef]; field_simp
      rw [h6, h3]; field_simp
    rw [h5, hAdef, h4, hFdef]
    field_simp
    ring
  have hF0 : ∀ t : ℝ, 0 < t → Tendsto (fun d => Real.sqrt (n d) *
      ∫ X, 1 - expNeg (t / n d) X ∂μ d) atTop (𝓝 (F t)) := hF
  -- the two functionals
  set w : ℕ → ℝ≥0∞ → ℝ := fun d X => expNeg (1 / (n d : ℝ)) X with hwdef
  set I : ℕ → (ℝ → ℝ) → ℝ := fun d g =>
    Real.sqrt (n d) * ∫ X, (1 - w d X) * g (w d X) ∂μ d with hIdef
  set J : (ℝ → ℝ) → ℝ := fun g => A * g 0 + c * ∫ y in Ioi (0 : ℝ),
    (1 - Real.exp (-1 * y)) * Continuity_dens b y * g (Real.exp (-y)) with hJdef
  have hw : ∀ d X, w d X ∈ Icc (0 : ℝ) 1 := fun d X => Continuity_expNeg_mem (by positivity) X
  have hwm : ∀ d, Measurable (w d) := fun d => Continuity_expNeg_meas _
  have hbdd : ∀ g : ℝ → ℝ, Continuous g → ∃ C : ℝ, ∀ z ∈ Icc (0 : ℝ) 1, |g z| ≤ C := by
    intro g hg
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hg.continuousOn
    exact ⟨C, fun z hz => hC z hz⟩
  have hIint : ∀ d (g : ℝ → ℝ), Continuous g →
      Integrable (fun X => (1 - w d X) * g (w d X)) (μ d) := by
    intro d g hg
    have := hμ d
    obtain ⟨C, hC⟩ := hbdd g hg
    refine Continuity_integrable (μ d) (C := C)
      ((measurable_const.sub (hwm d)).mul (hg.measurable.comp (hwm d))) fun X => ?_
    have h1 := hw d X
    rw [abs_mul]
    have h2 : |1 - w d X| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    calc |1 - w d X| * |g (w d X)| ≤ 1 * C :=
          mul_le_mul h2 (hC _ h1) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have hdensint : IntegrableOn
      (fun y => (1 - Real.exp (-1 * y)) * Continuity_dens b y) (Ioi 0) :=
    (Continuity_levy b 1 hb zero_le_one).1
  have hJint : ∀ g : ℝ → ℝ, Continuous g → IntegrableOn (fun y =>
      (1 - Real.exp (-1 * y)) * Continuity_dens b y * g (Real.exp (-y))) (Ioi 0) := by
    intro g hg
    obtain ⟨C, hC⟩ := hbdd g hg
    refine Integrable.mul_bdd (c := C) hdensint ?_ ?_
    · exact (hg.measurable.comp (measurable_id.neg.exp)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : 0 < y) => ?_)
      exact hC _ ⟨Real.exp_nonneg _, Real.exp_le_one_iff.2 (by linarith)⟩
  have hnpos : ∀ᶠ d in atTop, 0 < (n d : ℝ) := by
    filter_upwards [hn.eventually_gt_atTop 0] with d hd
    exact_mod_cast hd
  -- moments
  have hmom : ∀ k : ℕ, Tendsto (fun d => I d (fun z => z ^ k)) atTop (𝓝 (J (fun z => z ^ k))) := by
    intro k
    have hGint : ∀ (d : ℕ) (t : ℝ), 0 ≤ t →
        Integrable (fun X => 1 - expNeg (t / n d) X) (μ d) := by
      intro d t ht
      have := hμ d
      refine Continuity_integrable (μ d) (C := 1)
        (measurable_const.sub (Continuity_expNeg_meas _)) fun X => ?_
      have h1 := Continuity_expNeg_mem (z := t / n d) (by positivity) X
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    have hpow : ∀ (d m : ℕ), m ≠ 0 → ∀ X, w d X ^ m = expNeg ((m : ℝ) / n d) X := by
      intro d m hm X
      rw [hwdef]
      simp only
      rw [Continuity_expNeg_pow _ _ hm, mul_one_div]
    rcases eq_or_ne k 0 with rfl | hk
    · have hJ0 : J (fun z => z ^ 0) = F 1 := by
        rw [hJdef]
        simp only [pow_zero, mul_one]
        exact hlevy 1 zero_le_one
      rw [hJ0]
      refine (hF0 1 one_pos).congr fun d => ?_
      rw [hIdef]
      simp only [pow_zero, mul_one]
      congr 1
    · have hJk : J (fun z => z ^ k) = F (k + 1) - F k := by
        have h1 := hlevy (k + 1) (by positivity)
        have h2 := hlevy k (by positivity)
        rw [← h1, ← h2, hJdef]
        simp only [zero_pow hk, mul_zero, zero_add]
        have e : ∫ y in Ioi (0 : ℝ),
              (1 - Real.exp (-1 * y)) * Continuity_dens b y * Real.exp (-y) ^ k
            = (∫ y in Ioi (0 : ℝ), (1 - Real.exp (-((k : ℝ) + 1) * y)) * Continuity_dens b y)
              - ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-(k : ℝ) * y)) * Continuity_dens b y := by
          rw [← integral_sub (Continuity_levy b _ hb (by positivity)).1
            (Continuity_levy b _ hb (by positivity)).1]
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
          have h3 : Real.exp (-y) ^ k = Real.exp (-(k : ℝ) * y) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          have h4 : Real.exp (-((k : ℝ) + 1) * y)
              = Real.exp (-(k : ℝ) * y) * Real.exp (-1 * y) := by
            rw [← Real.exp_add]; congr 1; ring
          try simp only
          rw [h3, h4]; ring
        rw [e]; ring
      rw [hJk]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk0 : (0 : ℝ) < (k : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hk
      refine ((hF0 _ hk1).sub (hF0 _ hk0)).congr fun d => ?_
      rw [hIdef]
      simp only
      rw [← mul_sub, ← integral_sub (hGint d _ hk1.le) (hGint d _ hk0.le)]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun X => ?_)
      have h1 := hpow d (k + 1) (Nat.succ_ne_zero k) X
      have h2 := hpow d k hk X
      rw [Nat.cast_add, Nat.cast_one] at h1
      simp only
      rw [← h1, ← h2]; ring
  -- linearity
  have hIadd : ∀ d (p q : ℝ → ℝ), Continuous p → Continuous q →
      I d (fun z => p z + q z) = I d p + I d q := by
    intro d p q hp hq
    rw [hIdef]
    simp only [mul_add]
    rw [integral_add (hIint d p hp) (hIint d q hq), mul_add]
  have hJadd : ∀ p q : ℝ → ℝ, Continuous p → Continuous q →
      J (fun z => p z + q z) = J p + J q := by
    intro p q hp hq
    rw [hJdef]
    simp only [mul_add]
    rw [integral_add (hJint p hp) (hJint q hq)]
    ring
  have hIsmul : ∀ d (m : ℝ) (p : ℝ → ℝ), I d (fun z => m * p z) = m * I d p := by
    intro d m p
    rw [hIdef]
    simp only [mul_left_comm _ m, integral_const_mul]
  have hJsmul : ∀ (m : ℝ) (p : ℝ → ℝ), J (fun z => m * p z) = m * J p := by
    intro m p
    rw [hJdef]
    simp only [mul_left_comm _ m, integral_const_mul]
    ring
  have hpoly : ∀ p : Polynomial ℝ,
      Tendsto (fun d => I d (fun z => p.eval z)) atTop (𝓝 (J (fun z => p.eval z))) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add]
      rw [hJadd _ _ p.continuous q.continuous]
      exact (hp.add hq).congr fun d => (hIadd d _ _ p.continuous q.continuous).symm
    | monomial k m =>
      simp only [Polynomial.eval_monomial]
      rw [hJsmul m (fun z => z ^ k)]
      exact ((hmom k).const_mul m).congr fun d => (hIsmul d m _).symm
  -- every continuous function
  have hcont : ∀ g : ℝ → ℝ, Continuous g → Tendsto (fun d => I d g) atTop (𝓝 (J g)) := by
    intro g hg
    rw [Metric.tendsto_nhds]
    intro η hη
    have hF1 : 0 ≤ F 1 := by
      rw [← hlevy 1 zero_le_one]
      refine add_nonneg hA (mul_nonneg hc (setIntegral_nonneg measurableSet_Ioi
        fun y (hy : 0 < y) => ?_))
      refine mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
        (Continuity_dens_nonneg b hy)
    set M := F 1 + 1 with hM
    have hM0 : 0 < M := by linarith
    set ε := η / (4 * M) with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn ε hε0
    have hIone : ∀ᶠ d in atTop, I d (fun _ => 1) ≤ M := by
      have h1 := hmom 0
      simp only [pow_zero] at h1
      have h2 : J (fun _ => 1) = F 1 := by
        rw [hJdef]
        simp only [mul_one]
        exact hlevy 1 zero_le_one
      rw [h2] at h1
      exact h1.eventually_le_const (by linarith)
    have hIclose : ∀ d, I d (fun _ => 1) ≤ M → |I d g - I d (fun z => p.eval z)| ≤ ε * M := by
      intro d hd
      have h1 : I d g - I d (fun z => p.eval z)
          = Real.sqrt (n d) * ∫ X, ((1 - w d X) * g (w d X) - (1 - w d X) * p.eval (w d X)) ∂μ d := by
        rw [hIdef]
        simp only
        rw [integral_sub (hIint d g hg) (hIint d _ p.continuous), mul_sub]
      have h2 : |∫ X, ((1 - w d X) * g (w d X) - (1 - w d X) * p.eval (w d X)) ∂μ d|
          ≤ ∫ X, ε * ((1 - w d X) * 1) ∂μ d := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((hIint d (fun _ => 1) continuous_const).const_mul ε)
          (Eventually.of_forall fun X => ?_)
        have h3 := hw d X
        have h4 : 0 ≤ 1 - w d X := by linarith [h3.2]
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg h4, mul_one, mul_comm ε]
        refine mul_le_mul_of_nonneg_left ?_ h4
        rw [abs_sub_comm]
        exact (hp _ h3).le
      rw [h1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine le_trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) ?_
      rw [integral_const_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hd hε0.le
    have hJclose : |J g - J (fun z => p.eval z)| ≤ ε * M := by
      have h1 : Tendsto (fun d => |I d g - I d (fun z => p.eval z)|) atTop
          (𝓝 |I 0 g - I 0 g|) → True := fun _ => trivial
      -- the same bound on the limit side
      have h0 : g 0 - p.eval 0 ≤ ε ∧ p.eval 0 - g 0 ≤ ε := by
        have := hp 0 ⟨le_rfl, zero_le_one⟩
        rw [abs_lt] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      have h0' : |g 0 - p.eval 0| ≤ ε := abs_le.2 ⟨by linarith [h0.2], h0.1⟩
      have h2 : |(∫ y in Ioi (0 : ℝ),
              (1 - Real.exp (-1 * y)) * Continuity_dens b y * g (Real.exp (-y)))
            - ∫ y in Ioi (0 : ℝ),
              (1 - Real.exp (-1 * y)) * Continuity_dens b y * p.eval (Real.exp (-y))|
          ≤ ε * ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-1 * y)) * Continuity_dens b y := by
        rw [← integral_sub (hJint g hg) (hJint _ p.continuous), ← integral_const_mul,
          ← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hdensint.const_mul ε)
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : 0 < y) => ?_))
        have h3 : 0 ≤ (1 - Real.exp (-1 * y)) * Continuity_dens b y :=
          mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
            (Continuity_dens_nonneg b hy)
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg h3, mul_comm ε]
        refine mul_le_mul_of_nonneg_left ?_ h3
        rw [abs_sub_comm]
        exact (hp _ ⟨Real.exp_nonneg _, Real.exp_le_one_iff.2 (by linarith)⟩).le
      have h4 : J g - J (fun z => p.eval z)
          = A * (g 0 - p.eval 0) + c * ((∫ y in Ioi (0 : ℝ),
              (1 - Real.exp (-1 * y)) * Continuity_dens b y * g (Real.exp (-y)))
            - ∫ y in Ioi (0 : ℝ),
              (1 - Real.exp (-1 * y)) * Continuity_dens b y * p.eval (Real.exp (-y))) := by
        rw [hJdef]; ring
      rw [h4]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hc]
      refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h0' hA)
        (mul_le_mul_of_nonneg_left h2 hc)) ?_
      have h5 : A * ε + c * (ε * ∫ y in Ioi (0 : ℝ),
          (1 - Real.exp (-1 * y)) * Continuity_dens b y) = ε * F 1 := by
        rw [← hlevy 1 zero_le_one]; ring
      rw [h5]
      exact mul_le_mul_of_nonneg_left (by linarith) hε0.le
    have hεM : ε * M = η / 4 := by rw [hε]; field_simp
    have hpη := (Metric.tendsto_nhds.1 (hpoly p)) (η / 4) (by positivity)
    filter_upwards [hIone, hpη] with d hd hd'
    have h1 := hIclose d hd
    rw [hεM] at h1 hJclose
    rw [Real.dist_eq] at hd' ⊢
    have h2 := abs_le.1 h1
    have h3 := abs_le.1 hJclose
    have h4 := abs_lt.1 hd'
    rw [abs_lt]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  -- the tail of the density
  have hfint : ∀ z : ℝ, 0 < z → IntegrableOn (Continuity_dens b) (Ioi z) := by
    intro z hz
    refine Integrable.mono' (g := fun y => y ^ (-(3 / 2) : ℝ))
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hz) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      unfold Continuity_dens
      exact (measurable_id.pow_const _).mul ((measurable_const.mul measurable_id).exp)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : z < y) => ?_)
      have hy0 : 0 < y := hz.trans hy
      rw [Real.norm_eq_abs, abs_of_nonneg (Continuity_dens_nonneg b hy0), Continuity_dens]
      refine mul_le_of_le_one_right (Real.rpow_nonneg hy0.le _) (Real.exp_le_one_iff.2 ?_)
      have := mul_nonneg hb hy0.le
      linarith [neg_mul b y]
  set T : ℝ → ℝ := fun z => ∫ y in Ioi z, Continuity_dens b y with hT
  have hlim : tailLimit lam a x = A + c * T x := by
    rw [tailLimit, hT, hAdef, hcdef, hbdef, hsdef, hudef]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [Continuity_dens]
    congr 2
    ring
  -- the two continuous functions
  have hsqueeze : ∀ x₁ x₂ : ℝ, 0 < x₁ → x₁ < x₂ →
      ∃ g : ℝ → ℝ, Continuous g ∧
        (∀ z, (1 - z) * g z ≤ 1) ∧ (∀ z ≤ 1, 0 ≤ (1 - z) * g z) ∧
        (∀ z ≤ Real.exp (-x₂), (1 - z) * g z = 1) ∧ (∀ z, Real.exp (-x₁) ≤ z → g z = 0) ∧
        g 0 = 1 ∧ A + c * T x₂ ≤ J g ∧ J g ≤ A + c * T x₁ := by
    intro x₁ x₂ h1 h12
    set q₁ := Real.exp (-x₁) with hq₁
    set q₂ := Real.exp (-x₂) with hq₂
    have hq21 : q₂ < q₁ := Real.exp_lt_exp.2 (by linarith)
    have hq11 : q₁ < 1 := by rw [hq₁]; exact Real.exp_lt_one_iff.2 (by linarith)
    have hq20 : 0 < q₂ := Real.exp_pos _
    set χ : ℝ → ℝ := fun z => max 0 (min 1 ((q₁ - z) / (q₁ - q₂))) with hχ
    set g : ℝ → ℝ := fun z => χ z / max (1 - z) (1 - q₁) with hg
    have hmax : ∀ z : ℝ, 0 < max (1 - z) (1 - q₁) := fun z =>
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hχ0 : ∀ z, 0 ≤ χ z := fun z => le_max_left _ _
    have hχ1 : ∀ z, χ z ≤ 1 := fun z => max_le zero_le_one (min_le_left _ _)
    have hχz : ∀ z, q₁ ≤ z → χ z = 0 := by
      intro z hz
      have : (q₁ - z) / (q₁ - q₂) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      exact max_eq_left (le_trans (min_le_right _ _) this)
    have hχo : ∀ z, z ≤ q₂ → χ z = 1 := by
      intro z hz
      have : 1 ≤ (q₁ - z) / (q₁ - q₂) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      simp only [hχ, min_eq_left this]
      exact max_eq_right zero_le_one
    have hprod : ∀ z, (1 - z) * g z = χ z := by
      intro z
      rcases lt_or_ge z q₁ with h | h
      · have h3 : max (1 - z) (1 - q₁) = 1 - z := max_eq_left (by linarith)
        have h4 : (1 - z) ≠ 0 := by
          have : z < 1 := h.trans hq11
          linarith
        rw [hg]
        simp only
        rw [h3]; field_simp
      · rw [hg]
        simp only [hχz z h, zero_div, mul_zero]
    have hgc : Continuous g := by
      rw [hg]
      refine Continuous.div ?_ (by fun_prop) fun z => (hmax z).ne'
      rw [hχ]; fun_prop
    have hg0 : g 0 = 1 := by
      have := hprod 0
      rw [sub_zero, one_mul] at this
      rw [this]
      have h3 : 1 ≤ (q₁ - 0) / (q₁ - q₂) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      simp only [hχ, min_eq_left h3]
      exact max_eq_right zero_le_one
    have hJg : J g = A + c * ∫ y in Ioi (0 : ℝ), χ (Real.exp (-y)) * Continuity_dens b y := by
      rw [hJdef]
      simp only [hg0, mul_one]
      congr 2
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      have h3 := hprod (Real.exp (-y))
      try simp only
      rw [show (-1 : ℝ) * y = -y by ring, ← h3]; ring
    have hχint : IntegrableOn (fun y => χ (Real.exp (-y)) * Continuity_dens b y) (Ioi 0) := by
      refine (hJint g hgc).congr_fun (fun y _ => ?_) measurableSet_Ioi
      have h3 := hprod (Real.exp (-y))
      try simp only
      rw [show (-1 : ℝ) * y = -y by ring, ← h3]; ring
    -- comparison with the two tails
    have hχnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun y => χ (Real.exp (-y)) * Continuity_dens b y :=
      (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : 0 < y) =>
        mul_nonneg (hχ0 _) (Continuity_dens_nonneg b hy))
    have h2 : 0 < x₂ := h1.trans h12
    have hlow : T x₂ ≤ ∫ y in Ioi (0 : ℝ), χ (Real.exp (-y)) * Continuity_dens b y := by
      have e : T x₂ = ∫ y in Ioi x₂, χ (Real.exp (-y)) * Continuity_dens b y := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : x₂ < y) => ?_
        have : χ (Real.exp (-y)) = 1 := hχo _ (Real.exp_le_exp.2 (by linarith))
        simp only [this, one_mul]
      rw [e]
      exact setIntegral_mono_set hχint hχnn
        (Eventually.of_forall fun y (hy : x₂ < y) => h2.trans hy)
    have hup : ∫ y in Ioi (0 : ℝ), χ (Real.exp (-y)) * Continuity_dens b y ≤ T x₁ := by
      have e : ∫ y in Ioi (0 : ℝ), χ (Real.exp (-y)) * Continuity_dens b y
          = ∫ y in Ioi x₁, χ (Real.exp (-y)) * Continuity_dens b y := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          (Ioi_subset_Ioi h1.le) fun y hy => ?_
        have hy1 : y ≤ x₁ := not_lt.1 hy.2
        have : χ (Real.exp (-y)) = 0 := hχz _ (Real.exp_le_exp.2 (by linarith))
        rw [this, zero_mul]
      rw [e]
      refine setIntegral_mono_on (hχint.mono_set (Ioi_subset_Ioi h1.le)) (hfint x₁ h1)
        measurableSet_Ioi fun y (hy : x₁ < y) => ?_
      exact mul_le_of_le_one_left (Continuity_dens_nonneg b (h1.trans hy)) (hχ1 _)
    refine ⟨g, hgc, fun z => ?_, fun z _ => ?_, fun z hz => ?_, fun z hz => ?_, hg0, ?_, ?_⟩
    · rw [hprod]; exact hχ1 z
    · rw [hprod]; exact hχ0 z
    · rw [hprod]; exact hχo z hz
    · rw [hg]; simp only [hχz z hz, zero_div]
    · rw [hJg]; gcongr
    · rw [hJg]; gcongr
  -- the tail as a set of `w`
  have hset : ∀ᶠ d in atTop, ∀ X : ℝ≥0∞,
      (ENNReal.ofReal (x * n d) ≤ X ↔ w d X ≤ Real.exp (-x)) := by
    filter_upwards [hnpos] with d hd X
    rw [hwdef]
    simp only [expNeg]
    split
    · rename_i h
      simp [h, Real.exp_nonneg]
    · rename_i h
      rw [Real.exp_le_exp, ENNReal.ofReal_le_iff_le_toReal h, neg_mul, neg_le_neg_iff,
        one_div, inv_mul_eq_div, le_div_iff₀ hd]
  -- the measure of the tail between the two
  have hmeas : ∀ d, MeasurableSet {X : ℝ≥0∞ | ENNReal.ofReal (x * n d) ≤ X} :=
    fun d => measurableSet_le measurable_const measurable_id
  have hind : ∀ d, (μ d).real {X | ENNReal.ofReal (x * n d) ≤ X}
      = ∫ X, {X : ℝ≥0∞ | ENNReal.ofReal (x * n d) ≤ X}.indicator (fun _ => (1 : ℝ)) X ∂μ d := by
    intro d
    rw [integral_indicator_const _ (hmeas d), smul_eq_mul, mul_one]
  -- continuity of the tail of the density
  set K := c * (x / 2) ^ (-(3 / 2) : ℝ) with hK
  have hK0 : 0 ≤ K := mul_nonneg hc (Real.rpow_nonneg (by linarith) _)
  have hTdiff : ∀ y₁ y₂ : ℝ, x / 2 ≤ y₁ → y₁ ≤ y₂ → c * T y₁ - c * T y₂ ≤ K * (y₂ - y₁) := by
    intro y₁ y₂ h1 h12
    have hy1 : 0 < y₁ := by linarith
    have h2 : T y₁ = (∫ y in Ioc y₁ y₂, Continuity_dens b y) + T y₂ := by
      rw [hT]
      simp only
      rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((hfint y₁ hy1).mono_set Ioc_subset_Ioi_self) (hfint y₂ (hy1.trans_le h12)),
        Ioc_union_Ioi_eq_Ioi h12]
    have h3 : ∫ y in Ioc y₁ y₂, Continuity_dens b y
        ≤ ∫ _ in Ioc y₁ y₂, (x / 2) ^ (-(3 / 2) : ℝ) := by
      refine setIntegral_mono_on ((hfint y₁ hy1).mono_set Ioc_subset_Ioi_self)
        (integrableOn_const (by simp)) measurableSet_Ioc fun y hy => ?_
      have hy0 : 0 < y := hy1.trans hy.1
      have h4 : Continuity_dens b y ≤ y ^ (-(3 / 2) : ℝ) := by
        refine mul_le_of_le_one_right (Real.rpow_nonneg hy0.le _) (Real.exp_le_one_iff.2 ?_)
        have := mul_nonneg hb hy0.le
        linarith [neg_mul b y]
      exact h4.trans (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hy.1])
        (by norm_num))
    rw [setIntegral_const, Real.volume_real_Ioc_of_le h12, smul_eq_mul] at h3
    rw [h2, hK]
    have := mul_le_mul_of_nonneg_left h3 hc
    nlinarith [this]
  -- conclusion
  rw [hlim, Metric.tendsto_nhds]
  intro η hη
  set δ := min (x / 2) (η / (2 * (K + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδx : δ ≤ x / 2 := min_le_left _ _
  have hKδ : K * δ ≤ η / 2 := by
    have h1 : δ ≤ η / (2 * (K + 1)) := min_le_right _ _
    have h2 : (K + 1) * (η / (2 * (K + 1))) = η / 2 := by field_simp
    calc K * δ ≤ (K + 1) * (η / (2 * (K + 1))) :=
          mul_le_mul (by linarith) h1 hδ0.le (by positivity)
      _ = η / 2 := h2
  obtain ⟨gm, hgm, hm1, hm0, _, hmz, _, hmJ, _⟩ := hsqueeze x (x + δ) hx (by linarith)
  obtain ⟨gp, hgp, hp1, hp0, hpo, _, _, _, hpJ⟩ := hsqueeze (x - δ) x (by linarith) (by linarith)
  have hlo := (Metric.tendsto_nhds.1 (hcont gm hgm)) (η / 2) (by positivity)
  have hhi := (Metric.tendsto_nhds.1 (hcont gp hgp)) (η / 2) (by positivity)
  filter_upwards [hlo, hhi, hset] with d h1 h2 h3
  have := hμ d
  have hindint : Integrable ({X : ℝ≥0∞ | ENNReal.ofReal (x * n d) ≤ X}.indicator
      (fun _ => (1 : ℝ))) (μ d) := (integrable_const 1).indicator (hmeas d)
  have hle1 : I d gm ≤ Real.sqrt (n d) * (μ d).real {X | ENNReal.ofReal (x * n d) ≤ X} := by
    rw [hind, hIdef]
    refine mul_le_mul_of_nonneg_left (integral_mono (hIint d gm hgm) hindint fun X => ?_)
      (Real.sqrt_nonneg _)
    by_cases hX : ENNReal.ofReal (x * n d) ≤ X
    · rw [indicator_of_mem (show X ∈ {X : ℝ≥0∞ | ENNReal.ofReal (x * n d) ≤ X} from hX)]
      exact hm1 _
    · rw [indicator_of_notMem (show X ∉ {X : ℝ≥0∞ | ENNReal.ofReal (x * n d) ≤ X} from hX)]
      have h4 : Real.exp (-x) < w d X := not_le.1 fun h => hX ((h3 X).2 h)
      simp only [hmz _ h4.le, mul_zero, le_refl]
  have hle2 : Real.sqrt (n d) * (μ d).real {X | ENNReal.ofReal (x * n d) ≤ X} ≤ I d gp := by
    rw [hind, hIdef]
    refine mul_le_mul_of_nonneg_left (integral_mono hindint (hIint d gp hgp) fun X => ?_)
      (Real.sqrt_nonneg _)
    by_cases hX : ENNReal.ofReal (x * n d) ≤ X
    · rw [indicator_of_mem (show X ∈ {X : ℝ≥0∞ | ENNReal.ofReal (x * n d) ≤ X} from hX)]
      exact (hpo _ ((h3 X).1 hX)).ge
    · rw [indicator_of_notMem (show X ∉ {X : ℝ≥0∞ | ENNReal.ofReal (x * n d) ≤ X} from hX)]
      exact hp0 _ (hw d X).2
  have h5 := hTdiff x (x + δ) (by linarith) (by linarith)
  have h6 := hTdiff (x - δ) x (by linarith) (by linarith)
  rw [add_sub_cancel_left] at h5
  rw [sub_sub_cancel] at h6
  rw [Real.dist_eq] at h1 h2 ⊢
  have h7 := abs_lt.1 h1
  have h8 := abs_lt.1 h2
  rw [abs_lt]
  constructor <;> linarith [h7.1, h8.2]

end ArwLongrange.Continuity
