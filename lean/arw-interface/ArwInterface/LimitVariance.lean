/-
The limit process at a fixed point `x` of `[0,1]` is square integrable, centred, and has variance
`3 x² (1 - x)²`.

The limit is `2 (U - V)`, where `U = G x - x G 1` comes from the first Brownian motion and
`V = J x - x J 1` with `J y = ∫_0^y B` the integral of the Brownian bridge built from the second
one. The second moment of `U` follows from the covariance `min s t` of Brownian motion. The
moments of `V` and the vanishing of the mixed moment follow from Fubini's theorem on
`[0,1] × Ω`, which applies because all the variables involved are bounded in `L²`.
-/
import ArwInterface.Limit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal unitInterval

namespace ArwInterface

/-! ### General facts -/

/-- A function on a product of finite measure spaces is integrable if almost every section is
integrable with a uniformly bounded integral of the absolute value. -/
private lemma integrable_prod_of_bound {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {ν : Measure T} [IsFiniteMeasure ν] {P : Measure Ω} [IsFiniteMeasure P]
    {f : T × Ω → ℝ} (hf : AEStronglyMeasurable f (ν.prod P)) (C : ℝ)
    (h : ∀ᵐ t ∂ν, Integrable (fun ω => f (t, ω)) P ∧ ∫ ω, |f (t, ω)| ∂P ≤ C) :
    Integrable f (ν.prod P) := by
  rw [integrable_prod_iff hf]
  refine ⟨h.mono fun t ht => ht.1,
    Integrable.mono' (integrable_const C) hf.norm.integral_prod_right' ?_⟩
  filter_upwards [h] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [Real.norm_eq_abs] using ht.2

/-- The elementary bound `|a b| ≤ (a² + b²) / 2`, integrated. -/
private lemma integral_abs_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, |X ω * Y ω| ∂P ≤ (∫ ω, X ω * X ω ∂P + ∫ ω, Y ω * Y ω ∂P) / 2 := by
  have iXY : Integrable (fun ω => X ω * Y ω) P := hX.integrable_mul hY
  have iXX : Integrable (fun ω => X ω * X ω) P := hX.integrable_mul hX
  have iYY : Integrable (fun ω => Y ω * Y ω) P := hY.integrable_mul hY
  rw [← integral_add iXX iYY, ← integral_div]
  refine integral_mono iXY.abs ((iXX.add iYY).div_const 2) fun ω => ?_
  show |X ω * Y ω| ≤ (X ω * X ω + Y ω * Y ω) / 2
  rw [abs_mul]
  nlinarith [sq_nonneg (|X ω| - |Y ω|), abs_mul_abs_self (X ω), abs_mul_abs_self (Y ω)]

/-- Linearity of the expectation of a product with a combination `A - c B`. -/
private lemma integral_mul_pin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z A B : Ω → ℝ} {c : ℝ} (hA : Integrable (fun ω => Z ω * A ω) P)
    (hB : Integrable (fun ω => Z ω * B ω) P) :
    ∫ ω, Z ω * (A ω - c * B ω) ∂P = ∫ ω, Z ω * A ω ∂P - c * ∫ ω, Z ω * B ω ∂P := by
  rw [← integral_const_mul, ← integral_sub hA (hB.const_mul c)]
  congr 1
  funext ω
  ring

/-- The second moment of `2 (X - Y)` when `X` and `Y` are orthogonal in `L²`. -/
private lemma integral_sq_two_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hXY : ∫ ω, X ω * Y ω ∂P = 0) :
    ∫ ω, (2 * (X ω - Y ω)) ^ 2 ∂P = 4 * (∫ ω, X ω * X ω ∂P + ∫ ω, Y ω * Y ω ∂P) := by
  have iXX : Integrable (fun ω => X ω * X ω) P := hX.integrable_mul hX
  have iYY : Integrable (fun ω => Y ω * Y ω) P := hY.integrable_mul hY
  have iXY : Integrable (fun ω => X ω * Y ω) P := hX.integrable_mul hY
  have e : ∀ ω, (2 * (X ω - Y ω)) ^ 2 =
      4 * (X ω * X ω) - 8 * (X ω * Y ω) + 4 * (Y ω * Y ω) := fun ω => by ring
  simp only [e]
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul, hXY]
  · ring
  all_goals first
    | exact (iXX.const_mul 4).sub (iXY.const_mul 8)
    | exact iYY.const_mul 4
    | exact iXX.const_mul 4
    | exact iXY.const_mul 8

/-- The integral of a quadratic polynomial. -/
private lemma integral_quad (a b c₀ c₁ c₂ : ℝ) :
    ∫ s in a..b, (c₀ + c₁ * s + c₂ * s ^ 2) =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 := by
  have h1 : IntervalIntegrable (fun s : ℝ => c₀ + c₁ * s) volume a b :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun s : ℝ => c₂ * s ^ 2) volume a b :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable a b
  have h3 : IntervalIntegrable (fun s : ℝ => c₁ * s) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_add
    (continuous_const.intervalIntegrable a b) h3, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring

/-- `∫_0^x (min s t - s t) ds` in closed form. -/
private lemma integral_min_sub {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    ∫ s in (0 : ℝ)..x, (min s t - s * t) =
      min t x ^ 2 / 2 + t * (x - min t x) - t * x ^ 2 / 2 := by
  have hc : Continuous fun s : ℝ => min s t - s * t :=
    (continuous_id.min continuous_const).sub (continuous_id.mul continuous_const)
  rcases le_total t x with h | h
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
      (hc.intervalIntegrable t x),
      intervalIntegral.integral_congr (a := 0) (b := t)
        (g := fun s => 0 + (1 - t) * s + 0 * s ^ 2) ?_,
      intervalIntegral.integral_congr (a := t) (b := x)
        (g := fun s => t + -t * s + 0 * s ^ 2) ?_,
      integral_quad, integral_quad, min_eq_left h]
    · ring
    all_goals
      intro s hs
      first
      | rw [Set.uIcc_of_le ht] at hs; simp only [min_eq_left hs.2]; ring
      | rw [Set.uIcc_of_le h] at hs; simp only [min_eq_right hs.1]; ring
  · rw [intervalIntegral.integral_congr (a := 0) (b := x)
        (g := fun s => 0 + (1 - t) * s + 0 * s ^ 2) ?_, integral_quad, min_eq_right h]
    · ring
    · intro s hs
      rw [Set.uIcc_of_le hx] at hs
      simp only [min_eq_left (hs.2.trans h)]
      ring

/-! ### Brownian motion -/

private lemma brown_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (s : ℝ≥0) : MemLp (W s) 2 P :=
  (hW.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval s).memLp_two

/-- The second moments of Brownian motion: `E W(s) W(t) = min s t`. -/
private lemma brown_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (s t : ℝ≥0) :
    ∫ ω, W s ω * W t ω ∂P = min (s : ℝ) t := by
  have h := hW.toIsPreBrownianReal.covariance_eval s t
  rw [covariance_eq_sub (brown_memLp hW s) (brown_memLp hW t)] at h
  simp only [hW.toIsPreBrownianReal.integral_eval, mul_zero, sub_zero, NNReal.coe_min] at h
  exact h

/-! ### The bridge -/

private lemma bridge_continuous (D : Driver) (ω : D.Ω) : Continuous fun t => D.bridge t ω := by
  unfold Driver.bridge
  exact ((D.continuous₂ ω).comp continuous_real_toNNReal).sub
    (continuous_id.mul continuous_const)

private lemma bridge_measurable (D : Driver) (t : ℝ) : Measurable (D.bridge t) := by
  unfold Driver.bridge
  exact (D.measurable₂ _).sub (measurable_const.mul (D.measurable₂ 1))

private lemma bridge_uncurry (D : Driver) : Measurable (Function.uncurry D.bridge) :=
  measurable_uncurry_of_continuous_of_measurable (bridge_continuous D) (bridge_measurable D)

private lemma bridge_memLp (D : Driver) (t : ℝ) : MemLp (D.bridge t) 2 D.P :=
  (brown_memLp D.brownian₂ _).sub ((brown_memLp D.brownian₂ 1).const_mul t)

private lemma bridge_mean (D : Driver) (t : ℝ) : ∫ ω, D.bridge t ω ∂D.P = 0 := by
  unfold Driver.bridge
  rw [integral_sub, integral_const_mul]
  · simp only [D.brownian₂.toIsPreBrownianReal.integral_eval]
    ring
  · exact (brown_memLp D.brownian₂ _).integrable one_le_two
  · exact ((brown_memLp D.brownian₂ 1).integrable one_le_two).const_mul t

/-- The covariance of the Brownian bridge: `E B(s) B(t) = min s t - s t` on `[0,1]`. -/
private lemma bridge_cov (D : Driver) {s t : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) : ∫ ω, D.bridge s ω * D.bridge t ω ∂D.P = min s t - s * t := by
  have hi : ∀ u v : ℝ≥0, Integrable (fun ω => D.W₂ u ω * D.W₂ v ω) D.P :=
    fun u v => (brown_memLp D.brownian₂ u).integrable_mul (brown_memLp D.brownian₂ v)
  have e : ∀ ω, D.bridge s ω * D.bridge t ω =
      (D.W₂ s.toNNReal ω * D.W₂ t.toNNReal ω - t * (D.W₂ s.toNNReal ω * D.W₂ 1 ω)) -
      (s * (D.W₂ 1 ω * D.W₂ t.toNNReal ω) - s * t * (D.W₂ 1 ω * D.W₂ 1 ω)) := fun ω => by
    unfold Driver.bridge
    ring
  simp only [e]
  rw [integral_sub, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_const_mul, brown_mul D.brownian₂, brown_mul D.brownian₂, brown_mul D.brownian₂,
    brown_mul D.brownian₂]
  · simp only [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht, NNReal.coe_one, min_eq_left hs1,
      min_eq_right ht1, min_self]
    ring
  all_goals first
    | exact hi _ _
    | exact (hi _ _).const_mul _
    | exact (hi _ _).sub ((hi _ _).const_mul _)
    | exact ((hi _ _).const_mul _).sub ((hi _ _).const_mul _)

/-- Fubini's theorem for the integral of the bridge: for a square integrable `Z` and
`0 ≤ y ≤ 1`, `E [Z ∫_0^y B] = ∫_0^y E [B(t) Z] dt`, and the left side is integrable. -/
private lemma fubini_bridge (D : Driver) {Z : D.Ω → ℝ} (hZ : MemLp Z 2 D.P) {y : ℝ}
    (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    Integrable (fun ω => Z ω * ∫ t in (0 : ℝ)..y, D.bridge t ω) D.P ∧
      ∫ ω, Z ω * (∫ t in (0 : ℝ)..y, D.bridge t ω) ∂D.P =
        ∫ t in (0 : ℝ)..y, ∫ ω, D.bridge t ω * Z ω ∂D.P := by
  have hint : Integrable (Function.uncurry fun t ω => D.bridge t ω * Z ω)
      ((volume.restrict (Set.Ioc 0 y)).prod D.P) := by
    refine integrable_prod_of_bound ?_ ((1 + ∫ ω, Z ω * Z ω ∂D.P) / 2) ?_
    · exact (bridge_uncurry D).aestronglyMeasurable.mul
        (hZ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      refine ⟨(bridge_memLp D t).integrable_mul hZ,
        (integral_abs_mul_le (bridge_memLp D t) hZ).trans ?_⟩
      rw [bridge_cov D ht.1.le (ht.2.trans hy1) ht.1.le (ht.2.trans hy1), min_self]
      nlinarith [mul_self_nonneg t, ht.2, hy1]
  have e : ∀ ω, Z ω * ∫ t in (0 : ℝ)..y, D.bridge t ω =
      ∫ t in (0 : ℝ)..y, D.bridge t ω * Z ω :=
    fun ω => by rw [intervalIntegral.integral_mul_const, mul_comm]
  simp only [e]
  refine ⟨?_, (intervalIntegral_integral_swap (by rwa [Set.uIoc_of_le hy])).symm⟩
  simp only [intervalIntegral.integral_of_le hy]
  exact hint.integral_prod_right

/-- The integral of the bridge over `[0,y]`, `y ≤ 1`, is square integrable. -/
private lemma memLp_bridge_integral (D : Driver) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    MemLp (fun ω => ∫ t in (0 : ℝ)..y, D.bridge t ω) 2 D.P := by
  have h1 := (fubini_bridge D (memLp_const (1 : ℝ)) hy hy1).1
  simp only [one_mul] at h1
  rw [memLp_two_iff_integrable_sq h1.aestronglyMeasurable]
  have hint : Integrable (fun p : (ℝ × ℝ) × D.Ω => D.bridge p.1.1 p.2 * D.bridge p.1.2 p.2)
      (((volume.restrict (Set.Ioc (0 : ℝ) y)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) y))).prod D.P) := by
    refine integrable_prod_of_bound ?_ 1 ?_
    · exact (((bridge_uncurry D).comp (measurable_fst.fst.prodMk measurable_snd)).mul
        ((bridge_uncurry D).comp (measurable_fst.snd.prodMk measurable_snd))).aestronglyMeasurable
    · have hm : ∀ᵐ p ∂((volume.restrict (Set.Ioc (0 : ℝ) y)).prod
          (volume.restrict (Set.Ioc (0 : ℝ) y))), p ∈ Set.Ioc (0 : ℝ) y ×ˢ Set.Ioc 0 y := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hm] with p hp
      obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hp
      refine ⟨(bridge_memLp D p.1).integrable_mul (bridge_memLp D p.2),
        (integral_abs_mul_le (bridge_memLp D p.1) (bridge_memLp D p.2)).trans ?_⟩
      rw [bridge_cov D a0.le (a1.trans hy1) a0.le (a1.trans hy1),
        bridge_cov D b0.le (b1.trans hy1) b0.le (b1.trans hy1), min_self, min_self]
      nlinarith [mul_self_nonneg p.1, mul_self_nonneg p.2]
  refine hint.integral_prod_right.congr (ae_of_all _ fun ω => ?_)
  simp only [intervalIntegral.integral_of_le hy, sq]
  exact integral_prod_mul (fun s => D.bridge s ω) (fun t => D.bridge t ω)

/-- The covariance of `B(t)` with `J x - x J 1`. -/
private noncomputable def kern (x t : ℝ) : ℝ :=
  min t x ^ 2 / 2 + t * (x - min t x) - t * x ^ 2 / 2 - x * (t - t ^ 2) / 2

private lemma bridge_mul_V (D : Driver) {t x : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x)
    (hx1 : x ≤ 1) :
    ∫ ω, D.bridge t ω * ((∫ s in (0 : ℝ)..x, D.bridge s ω) - x * ∫ s in (0 : ℝ)..1,
      D.bridge s ω) ∂D.P = kern x t := by
  obtain ⟨i1, e1⟩ := fubini_bridge D (bridge_memLp D t) hx hx1
  obtain ⟨i2, e2⟩ := fubini_bridge D (bridge_memLp D t) zero_le_one le_rfl
  rw [integral_mul_pin i1 i2, e1, e2,
    intervalIntegral.integral_congr (a := 0) (b := x) (g := fun s => min s t - s * t) ?_,
    intervalIntegral.integral_congr (a := 0) (b := 1) (g := fun s => min s t - s * t) ?_,
    integral_min_sub ht hx, integral_min_sub ht zero_le_one, min_eq_left ht1, kern]
  · ring
  all_goals
    intro s hs
    first
    | rw [Set.uIcc_of_le hx] at hs; exact bridge_cov D hs.1 (hs.2.trans hx1) ht ht1
    | rw [Set.uIcc_of_le zero_le_one] at hs; exact bridge_cov D hs.1 hs.2 ht ht1

/-- The second moment of `J x - x J 1` is `x² (1 - x)² / 12`. -/
private lemma V_sq (D : Driver) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ ω, ((∫ s in (0 : ℝ)..x, D.bridge s ω) - x * ∫ s in (0 : ℝ)..1, D.bridge s ω) *
      ((∫ s in (0 : ℝ)..x, D.bridge s ω) - x * ∫ s in (0 : ℝ)..1, D.bridge s ω) ∂D.P =
      x ^ 2 * (1 - x) ^ 2 / 12 := by
  have hV : MemLp (fun ω => (∫ s in (0 : ℝ)..x, D.bridge s ω) -
      x * ∫ s in (0 : ℝ)..1, D.bridge s ω) 2 D.P :=
    (memLp_bridge_integral D hx hx1).sub
      ((memLp_bridge_integral D zero_le_one le_rfl).const_mul x)
  obtain ⟨i1, e1⟩ := fubini_bridge D hV hx hx1
  obtain ⟨i2, e2⟩ := fubini_bridge D hV zero_le_one le_rfl
  have hm : Continuous fun t : ℝ => min t x := continuous_id.min continuous_const
  have hk : Continuous (kern x) := by unfold kern; fun_prop
  rw [integral_mul_pin i1 i2, e1, e2,
    intervalIntegral.integral_congr (a := 0) (b := x) (g := kern x) ?_,
    intervalIntegral.integral_congr (a := 0) (b := 1) (g := kern x) ?_,
    ← intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable 0 x)
      (hk.intervalIntegrable x 1),
    intervalIntegral.integral_congr (a := 0) (b := x)
      (g := fun t => 0 + (1 - x) * x / 2 * t + -(1 - x) / 2 * t ^ 2) ?_,
    intervalIntegral.integral_congr (a := x) (b := 1)
      (g := fun t => x ^ 2 / 2 + -(x ^ 2 + x) / 2 * t + x / 2 * t ^ 2) ?_,
    integral_quad, integral_quad]
  · ring
  all_goals
    intro t ht
    first
    | rw [Set.uIcc_of_le hx] at ht; exact bridge_mul_V D ht.1 (ht.2.trans hx1) hx hx1
    | rw [Set.uIcc_of_le zero_le_one] at ht; exact bridge_mul_V D ht.1 ht.2 hx hx1
    | rw [Set.uIcc_of_le hx] at ht; simp only [kern, min_eq_left ht.2]; ring
    | rw [Set.uIcc_of_le hx1] at ht; simp only [kern, min_eq_right ht.1]; ring

/-! ### The time-changed Brownian motion -/

private lemma clock_coe (x : I) : (clock x : ℝ) = (x : ℝ) ^ 2 / 2 - (x : ℝ) ^ 3 / 3 := by
  have h0 : (0 : ℝ) ≤ x := x.2.1
  have h1 : (x : ℝ) ≤ 1 := x.2.2
  rw [clock, Real.coe_toNNReal]
  nlinarith [mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]

private lemma clock_le (x : I) : (clock x : ℝ) ≤ clock 1 := by
  have h0 : (0 : ℝ) ≤ x := x.2.1
  have h1 : (x : ℝ) ≤ 1 := x.2.2
  rw [clock_coe, clock_coe]
  simp only [Set.Icc.coe_one, one_pow]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)) h0]

/-- The second moment of `G x - x G 1` is `(2/3) x² (1 - x)²`. -/
private lemma U_sq (D : Driver) (x : I) :
    ∫ ω, (D.W₁ (clock x) ω - x * D.W₁ (clock 1) ω) *
      (D.W₁ (clock x) ω - x * D.W₁ (clock 1) ω) ∂D.P = 2 / 3 * (x : ℝ) ^ 2 * (1 - x) ^ 2 := by
  have hi : ∀ u v : ℝ≥0, Integrable (fun ω => D.W₁ u ω * D.W₁ v ω) D.P :=
    fun u v => (brown_memLp D.brownian₁ u).integrable_mul (brown_memLp D.brownian₁ v)
  have e : ∀ ω, (D.W₁ (clock x) ω - x * D.W₁ (clock 1) ω) *
      (D.W₁ (clock x) ω - x * D.W₁ (clock 1) ω) =
      D.W₁ (clock x) ω * D.W₁ (clock x) ω - 2 * x * (D.W₁ (clock x) ω * D.W₁ (clock 1) ω) +
        (x : ℝ) ^ 2 * (D.W₁ (clock 1) ω * D.W₁ (clock 1) ω) := fun ω => by ring
  simp only [e]
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul,
    brown_mul D.brownian₁, brown_mul D.brownian₁, brown_mul D.brownian₁, min_self, min_self,
    min_eq_left (clock_le x), clock_coe, clock_coe]
  · simp only [Set.Icc.coe_one]
    ring
  all_goals first
    | exact hi _ _
    | exact (hi _ _).const_mul _
    | exact (hi _ _).sub ((hi _ _).const_mul _)

/-- The part of the limit driven by the first motion is independent of the bridge. -/
private lemma indep_mean (D : Driver) (x : I) (t : ℝ) :
    ∫ ω, D.bridge t ω * (D.W₁ (clock x) ω - x * D.W₁ (clock 1) ω) ∂D.P = 0 := by
  have hφ : Measurable fun w : ℝ≥0 → ℝ => w t.toNNReal - t * w 1 :=
    (measurable_pi_apply _).sub (measurable_const.mul (measurable_pi_apply _))
  have hψ : Measurable fun w : ℝ≥0 → ℝ => w (clock x) - (x : ℝ) * w (clock 1) :=
    (measurable_pi_apply _).sub (measurable_const.mul (measurable_pi_apply _))
  have hU : Measurable fun ω => D.W₁ (clock x) ω - x * D.W₁ (clock 1) ω :=
    (D.measurable₁ _).sub (measurable_const.mul (D.measurable₁ _))
  have h := (D.indep.symm.comp hφ hψ).integral_fun_mul_eq_mul_integral
    (bridge_measurable D t).aestronglyMeasurable hU.aestronglyMeasurable
  exact h.trans (mul_eq_zero_of_left (bridge_mean D t) _)

/-- The limit at `x` is centred with variance `3 x² (1 - x)²`. -/
theorem LimitVariance_holds : LimitVariance := by
  intro D x
  have hx0 : (0 : ℝ) ≤ x := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  have hF1 := memLp_bridge_integral D zero_le_one le_rfl
  have hU : MemLp (fun ω => D.W₁ (clock x) ω - x * D.W₁ (clock 1) ω) 2 D.P :=
    (brown_memLp D.brownian₁ _).sub ((brown_memLp D.brownian₁ _).const_mul _)
  have hV : MemLp (fun ω => (∫ t in (0 : ℝ)..x, D.bridge t ω) -
      x * ∫ t in (0 : ℝ)..1, D.bridge t ω) 2 D.P :=
    (memLp_bridge_integral D hx0 hx1).sub (hF1.const_mul _)
  have hlim : ∀ ω, D.limit ω x = 2 * ((D.W₁ (clock x) ω - x * D.W₁ (clock 1) ω) -
      ((∫ t in (0 : ℝ)..x, D.bridge t ω) - x * ∫ t in (0 : ℝ)..1, D.bridge t ω)) := by
    intro ω
    simp only [Driver.limit, pinEnd, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
      smul_eq_mul, Set.Icc.coe_one]
    ring
  have hL : MemLp (fun ω => D.limit ω x) 2 D.P := by
    simp only [hlim]
    exact (hU.sub hV).const_mul 2
  have hFmean : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ∫ ω, (∫ t in (0 : ℝ)..y, D.bridge t ω) ∂D.P = 0 := by
    intro y h0 h1
    have h := (fubini_bridge D (memLp_const (1 : ℝ)) h0 h1).2
    simp only [one_mul, mul_one, bridge_mean, intervalIntegral.integral_zero] at h
    exact h
  have hUmean : ∫ ω, (D.W₁ (clock x) ω - x * D.W₁ (clock 1) ω) ∂D.P = 0 := by
    rw [integral_sub, integral_const_mul]
    · simp only [D.brownian₁.toIsPreBrownianReal.integral_eval]
      ring
    · exact (brown_memLp D.brownian₁ _).integrable one_le_two
    · exact ((brown_memLp D.brownian₁ _).integrable one_le_two).const_mul _
  have hVmean : ∫ ω, ((∫ t in (0 : ℝ)..x, D.bridge t ω) -
      x * ∫ t in (0 : ℝ)..1, D.bridge t ω) ∂D.P = 0 := by
    rw [integral_sub, integral_const_mul, hFmean x hx0 hx1, hFmean 1 zero_le_one le_rfl]
    · ring
    · exact (memLp_bridge_integral D hx0 hx1).integrable one_le_two
    · exact (hF1.integrable one_le_two).const_mul _
  have hUV : ∫ ω, (D.W₁ (clock x) ω - x * D.W₁ (clock 1) ω) *
      ((∫ t in (0 : ℝ)..x, D.bridge t ω) - x * ∫ t in (0 : ℝ)..1, D.bridge t ω) ∂D.P = 0 := by
    obtain ⟨i1, e1⟩ := fubini_bridge D hU hx0 hx1
    obtain ⟨i2, e2⟩ := fubini_bridge D hU zero_le_one le_rfl
    rw [integral_mul_pin i1 i2, e1, e2]
    simp [indep_mean D x]
  have hmean : ∫ ω, D.limit ω x ∂D.P = 0 := by
    simp only [hlim]
    rw [integral_const_mul, integral_sub (hU.integrable one_le_two) (hV.integrable one_le_two),
      hUmean, hVmean]
    ring
  refine ⟨hL, hmean, ?_⟩
  rw [variance_of_integral_eq_zero hL.aestronglyMeasurable.aemeasurable hmean]
  simp only [hlim]
  rw [integral_sq_two_sub hU hV hUV, U_sq, V_sq D hx0 hx1]
  ring

end ArwInterface
