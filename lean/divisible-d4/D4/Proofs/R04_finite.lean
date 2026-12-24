-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
import D4.Pieces.Removal
import D4.Pieces.Scales
import D4.Pieces.Heat

/-!
R04 (eq:J, l.1340-1387).  `J_∞` is positive by monotonicity and `J(1) > 0`.  If
`J` were unbounded: on a coupling solve (eq:cutpde) for every `b`, restrict `D_1`
to the points of the unit cube of bounded potential, and integrate the mild
equation over that measure.  The time integral of the heat kernel is at most the
potential kernel times a Gaussian, so (eq:meanrate) summed over the cubes bounds
the integral of `v_b` uniformly in `b`.  On `{v_b ≤ M}` the density of the source
is at least `e^{-2M} J(b - M)`.
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The time integral of the heat kernel -/

private theorem R04_kernel_eq {r : ℝ} (hr : 0 < r) (x y : E4) :
    heatKernelBM 4 r x y = 4 / Real.pi ^ 2 * ((r ^ 2)⁻¹ * Real.exp (-(2 * ‖x - y‖ ^ 2 / r))) := by
  have hπ := Real.pi_pos
  unfold heatKernelBM
  have e1 : 4 * Real.pi * r / (2 * ((4 : ℕ) : ℝ)) = Real.pi * r / 2 := by
    push_cast
    ring
  have e2 : (-((4 : ℕ) : ℝ) / 2) = -((2 : ℕ) : ℝ) := by norm_num
  have e3 : -((4 : ℕ) : ℝ) * ‖x - y‖ ^ 2 / (2 * r) = -(2 * ‖x - y‖ ^ 2 / r) := by
    push_cast
    field_simp
    ring
  rw [e1, e2, e3, Real.rpow_neg (by positivity), Real.rpow_natCast]
  field_simp
  ring

private theorem R04_time {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((s ^ 2)⁻¹ * Real.exp (-(a / s)))
      = ENNReal.ofReal (Real.exp (-a) / a) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => expNegInvGlue (s / a) / a := ⟨_, rfl⟩
  have hgs : ∀ s, 0 < s → g s = Real.exp (-(a / s)) / a := by
    intro s hs
    simp only [hg, expNegInvGlue]
    rw [ite_eq_right (not_le.2 (div_pos hs ha)), inv_div]
  have hcont : Continuous g := by
    have h0 : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous
    rw [hg]
    exact (h0.comp (continuous_id.div_const a)).div_const a
  have hder : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g ((s ^ 2)⁻¹ * Real.exp (-(a / s))) s := by
    intro s hs
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-(a * u⁻¹)) / a)
        ((s ^ 2)⁻¹ * Real.exp (-(a / s))) s := by
      have h2 : HasDerivAt (fun u : ℝ => -(a * u⁻¹)) (-(a * -(s ^ 2)⁻¹)) s :=
        ((hasDerivAt_inv hs.1.ne').const_mul a).neg
      refine (h2.exp.div_const a).congr_deriv ?_
      rw [div_eq_iff ha.ne', div_eq_mul_inv a s]
      ring
    refine h1.congr_of_eventuallyEq ((eventually_gt_nhds hs.1).mono fun u hu => ?_)
    rw [hgs u hu, div_eq_mul_inv a u]
  have hint : IntegrableOn (fun s : ℝ => (s ^ 2)⁻¹ * Real.exp (-(a / s))) (Set.Ioc 0 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont.continuousOn hder
      (fun s _ => by positivity)
  have hFTC : ∫ s in (0 : ℝ)..1, (s ^ 2)⁻¹ * Real.exp (-(a / s)) = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont.continuousOn hder
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hint)
  have hg0 : g 0 = 0 := by simp [hg, expNegInvGlue.zero]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Set.Ioo_subset_Ioc_self)
      (Eventually.of_forall fun s => by positivity), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, hFTC, hg0, sub_zero, hgs 1 one_pos, div_one]

private theorem R04_heat (x y : E4) :
    ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (heatKernelBM 4 s x y)
      ≤ ENNReal.ofReal (2 / Real.pi ^ 2 * Real.exp (-(2 * ‖x - y‖ ^ 2)))
        * (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ := by
  have hπ := Real.pi_pos
  by_cases h : x = y
  · have h0 : (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ = ∞ := by
      rw [h, sub_self, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, ENNReal.inv_zero]
    rw [h0, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hr : 0 < ‖x - y‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 h)) 2
  have e : Set.EqOn (fun s => ENNReal.ofReal (heatKernelBM 4 s x y))
      (fun s => ENNReal.ofReal (4 / Real.pi ^ 2)
        * ENNReal.ofReal ((s ^ 2)⁻¹ * Real.exp (-(2 * ‖x - y‖ ^ 2 / s)))) (Set.Ioo 0 1) := by
    intro s hs
    simp only
    rw [R04_kernel_eq hs.1, ENNReal.ofReal_mul (by positivity)]
  rw [setLIntegral_congr_fun measurableSet_Ioo e, lintegral_const_mul _ (by fun_prop),
    R04_time (by positivity), ← ENNReal.ofReal_inv_of_pos hr,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg _ ?_)
  field_simp
  ring

/-! ### A kernel for a random locally finite measure -/

private theorem R04_kernel {Ω : Type} [MeasurableSpace Ω] (D : Ω → Measure E4)
    (hD : Measurable D) : ∃ κ : Kernel Ω E4, IsSFiniteKernel κ ∧
      ∀ ω, IsLocallyFiniteMeasure (D ω) → κ ω = D ω := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Set E4,
      E = disjointed fun n : ℕ => Metric.closedBall (0 : E4) n := ⟨_, rfl⟩
  have hEm : ∀ n, MeasurableSet (E n) := fun n => by
    rw [hE]; exact MeasurableSet.disjointed (fun _ => Metric.isClosed_closedBall.measurableSet) n
  have hEd : Pairwise (Function.onFun Disjoint E) := hE ▸ disjoint_disjointed _
  have hEU : ⋃ n, E n = Set.univ := by
    rw [hE, iUnion_disjointed, Metric.iUnion_closedBall_nat]
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → Set Ω,
      S = fun n m => {ω | D ω (E n) ≠ ∞ ∧ ⌊(D ω (E n)).toReal⌋₊ = m} := ⟨_, rfl⟩
  have hDm : ∀ t : Set E4, MeasurableSet t → Measurable fun ω => D ω t := fun t ht =>
    (Measure.measurable_coe ht).comp hD
  have hSm : ∀ n m, MeasurableSet (S n m) := by
    intro n m
    rw [hS]
    exact ((hDm _ (hEm n)) (measurableSet_singleton ∞).compl).inter
      ((Nat.measurable_floor.comp (hDm _ (hEm n)).ennreal_toReal) (measurableSet_singleton m))
  have hκm : ∀ n m, Measurable fun ω => if ω ∈ S n m then (D ω).restrict (E n) else 0 := by
    intro n m
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    have e : (fun ω => (if ω ∈ S n m then (D ω).restrict (E n) else 0) t)
        = (S n m).indicator fun ω => D ω (t ∩ E n) := by
      funext ω
      by_cases hω : ω ∈ S n m
      · rw [ite_eq_left hω, Set.indicator_of_mem hω, Measure.restrict_apply ht]
      · rw [ite_eq_right hω, Set.indicator_of_notMem hω]; rfl
    rw [e]
    exact (hDm _ (ht.inter (hEm n))).indicator (hSm n m)
  set κ : ℕ × ℕ → Kernel Ω E4 := fun p =>
    ⟨fun ω => if ω ∈ S p.1 p.2 then (D ω).restrict (E p.1) else 0, hκm p.1 p.2⟩ with hκ
  have hfin : ∀ p, IsFiniteKernel (κ p) := by
    intro p
    refine ⟨⟨(p.2 : ℝ≥0∞) + 1, by simp, fun ω => ?_⟩⟩
    show (if ω ∈ S p.1 p.2 then (D ω).restrict (E p.1) else 0) Set.univ ≤ _
    by_cases hω : ω ∈ S p.1 p.2
    · rw [ite_eq_left hω, Measure.restrict_apply_univ]
      rw [hS] at hω
      obtain ⟨h1, h2⟩ := hω
      have h3 : (D ω (E p.1)).toReal ≤ (p.2 : ℝ) + 1 := by
        rw [← h2]; exact (Nat.lt_floor_add_one _).le
      have h4 := ENNReal.ofReal_le_ofReal h3
      rwa [ENNReal.ofReal_toReal h1, ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one] at h4
    · rw [ite_eq_right hω]; exact zero_le
  have hs : ∀ p, IsSFiniteKernel (κ p) := fun p => by
    have := hfin p
    infer_instance
  have : ∀ p, IsSFiniteKernel (κ p) := hs
  refine ⟨Kernel.sum κ, inferInstance, fun ω hω => ?_⟩
  refine Measure.ext fun t ht => ?_
  rw [Kernel.sum_apply, Measure.sum_apply _ ht, ENNReal.tsum_prod']
  have h1 : ∀ n, ∑' m, κ (n, m) ω t = D ω (t ∩ E n) := by
    intro n
    have hfinE : D ω (E n) ≠ ∞ := by
      have hsub : E n ⊆ Metric.closedBall (0 : E4) n := by
        rw [hE]; exact disjointed_subset _ n
      exact ((measure_mono hsub).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
    have hmem : ∀ m, ω ∈ S n m ↔ m = ⌊(D ω (E n)).toReal⌋₊ := by
      intro m
      rw [hS]
      exact ⟨fun h => h.2.symm, fun h => ⟨hfinE, h.symm⟩⟩
    rw [tsum_eq_single ⌊(D ω (E n)).toReal⌋₊]
    · show (if ω ∈ S n _ then (D ω).restrict (E n) else 0) t = _
      rw [ite_eq_left ((hmem _).2 rfl), Measure.restrict_apply ht]
    · intro m hm
      show (if ω ∈ S n m then (D ω).restrict (E n) else 0) t = 0
      rw [ite_eq_right (fun h => hm ((hmem m).1 h))]
      rfl
  simp only [h1]
  rw [← measure_iUnion (fun i j hij => (hEd hij).mono Set.inter_subset_right
      Set.inter_subset_right) (fun n => ht.inter (hEm n)), ← Set.inter_iUnion, hEU,
    Set.inter_univ]

/-! ### Gaussian weights of the unit cubes -/

private theorem R04_sum_int (s : Finset ℤ) :
    ∑ n ∈ s, Real.exp (-(1 / 2) * |(n : ℝ)|) ≤ 2 * (1 - Real.exp (-(1 / 2)))⁻¹ := by
  set r := Real.exp (-(1 / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hg : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have e1 : (fun n : ℕ => Real.exp (-(1 / 2) * |((n : ℤ) : ℝ)|)) = fun n : ℕ => r ^ n := by
    funext n
    rw [hr, ← Real.exp_nat_mul]
    congr 1
    rw [Int.cast_natCast, Nat.abs_cast, mul_comm]
  have e2 : (fun n : ℕ => Real.exp (-(1 / 2) * |(((-((n : ℤ) + 1)) : ℤ) : ℝ)|))
      = fun n : ℕ => r * r ^ n := by
    funext n
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    ring
  have hZ : HasSum (fun n : ℤ => Real.exp (-(1 / 2) * |(n : ℝ)|))
      ((1 - r)⁻¹ + r * (1 - r)⁻¹) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · rw [e1]; exact hg
    · rw [e2]; exact hg.mul_left r
  refine (sum_le_hasSum s (fun _ _ => (Real.exp_pos _).le) hZ).trans ?_
  have h0 : 0 ≤ (1 - r)⁻¹ := inv_nonneg.2 (by linarith)
  nlinarith

private theorem R04_norm_sq (x : Z4) : ‖toE x‖ ^ 2 = ∑ i, (x i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [toE]

private theorem R04_summable : Summable fun q : Z4 => Real.exp (-(‖toE q‖ ^ 2 / 2)) := by
  classical
  set S : ℝ := Real.exp (1 / 8) * (2 * (1 - Real.exp (-(1 / 2)))⁻¹) with hS
  set w : ℤ → ℝ := fun n => Real.exp (-((n : ℝ) ^ 2 / 2)) with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => (Real.exp_pos _).le
  have hw1 : ∀ t : Finset ℤ, ∑ n ∈ t, w n ≤ S := by
    intro t
    have h1 : ∀ n : ℤ, w n ≤ Real.exp (1 / 8) * Real.exp (-(1 / 2) * |(n : ℝ)|) := by
      intro n
      simp only [hw]
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [sq_nonneg (|(n : ℝ)| - 1 / 2), sq_abs (n : ℝ)]
    refine (Finset.sum_le_sum fun n _ => h1 n).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (R04_sum_int t) (Real.exp_pos _).le
  have e : ∀ q : Z4, Real.exp (-(‖toE q‖ ^ 2 / 2)) = ∏ i, w (q i) := by
    intro q
    simp only [hw]
    rw [← Real.exp_sum, R04_norm_sq, Finset.sum_div, Finset.sum_neg_distrib]
  refine summable_of_sum_le (c := S ^ 4) (fun q => (Real.exp_pos _).le) fun s => ?_
  simp only [e]
  set t : Fin 4 → Finset ℤ := fun i => s.image fun x => x i with ht
  have hsub : s ⊆ Fintype.piFinset t := fun x hx =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hx
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    Finset.prod_nonneg fun _ _ => hw0 _).trans ?_
  rw [← Finset.prod_univ_sum t fun _ n => w n]
  refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => hw0 _)
    fun i _ => hw1 (t i)).trans ?_
  simp

private theorem R04_box_meas (z : E4) : MeasurableSet (unitBox z) := by
  have e : unitBox z = ⋂ i, (fun x : E4 => x i) ⁻¹' Set.Icc (z i) (z i + 1) := by
    ext x; simp [unitBox]
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (by fun_prop)

private theorem R04_norm_le {x : E4} (hx : x ∈ unitBox (toE 0)) : ‖x‖ ^ 2 ≤ 4 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  have h := hx i
  have h0 : (toE (0 : Z4)) i = 0 := by simp [toE]
  rw [h0, zero_add] at h
  rw [Real.norm_eq_abs, sq_abs]
  nlinarith [h.1, h.2]

/-- The Gaussian at `y` is paid by the cube of `y`. -/
private theorem R04_cover (y : E4) :
    ENNReal.ofReal (Real.exp (-‖y‖ ^ 2))
      ≤ ∑' q : Z4, (unitBox (toE q)).indicator
          (fun _ => ENNReal.ofReal (Real.exp 4 * Real.exp (-(‖toE q‖ ^ 2 / 2)))) y := by
  set q : Z4 := fun i => ⌊y i⌋ with hq
  have hy : y ∈ unitBox (toE q) := by
    intro i
    have h : (toE q) i = (⌊y i⌋ : ℝ) := by simp [toE, hq]
    rw [h]
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  refine le_trans ?_ (ENNReal.le_tsum q)
  rw [Set.indicator_of_mem hy]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : ‖toE q - y‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
    have h : (toE q - y) i = (⌊y i⌋ : ℝ) - y i := by simp [toE, hq]
    rw [h, Real.norm_eq_abs, sq_abs]
    nlinarith [Int.floor_le (y i), Int.lt_floor_add_one (y i)]
  have h2 : ‖toE q‖ ≤ ‖y‖ + ‖toE q - y‖ := by
    have := norm_le_norm_add_norm_sub' (toE q) y
    exact this
  nlinarith [norm_nonneg (toE q), norm_nonneg y, norm_nonneg (toE q - y),
    sq_nonneg (‖y‖ - ‖toE q - y‖)]

/-! ### The theorem -/

theorem R04_finite_holds (h1 : R01_meanRate) (h2 : R02_positive) (h3 : R03_potential)
    (h4 : M04_properties) (h5 : S14_coupling) (h6 : M03_limit) (h7 : H07_measurable) :
    R04_finite := by
  intro χ hχ J Jlim hJ hEv
  have hpos : 0 < Jlim 1 := h2 χ hχ J Jlim hJ hEv
  have hmono := hJ.lim_monotone
  have hcontJ := hJ.lim_continuous
  by_cases hbdd : BddAbove (Set.range Jlim)
  · exact ⟨⨆ z, Jlim z, hpos.trans_le (le_ciSup hbdd 1), tendsto_atTop_ciSup hmono hbdd⟩
  exfalso
  have htop : Tendsto Jlim atTop atTop := tendsto_atTop_atTop_of_monotone' hmono hbdd
  have hJ0 : ∀ z, 0 ≤ Jlim z := by
    intro z
    have hu := hJ.lim_uniform |z|
    have ht := hu.tendsto_at (show z ∈ Set.Icc (-|z|) |z| from ⟨neg_abs_le z, le_abs_self z⟩)
    exact ge_of_tendsto' ht fun k => hJ.nonneg _ Nat.one_le_two_pow z
  -- a coupling with all the measures
  obtain ⟨s, _, Ω, _, P, _, h, Fl, X, F, Xlim, hcp⟩ := h5 χ hχ (fun k => (k : ℝ) + 1)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    (fun k => by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  have hIn := hcp.input
  have hex : ∀ b : ℕ, ∃ D : Ω → Measure E4, 1 ≤ b → IsBarrierMeasure P X b D := by
    intro b
    by_cases hb : 1 ≤ b
    · obtain ⟨D, hD⟩ := h6 χ hχ Ω P X F hIn b hb
      exact ⟨D, fun _ => hD⟩
    · exact ⟨fun _ => 0, fun h => absurd h hb⟩
  choose D hD using hex
  obtain ⟨hgood, hmean, hDmono, _⟩ := h4 χ hχ Ω P X F hIn D hD
  have hgood' : ∀ᵐ ω ∂P, ∀ b, 1 ≤ b → GoodMeasure (D b ω) := by
    refine ae_all_iff.2 fun b => ?_
    by_cases hb : 1 ≤ b
    · filter_upwards [hgood b hb] with ω h _
      exact h
    · exact Eventually.of_forall fun ω h => absurd h hb
  have hmono' : ∀ᵐ ω ∂P, ∀ b b', 1 ≤ b → b ≤ b' → D b ω ≤ D b' ω := by
    refine ae_all_iff.2 fun b => ae_all_iff.2 fun b' => ?_
    by_cases hb : 1 ≤ b ∧ b ≤ b'
    · filter_upwards [hDmono b b' hb.1 hb.2] with ω h _ _
      exact h
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hb
  have hC : CData χ (fun k => ((s k : ℝ) + 1)) P h Fl X F Xlim D := ⟨hcp, hD, hgood', hmono'⟩
  -- the solutions
  obtain ⟨g, hg⟩ : ∃ g : ℕ → E4 → ℝ → ℝ, g = fun b : ℕ => cutSource Jlim b 0 fun _ => 0 :=
    ⟨_, rfl⟩
  have hgform : ∀ (b : ℕ) y v, g b y v = Real.exp (2 * -v) * Jlim (b + -v) := by
    intro b y v
    simp [hg, cutSource]
  have hgm : ∀ b, Measurable fun p : E4 × ℝ => g b p.1 p.2 := by
    intro b
    simp only [hgform]
    exact (by fun_prop : Continuous fun p : E4 × ℝ =>
      Real.exp (2 * -p.2) * Jlim (b + -p.2)).measurable
  have hsrc : ∀ b, IsSource (g b) := by
    intro b
    refine
      { measurable := hgm b
        continuousOn := fun y => ?_
        antitoneOn := fun y v _ w _ hvw => ?_
        nonneg := fun y v _ => ?_
        growth := ⟨Jlim b, 0, fun y v hv => ?_⟩ }
    · have e : g b y = fun v => Real.exp (2 * -v) * Jlim (b + -v) := funext (hgform b y)
      rw [e]
      exact (by fun_prop : Continuous fun v : ℝ =>
        Real.exp (2 * -v) * Jlim (b + -v)).continuousOn
    · rw [hgform, hgform]
      exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hmono (by linarith)) (hJ0 _)
        (Real.exp_pos _).le
    · rw [hgform]
      exact mul_nonneg (Real.exp_pos _).le (hJ0 _)
    · rw [hgform, pow_zero, mul_one]
      refine (mul_le_mul (Real.exp_le_one_iff.2 (by linarith)) (hmono (by linarith)) (hJ0 _)
        zero_le_one).trans_eq (one_mul _)
  have hsol : ∀ b : ℕ, ∃ v : Ω → ℝ → E4 → ℝ≥0∞, 1 ≤ b →
      Measurable (fun q : Ω × ℝ × E4 => v q.1 q.2.1 q.2.2) ∧
        ∀ᵐ ω ∂P, Solves (D b ω) (g b) (v ω) := by
    intro b
    by_cases hb : 1 ≤ b
    · obtain ⟨v, hv⟩ := h7 Ω P (D b) (fun _ => g b) (hD b hb).measurable
        ((hgm b).comp measurable_snd) ((hgood b hb).mono fun ω h => ⟨h, hsrc b⟩)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨fun _ _ _ => 0, fun h => absurd h hb⟩
  choose v hv using hsol
  have hSols : Sols P D (fun b _ => cutSource Jlim b 0 fun _ => 0) v := by
    intro b hb
    have := hv b hb
    rw [hg] at this
    exact this
  obtain ⟨C, hCtop, hR01⟩ := h1 χ hχ J Jlim hJ hEv
  -- the cube and `D_1` as a kernel
  set Q : Set E4 := unitBox (toE 0) with hQ
  have hQm : MeasurableSet Q := R04_box_meas _
  obtain ⟨κ1, _, hκ1⟩ := R04_kernel (D 1) (hD 1 le_rfl).measurable
  have hlf : ∀ b, 1 ≤ b → ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (D b ω) := fun b hb =>
    (hD b hb).locallyFinite
  obtain ⟨pot, hpot⟩ : ∃ pot : Ω × E4 → ℝ≥0∞,
      pot = fun p => ∫⁻ y in Q, (ENNReal.ofReal (‖p.2 - y‖ ^ 2))⁻¹ ∂κ1 p.1 := ⟨_, rfl⟩
  have hpotm : Measurable pot := by
    have hf : Measurable (Prod.fst : Ω × E4 → Ω) := measurable_fst
    have e : pot = fun p : Ω × E4 => ∫⁻ y, (ENNReal.ofReal (‖p.2 - y‖ ^ 2))⁻¹
        ∂((κ1.restrict hQm).comap Prod.fst hf) p := by
      rw [hpot]
      funext p
      rw [Kernel.comap_apply, Kernel.restrict_apply]
    rw [e]
    exact Measurable.lintegral_kernel_prod_right
      (f := fun (p : Ω × E4) (y : E4) => (ENNReal.ofReal (‖p.2 - y‖ ^ 2))⁻¹)
      (by unfold Function.uncurry; fun_prop)
  obtain ⟨AL, hAL⟩ : ∃ AL : ℕ → Set (Ω × E4),
      AL = fun n : ℕ => {p | p.2 ∈ Q ∧ pot p ≤ (n : ℝ≥0∞)} := ⟨_, rfl⟩
  have hALm : ∀ n, MeasurableSet (AL n) := by
    intro n
    rw [hAL]
    exact (hQm.preimage measurable_snd).inter (measurableSet_le hpotm measurable_const)
  obtain ⟨mu, hmu⟩ : ∃ mu : ℕ → Ω → ℝ≥0∞, mu = fun n ω => κ1 ω (Prod.mk ω ⁻¹' AL n) := ⟨_, rfl⟩
  have hmum : ∀ n, Measurable (mu n) := by
    intro n
    rw [hmu]
    exact Kernel.measurable_kernel_prodMk_left (hALm n)
  have hALmono : ∀ ω, Monotone fun n => Prod.mk ω ⁻¹' AL n := by
    intro ω n m hnm x hx
    rw [hAL] at hx ⊢
    exact ⟨hx.1, hx.2.trans (by exact_mod_cast hnm)⟩
  have hmumono : Monotone mu := by
    intro n m hnm ω
    rw [hmu]
    exact measure_mono (hALmono ω hnm)
  -- the chosen set has positive mass
  have hex_n : ∃ n : ℕ, 0 < ∫⁻ ω, mu n ω ∂P := by
    by_contra hcon
    have h0 : ∀ n, ∫⁻ ω, mu n ω ∂P = 0 := fun n =>
      le_antisymm (not_lt.1 fun h => hcon ⟨n, h⟩) zero_le
    have hsup : ∫⁻ ω, (⨆ n, mu n ω) ∂P = 0 := by
      rw [lintegral_iSup hmum hmumono]
      simp [h0]
    have hQ0 : ∀ᵐ ω ∂P, D 1 ω Q = 0 := by
      have hz := (lintegral_eq_zero_iff (Measurable.iSup hmum)).1 hsup
      filter_upwards [hz, hgood 1 le_rfl, hlf 1 le_rfl] with ω h0ω hgω hlω
      have hk := hκ1 ω hlω
      have hQball : Q ⊆ Metric.closedBall (0 : E4) 2 := by
        intro x hx
        rw [mem_closedBall_zero_iff]
        have := R04_norm_le hx
        nlinarith [norm_nonneg x]
      have hfin : ∀ᵐ x ∂(D 1 ω).restrict Q, pot (ω, x) < ∞ := by
        refine ae_lt_top (hpotm.comp measurable_prodMk_left) (ne_of_lt ?_)
        refine lt_of_le_of_lt ?_ (hgω.2.2 2)
        simp only [hpot, hk]
        refine (lintegral_mono fun x => ?_).trans (lintegral_mono_set hQball)
        exact lintegral_mono_set hQball
      have hsub : ∀ᵐ x ∂D 1 ω, x ∈ Q → x ∈ ⋃ n, Prod.mk ω ⁻¹' AL n := by
        filter_upwards [(ae_restrict_iff' hQm).1 hfin] with x hx hxQ
        obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hx hxQ).ne
        refine Set.mem_iUnion.2 ⟨n, ?_⟩
        rw [hAL]
        exact ⟨hxQ, hn.le⟩
      refine le_antisymm ((measure_mono_ae hsub).trans (le_of_eq ?_)) zero_le
      rw [(hALmono ω).measure_iUnion]
      simp only [hmu, hk, Pi.zero_apply] at h0ω
      exact h0ω
    -- but `D_1(Q)` has positive mean
    obtain ⟨c, hc⟩ : ∃ c : E4, ∀ i, c i = 1 / 2 := ⟨WithLp.toLp 2 fun _ => 1 / 2, fun _ => rfl⟩
    set f : E4 → ℝ := fun y => max 0 (1 / 4 - ‖y - c‖) with hf
    have hfc : Continuous f := by rw [hf]; fun_prop
    have hfs : HasCompactSupport f := by
      refine HasCompactSupport.intro (isCompact_closedBall c (1 / 4)) fun y hy => ?_
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      exact max_eq_left (by linarith)
    have hfpos : 0 < ∫ x, f x :=
      hfc.integral_pos_of_hasCompactSupport_nonneg_nonzero hfs (fun _ => le_max_left _ _)
        (x := c) (by simp [hf])
    have hfQ : ∀ y, y ∉ Q → f y = 0 := by
      intro y hy
      refine max_eq_left (le_of_not_gt fun hlt => hy fun i => ?_)
      have h0 : (toE (0 : Z4)) i = 0 := by simp [toE]
      have h5 : |y i - c i| ≤ ‖y - c‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - c) i
      rw [hc] at h5
      have h6 := abs_le.1 (h5.trans (show ‖y - c‖ ≤ 1 / 4 by linarith))
      rw [h0]
      constructor <;> linarith [h6.1, h6.2]
    have hzero : ∫ ω, ∫ x, f x ∂D 1 ω ∂P = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hQ0] with ω hω
      refine integral_eq_zero_of_ae ?_
      refine (measure_eq_zero_iff_ae_notMem.1 hω).mono fun y hy => ?_
      exact hfQ y hy
    rw [hmean 1 le_rfl f hfc hfs, Nat.cast_one, one_mul] at hzero
    exact hfpos.ne' hzero
  obtain ⟨n, hn⟩ := hex_n
  -- the weights of the cubes
  obtain ⟨w, hw⟩ : ∃ w : Z4 → ℝ≥0∞,
      w = fun q => ENNReal.ofReal (Real.exp 4 * Real.exp (-(‖toE q‖ ^ 2 / 2))) := ⟨_, rfl⟩
  have hwsum : ∑' q, w q ≠ ∞ := by
    rw [hw]
    exact Summable.tsum_ofReal_ne_top (R04_summable.mul_left _)
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ≥0∞,
      K0 = ENNReal.ofReal (2 / Real.pi ^ 2 * Real.exp 8) * (4 * (n : ℝ≥0∞)) := ⟨_, rfl⟩
  have hK0top : K0 ≠ ∞ := by
    rw [hK0]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top n))
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0∞, B = K0 * ((∑' q, w q) * C) + C := ⟨_, rfl⟩
  have hBtop : B ≠ ∞ := by
    rw [hB]
    exact ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hK0top (ENNReal.mul_ne_top hwsum hCtop), hCtop⟩
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_mul_gt hn.ne' hBtop
  -- a large barrier
  obtain ⟨b, hb1, hbJ⟩ : ∃ b : ℕ, 1 ≤ b ∧
      (M : ℝ) * Real.exp (2 * M) + 1 ≤ Jlim ((b : ℝ) - M) := by
    have h5 : Tendsto (fun b : ℕ => Jlim ((b : ℝ) - M)) atTop atTop :=
      htop.comp (tendsto_atTop_add_const_right _ (-(M : ℝ)) tendsto_natCast_atTop_atTop)
    obtain ⟨b, hb⟩ := ((eventually_ge_atTop 1).and
      (h5.eventually_ge_atTop ((M : ℝ) * Real.exp (2 * M) + 1))).exists
    exact ⟨b, hb.1, hb.2⟩
  have hJpos : 0 < Jlim ((b : ℝ) - M) := by
    have : 0 ≤ (M : ℝ) * Real.exp (2 * M) := by positivity
    linarith
  obtain ⟨kap, hkap⟩ : ∃ kap : ℝ≥0∞,
      kap = ENNReal.ofReal ((M : ℝ) * Real.exp (2 * M) / Jlim ((b : ℝ) - M)) := ⟨_, rfl⟩
  have hkap1 : kap ≤ 1 := by
    rw [hkap, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((div_le_one hJpos).2 (by linarith))
  obtain ⟨κb, _, hκb⟩ := R04_kernel (D b) (hD b hb1).measurable
  -- the source and its integrals over the cubes
  obtain ⟨S, hS⟩ : ∃ S : Ω × ℝ × E4 → ℝ≥0∞,
      S = fun p => srcVal (g b) p.2.2 (v b p.1 p.2.1 p.2.2) := ⟨_, rfl⟩
  have hvm : Measurable fun q : Ω × ℝ × E4 => v b q.1 q.2.1 q.2.2 := (hv b hb1).1
  have hSm : Measurable S := by
    rw [hS]
    unfold srcVal
    refine Measurable.ite (hvm (measurableSet_singleton ∞)) measurable_const ?_
    exact ((hgm b).comp ((measurable_snd.comp measurable_snd).prodMk
      hvm.ennreal_toReal)).ennreal_ofReal
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Z4 → Ω → ℝ≥0∞,
      Γ = fun q ω => ∫⁻ r in Set.Ioo (0 : ℝ) 1, ∫⁻ y in unitBox (toE q), S (ω, r, y) ∂κb ω :=
    ⟨_, rfl⟩
  have hΓm : ∀ q, Measurable (Γ q) := by
    intro q
    have h5 : Measurable fun p : Ω × ℝ => ∫⁻ y in unitBox (toE q), S (p.1, p.2, y) ∂κb p.1 := by
      have hf : Measurable (Prod.fst : Ω × ℝ → Ω) := measurable_fst
      have e : (fun p : Ω × ℝ => ∫⁻ y in unitBox (toE q), S (p.1, p.2, y) ∂κb p.1)
          = fun p : Ω × ℝ => ∫⁻ y, S (p.1, p.2, y)
              ∂((κb.restrict (R04_box_meas (toE q))).comap Prod.fst hf) p := by
        funext p
        rw [Kernel.comap_apply, Kernel.restrict_apply]
      rw [e]
      exact Measurable.lintegral_kernel_prod_right
        (f := fun (p : Ω × ℝ) (y : E4) => S (p.1, p.2, y))
        (hSm.comp (by fun_prop))
    rw [hΓ]
    exact Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ioo (0 : ℝ) 1)) h5
  have hΓC : ∀ q, ∫⁻ ω, Γ q ω ∂P ≤ C := by
    intro q
    refine le_trans (le_of_eq (lintegral_congr_ae ?_))
      (hR01 Ω P _ h Fl X F Xlim D hC v hSols b hb1 (toE q)).2
    filter_upwards [hlf b hb1] with ω hω
    simp only [hΓ, hS, hκb ω hω, hg]
  -- the inequality on almost every sample
  have key : ∀ᵐ ω ∂P, (M : ℝ≥0∞) * mu n ω ≤ K0 * (∑' q, w q * Γ q ω) + kap * Γ 0 ω := by
    filter_upwards [hlf 1 le_rfl, hlf b hb1, (hv b hb1).2, hmono'] with ω hl1 hlb hsolω hmω
    have hk1 := hκ1 ω hl1
    have hkb := hκb ω hlb
    set A : Set E4 := Prod.mk ω ⁻¹' AL n with hA
    have hAm : MeasurableSet A := measurable_prodMk_left (hALm n)
    set μ : Measure E4 := (D 1 ω).restrict A with hμ
    set ρ : Measure (ℝ × E4) := (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (D b ω) with hρ
    set ν : Measure (ℝ × E4) := (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod μ with hν
    have hAQ : A ⊆ Q := fun x hx => by
      rw [hA, hAL] at hx
      exact hx.1
    have hmass : mu n ω = μ Set.univ := by
      rw [hμ, Measure.restrict_apply_univ, hmu]
      simp only [hk1, hA]
    have hpotμ : ∀ y : E4, ∫⁻ x, (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ∂μ ≤ 4 * (n : ℝ≥0∞) := by
      intro y
      have hAeq : A = {x ∈ Q | ∫⁻ z in Q, (ENNReal.ofReal (‖x - z‖ ^ 2))⁻¹ ∂D 1 ω
          ≤ (n : ℝ≥0∞)} := by
        ext x
        rw [hA, hAL, hpot]
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hk1]
      have h5 := h3 (D 1 ω) Q hQm (n : ℝ≥0∞) y
      rw [← hAeq] at h5
      refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h5
      rw [norm_sub_rev]
    have hSω : Measurable fun p : ℝ × E4 => S (ω, p.1, p.2) := hSm.comp measurable_prodMk_left
    have hvω : Measurable fun p : ℝ × E4 => v b ω p.1 p.2 := hvm.comp measurable_prodMk_left
    -- the level `M`
    have hlev : ∀ p : ℝ × E4, (M : ℝ≥0∞) ≤ v b ω p.1 p.2 + kap * S (ω, p.1, p.2) := by
      intro p
      rcases lt_or_ge (M : ℝ≥0∞) (v b ω p.1 p.2) with hlt | hle
      · exact hlt.le.trans le_self_add
      have hne : v b ω p.1 p.2 ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) hle
      have hvM : (v b ω p.1 p.2).toReal ≤ M := by
        have := ENNReal.toReal_mono (ENNReal.natCast_ne_top M) hle
        rwa [ENNReal.toReal_natCast] at this
      refine le_trans ?_ le_add_self
      have hSv : S (ω, p.1, p.2) = ENNReal.ofReal (g b p.2 (v b ω p.1 p.2).toReal) := by
        simp only [hS, srcVal]
        rw [ite_eq_right hne]
      have hlow : Real.exp (-(2 * M)) * Jlim ((b : ℝ) - M) ≤ g b p.2 (v b ω p.1 p.2).toReal := by
        rw [hgform]
        exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hmono (by linarith)) hJpos.le
          (Real.exp_pos _).le
      rw [hSv, hkap, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast M]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left hlow (by positivity)))
      rw [Real.exp_neg]
      field_simp
    have hstep : (M : ℝ≥0∞) * mu n ω
        ≤ (∫⁻ p, v b ω p.1 p.2 ∂ν) + kap * ∫⁻ p, S (ω, p.1, p.2) ∂ν := by
      have h5 : ∫⁻ _ : ℝ × E4, (M : ℝ≥0∞) ∂ν = (M : ℝ≥0∞) * mu n ω := by
        rw [lintegral_const, hmass, hν, ← Set.univ_prod_univ, Measure.prod_prod,
          Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]
      rw [← h5, ← lintegral_const_mul _ hSω, ← lintegral_add_left hvω]
      exact lintegral_mono hlev
    have hSpart : ∫⁻ p, S (ω, p.1, p.2) ∂ν ≤ Γ 0 ω := by
      have hle : μ ≤ (D b ω).restrict Q :=
        (Measure.restrict_mono hAQ le_rfl).trans
          (Measure.restrict_mono subset_rfl (hmω 1 b le_rfl hb1))
      rw [hν, lintegral_prod _ hSω.aemeasurable]
      simp only [hΓ, hkb]
      exact lintegral_mono fun r => lintegral_mono' hle le_rfl
    -- the integral of `v`
    obtain ⟨H, hH⟩ : ∃ H : (ℝ × E4) × (ℝ × E4) → ℝ≥0∞,
        H = fun p : (ℝ × E4) × (ℝ × E4) => {p : (ℝ × E4) × (ℝ × E4) | p.2.1 < p.1.1 ∧ p.1.1
            < 1}.indicator
          (fun p => ENNReal.ofReal (heatKernelBM 4 (p.1.1 - p.2.1) p.1.2 p.2.2)
            * S (ω, p.2.1, p.2.2)) p := ⟨_, rfl⟩
    have hHm : Measurable H := by
      rw [hH]
      refine Measurable.indicator (Measurable.mul (Measurable.ennreal_ofReal ?_) ?_) ?_
      · unfold heatKernelBM
        fun_prop
      · exact hSω.comp measurable_snd
      · exact (measurableSet_lt (measurable_fst.comp measurable_snd)
          (measurable_fst.comp measurable_fst)).inter
          (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const)
    have hvH : ∫⁻ p, v b ω p.1 p.2 ∂ν ≤ ∫⁻ z1, ∫⁻ z2, H (z1, z2) ∂ρ ∂ν := by
      refine lintegral_mono_ae ?_
      have h5 : ∀ᵐ p ∂ν, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [h5] with p hp
      rw [hsolω.2 p.1 p.2, hρ,
        lintegral_prod (fun z2 => H (p, z2)) (hHm.comp measurable_prodMk_left).aemeasurable,
        ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun τ => ?_
      by_cases hτ : τ ∈ Set.Ioo 0 p.1
      · have hτ1 : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hp.2⟩
        rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ1]
        refine lintegral_mono fun y => le_of_eq ?_
        have hmem : (p, (τ, y)) ∈ {p : (ℝ × E4) × (ℝ × E4) | p.2.1 < p.1.1 ∧ p.1.1 < 1} :=
          ⟨hτ.2, hp.2⟩
        simp only [hH]
        rw [Set.indicator_of_mem hmem]
        simp only [hS]
      · rw [Set.indicator_of_notMem hτ]
        exact zero_le
    have hinner : ∀ᵐ z2 ∂ρ, ∫⁻ z1, H (z1, z2) ∂ν
        ≤ K0 * (ENNReal.ofReal (Real.exp (-‖z2.2‖ ^ 2)) * S (ω, z2.1, z2.2)) := by
      have h5 : ∀ᵐ z2 ∂ρ, z2.1 ∈ Set.Ioo (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [h5] with z2 hz
      obtain ⟨τ, y⟩ := z2
      have hHz : Measurable fun z1 : ℝ × E4 => H (z1, (τ, y)) :=
        hHm.comp measurable_prodMk_right
      rw [hν, lintegral_prod_symm _ hHz.aemeasurable]
      have hx : ∀ᵐ x ∂μ, x ∈ Q := (ae_restrict_mem hAm).mono fun x hx => hAQ hx
      have hbound : ∀ᵐ x ∂μ, ∫⁻ r in Set.Ioo (0 : ℝ) 1, H ((r, x), (τ, y))
          ≤ (S (ω, τ, y) * ENNReal.ofReal (2 / Real.pi ^ 2 * Real.exp 8 * Real.exp (-‖y‖ ^ 2)))
            * (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ := by
        filter_upwards [hx] with x hxQ
        have h6 : ∫⁻ r in Set.Ioo (0 : ℝ) 1, H ((r, x), (τ, y))
            ≤ (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (heatKernelBM 4 t x y))
              * S (ω, τ, y) := by
          have hkm : Measurable fun t : ℝ => ENNReal.ofReal (heatKernelBM 4 t x y) := by
            unfold heatKernelBM
            fun_prop
          rw [← lintegral_mul_const _ hkm, ← lintegral_indicator measurableSet_Ioo,
            ← lintegral_indicator measurableSet_Ioo,
            ← lintegral_add_right_eq_self
              ((Set.Ioo (0 : ℝ) 1).indicator fun r => H ((r, x), (τ, y))) τ]
          refine lintegral_mono fun t => ?_
          by_cases ht : t + τ ∈ Set.Ioo (0 : ℝ) 1
          · rw [Set.indicator_of_mem ht]
            by_cases ht0 : τ < t + τ
            · have ht1 : t ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨by linarith, by linarith [ht.2, hz.1]⟩
              have hmem : ((t + τ, x), (τ, y))
                  ∈ {p : (ℝ × E4) × (ℝ × E4) | p.2.1 < p.1.1 ∧ p.1.1 < 1} := ⟨ht0, ht.2⟩
              rw [Set.indicator_of_mem ht1]
              simp only [hH]
              rw [Set.indicator_of_mem hmem]
              simp only [add_sub_cancel_right, le_refl]
            · simp only [hH]
              rw [Set.indicator_of_notMem (fun h' => ht0 h'.1)]
              exact zero_le
          · rw [Set.indicator_of_notMem ht]
            exact zero_le
        refine h6.trans ?_
        have h7 : ENNReal.ofReal (2 / Real.pi ^ 2 * Real.exp (-(2 * ‖x - y‖ ^ 2)))
            ≤ ENNReal.ofReal (2 / Real.pi ^ 2 * Real.exp 8 * Real.exp (-‖y‖ ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          have h8 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := norm_le_norm_add_norm_sub x y
          have h9 := R04_norm_le hxQ
          nlinarith [norm_nonneg y, norm_nonneg x, norm_nonneg (x - y),
            sq_nonneg (‖x‖ - ‖x - y‖)]
        refine (mul_le_mul_left ((R04_heat x y).trans (mul_le_mul_left h7 _)) _).trans
          (le_of_eq ?_)
        ring
      refine (lintegral_mono_ae hbound).trans ?_
      rw [lintegral_const_mul _ (by fun_prop)]
      refine (mul_le_mul_right (hpotμ y) _).trans (le_of_eq ?_)
      rw [hK0, ENNReal.ofReal_mul (by positivity)]
      ring
    have hvpart : ∫⁻ p, v b ω p.1 p.2 ∂ν ≤ K0 * ∑' q, w q * Γ q ω := by
      refine hvH.trans ?_
      rw [lintegral_lintegral_swap (f := fun z1 z2 => H (z1, z2)) hHm.aemeasurable]
      refine (lintegral_mono_ae hinner).trans ?_
      have hcm : Measurable fun z2 : ℝ × E4 =>
          ENNReal.ofReal (Real.exp (-‖z2.2‖ ^ 2)) * S (ω, z2.1, z2.2) :=
        (Measurable.ennreal_ofReal (by fun_prop)).mul hSω
      rw [lintegral_const_mul _ hcm]
      refine mul_le_mul_right ?_ _
      have hbm : ∀ q, Measurable fun z2 : ℝ × E4 =>
          (unitBox (toE q)).indicator (fun _ => w q) z2.2 * S (ω, z2.1, z2.2) := fun q =>
        ((measurable_const.indicator (R04_box_meas _)).comp measurable_snd).mul hSω
      have h6 : ∫⁻ z2, ENNReal.ofReal (Real.exp (-‖z2.2‖ ^ 2)) * S (ω, z2.1, z2.2) ∂ρ
          ≤ ∫⁻ z2, ∑' q, (unitBox (toE q)).indicator (fun _ => w q) z2.2
              * S (ω, z2.1, z2.2) ∂ρ := by
        refine lintegral_mono fun z2 => ?_
        rw [ENNReal.tsum_mul_right]
        refine mul_le_mul_left ?_ _
        simp only [hw]
        exact R04_cover z2.2
      refine h6.trans (le_of_eq ?_)
      rw [lintegral_tsum fun q => (hbm q).aemeasurable]
      refine tsum_congr fun q => ?_
      rw [hρ, lintegral_prod _ (hbm q).aemeasurable]
      simp only [hΓ, hkb]
      rw [← lintegral_const_mul]
      · refine lintegral_congr fun r => ?_
        rw [← lintegral_indicator (R04_box_meas _), ← lintegral_const_mul]
        · refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ unitBox (toE q)
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul, mul_zero]
        · exact (hSω.comp measurable_prodMk_left).indicator (R04_box_meas _)
      · have h7 := Measurable.lintegral_prod_right' (ν := (D b ω).restrict (unitBox (toE q))) hSω
        exact h7
    exact hstep.trans (add_le_add hvpart (mul_le_mul_right hSpart _))
  -- integrate
  have hfinal : (M : ℝ≥0∞) * ∫⁻ ω, mu n ω ∂P ≤ B := by
    have hZm : Measurable fun ω => K0 * ∑' q, w q * Γ q ω :=
      (Measurable.tsum fun q => (hΓm q).const_mul _).const_mul _
    rw [← lintegral_const_mul _ (hmum n)]
    refine (lintegral_mono_ae key).trans ?_
    rw [lintegral_add_left hZm, lintegral_const_mul _
      (Measurable.tsum fun q => (hΓm q).const_mul _), lintegral_const_mul _ (hΓm 0),
      lintegral_tsum fun q => ((hΓm q).const_mul _).aemeasurable, hB]
    refine add_le_add (mul_le_mul_right ?_ _) ?_
    · rw [← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun q => ?_
      rw [lintegral_const_mul _ (hΓm q)]
      exact mul_le_mul_right (hΓC q) _
    · exact (mul_le_mul_left hkap1 _).trans (by rw [one_mul]; exact hΓC 0)
  exact absurd (hM.trans_le hfinal) (lt_irrefl _)

end D4
