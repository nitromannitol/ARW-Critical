/-
The normalizing constant extends analytically to `α = 0`.  The sum of the weights minus `σ / α`
is compared, one lattice site and one unit cube at a time, with the integral of `|y| ^ (-d - α)`.
-/
import LongRange.StageBTaylor
import LongRange.WalkMassPiece
import Mathlib.MeasureTheory.Constructions.HaarToSphere

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwLongrange.StageB

open ArwLongrange

private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The point of the space at a lattice site. -/
private noncomputable def pt (x : Site d) : V d := WithLp.toLp 2 fun i => (x i : ℝ)

/-- The half open unit cube about a lattice site. -/
private def cube (x : Site d) : Set (V d) :=
  {y | ∀ i, y i ∈ Set.Ico ((x i : ℝ) - 1 / 2) ((x i : ℝ) + 1 / 2)}

/-- `r ^ (-d - z)`, written with the logarithm. -/
private noncomputable def term (d : ℕ) (z : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (-((d : ℂ) + z) * (Real.log r : ℂ))

private lemma term_ofReal {r : ℝ} (hr : 0 < r) (α : ℝ) :
    term d α r = ((r ^ (-((d : ℝ) + α)) : ℝ) : ℂ) := by
  rw [term, Real.rpow_def_of_pos hr, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private lemma norm_term (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖term d z r‖ = r ^ (-((d : ℝ) + z.re)) := by
  rw [term, Complex.norm_exp, Real.rpow_def_of_pos hr]
  congr 1
  simp [Complex.mul_re]
  ring

private lemma norm_pt (x : Site d) : ‖pt x‖ = euclNorm x := by
  rw [EuclideanSpace.norm_eq, euclNorm]
  simp [pt, sq_abs]

/-! ## The cubes -/

private lemma measurableSet_cube (x : Site d) : MeasurableSet (cube x) := by
  have e : cube x = ⋂ i, (fun y : V d => y i) ⁻¹'
      Set.Ico ((x i : ℝ) - 1 / 2) ((x i : ℝ) + 1 / 2) := by
    ext y
    simp [cube]
  rw [e]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable

private lemma iUnion_cube : (⋃ x : Site d, cube x) = Set.univ := by
  refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨fun i => ⌊y i + 1 / 2⌋, fun i => ?_⟩
  have h1 := Int.floor_le (y i + 1 / 2)
  have h2 := Int.lt_floor_add_one (y i + 1 / 2)
  constructor <;> linarith

private lemma pairwise_cube : Pairwise (Function.onFun Disjoint (cube (d := d))) := by
  intro x x' h
  refine Set.disjoint_left.2 fun y hy hy' => h (funext fun i => ?_)
  have h1 : (x i : ℝ) < (x' i : ℝ) + 1 := by linarith [(hy i).1, (hy' i).2]
  have h2 : (x' i : ℝ) < (x i : ℝ) + 1 := by linarith [(hy' i).1, (hy i).2]
  have h3 : x i < x' i + 1 := by exact_mod_cast h1
  have h4 : x' i < x i + 1 := by exact_mod_cast h2
  omega

private lemma add_mem_cube (x : Site d) (t : V d) : pt x + t ∈ cube x ↔ t ∈ cube 0 := by
  refine forall_congr' fun i => ?_
  simp only [pt, PiLp.add_apply, Set.mem_Ico, Pi.zero_apply, Int.cast_zero]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma abs_cube_zero {t : V d} (ht : t ∈ cube 0) (i : Fin d) : |t i| ≤ 1 / 2 := by
  have := ht i
  simp only [Pi.zero_apply, Int.cast_zero, Set.mem_Ico] at this
  exact abs_le.2 ⟨by linarith [this.1], this.2.le.trans (by norm_num)⟩

private lemma norm_cube_zero {t : V d} (ht : t ∈ cube 0) : ‖t‖ ≤ Real.sqrt d / 2 := by
  have h : ‖t‖ ^ 2 ≤ (d : ℝ) / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    have : ∀ i, ‖t i‖ ^ 2 ≤ (1 / 4 : ℝ) := fun i => by
      have h1 := abs_cube_zero ht i
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (t i)]
    refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    simp
    ring
  have h2 := Real.sq_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  nlinarith [Real.sqrt_nonneg (d : ℝ), norm_nonneg t]

private lemma volume_cube_zero : volume (cube (0 : Site d)) < ⊤ :=
  (measure_mono fun _ ht => mem_closedBall_zero_iff.2 (norm_cube_zero ht)).trans_lt
    measure_closedBall_lt_top

/-- A point of a cube about a site other than the origin is at distance at least `1 / 2`. -/
private lemma half_le_norm {x : Site d} (hx : x ≠ 0) {t : V d} (ht : t ∈ cube 0) :
    1 / 2 ≤ ‖pt x + t‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h1 : (1 : ℝ) ≤ |(x i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have h2 := abs_cube_zero ht i
  have h3 : ‖(pt x + t) i‖ ≤ ‖pt x + t‖ := PiLp.norm_apply_le _ i
  have h4 : |(x i : ℝ)| - |t i| ≤ |(x i : ℝ) + t i| := by
    have := abs_sub_abs_le_abs_sub (x i : ℝ) (-(t i))
    rwa [abs_neg, sub_neg_eq_add] at this
  rw [Real.norm_eq_abs] at h3
  have e : (pt x + t) i = (x i : ℝ) + t i := rfl
  rw [e] at h3
  linarith

private lemma half_le_norm_of_not_mem {y : V d} (hy : y ∉ cube 0) : 1 / 2 ≤ ‖y‖ := by
  simp only [cube, Set.mem_ofPred_eq, not_forall] at hy
  obtain ⟨i, hi⟩ := hy
  simp only [Pi.zero_apply, Int.cast_zero, Set.mem_Ico, not_and_or, not_le, not_lt] at hi
  have h3 : ‖y i‖ ≤ ‖y‖ := PiLp.norm_apply_le _ i
  rw [Real.norm_eq_abs] at h3
  rcases hi with h | h
  · linarith [neg_le_abs (y i)]
  · linarith [le_abs_self (y i)]

/-! ## Integrals of `term` -/

private lemma measurable_term (z : ℂ) {f : V d → ℝ} (hf : Measurable f) :
    Measurable fun y => term d z (f y) := by
  unfold term
  exact Complex.measurable_exp.comp
    (measurable_const.mul (Complex.measurable_ofReal.comp (Real.measurable_log.comp hf)))

private lemma norm_term_le (z : ℂ) {r M : ℝ} (_hr : 0 < r) (hM : |Real.log r| ≤ M) :
    ‖term d z r‖ ≤ Real.exp (((d : ℝ) + ‖z‖) * M) := by
  rw [term, Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul ((norm_add_le _ _).trans ?_) hM (abs_nonneg _) (by positivity)
  simp

private lemma integrableOn_term (z : ℂ) {S : Set (V d)} (hS : volume S < ⊤)
    (hSm : MeasurableSet S) {f : V d → ℝ} (hf : Measurable f) {M : ℝ}
    (h : ∀ y ∈ S, 0 < f y ∧ |Real.log (f y)| ≤ M) :
    IntegrableOn (fun y => term d z (f y)) S := by
  refine Measure.integrableOn_of_bounded hS.ne (measurable_term z hf).aestronglyMeasurable
    (M := Real.exp (((d : ℝ) + ‖z‖) * M)) ?_
  refine (ae_restrict_iff' hSm).2 (ae_of_all _ fun y hy => ?_)
  exact norm_term_le z (h y hy).1 (h y hy).2

private lemma differentiable_integral_term {S : Set (V d)} (hS : volume S < ⊤)
    (hSm : MeasurableSet S) {f : V d → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y ∈ S, 0 < f y ∧ |Real.log (f y)| ≤ M) :
    Differentiable ℂ fun z => ∫ y in S, term d z (f y) := by
  intro z₀
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  set F' : ℂ → V d → ℂ := fun z y => term d z (f y) * -(Real.log (f y) : ℂ) with hF'
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict S) (F' := F')
    (bound := fun _ => Real.exp (((d : ℝ) + (‖z₀‖ + 1)) * M) * M)
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (measurable_term z hf).aestronglyMeasurable)
    (integrableOn_term z₀ hS hSm hf h) ?_ ?_ (integrable_const _) ?_).2.differentiableAt
  · exact ((measurable_term z₀ hf).mul
      (Complex.measurable_ofReal.comp (Real.measurable_log.comp hf)).neg).aestronglyMeasurable
  · refine (ae_restrict_iff' hSm).2 (ae_of_all _ fun y hy z hz => ?_)
    obtain ⟨h1, h2⟩ := h y hy
    have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' z z₀
      rw [Metric.mem_ball, dist_eq_norm] at hz
      linarith
    rw [hF']
    dsimp only
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ((norm_term_le z h1 h2).trans ?_) h2 (abs_nonneg _) (Real.exp_nonneg _)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hM)
  · refine ae_of_all _ fun y z _ => ?_
    have h1 : HasDerivAt (fun z : ℂ => -((d : ℂ) + z) * (Real.log (f y) : ℂ))
        (-(Real.log (f y) : ℂ)) z := by
      have := (((hasDerivAt_id z).const_add (d : ℂ)).neg).mul_const (Real.log (f y) : ℂ)
      simpa using this
    exact h1.cexp

/-! ## One site against its cube -/

/-- The term of a site minus the integral over its cube. -/
private noncomputable def diff (d : ℕ) (x : Site d) (z : ℂ) : ℂ :=
  if x = 0 then 0 else term d z (euclNorm x) - ∫ t in cube (0 : Site d), term d z ‖pt x + t‖

private lemma log_cube {x : Site d} (hx : x ≠ 0) {t : V d} (ht : t ∈ cube 0) :
    0 < ‖pt x + t‖ ∧ |Real.log ‖pt x + t‖| ≤ Real.log 2 + (euclNorm x + Real.sqrt d) := by
  have h1 := half_le_norm hx ht
  have h0 : 0 < ‖pt x + t‖ := lt_of_lt_of_le (by norm_num) h1
  have h2 : ‖pt x + t‖ ≤ euclNorm x + Real.sqrt d := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pt]
    linarith [norm_cube_zero ht, Real.sqrt_nonneg (d : ℝ)]
  have h3 : Real.log (1 / 2) ≤ Real.log ‖pt x + t‖ := Real.log_le_log (by norm_num) h1
  rw [one_div, Real.log_inv] at h3
  have h4 := Real.log_le_self h0.le
  have h5 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h6 : 0 ≤ euclNorm x + Real.sqrt d := h0.le.trans h2
  exact ⟨h0, abs_le.2 ⟨by linarith, by linarith⟩⟩

private lemma differentiable_diff (x : Site d) : Differentiable ℂ (diff d x) := by
  unfold diff
  split_ifs with hx
  · exact differentiable_const _
  refine Differentiable.sub ?_ ?_
  · unfold term
    fun_prop
  refine differentiable_integral_term (volume_cube_zero) (measurableSet_cube 0)
    (by fun_prop) (M := Real.log 2 + (euclNorm x + Real.sqrt d)) ?_ fun t ht => log_cube hx ht
  have : 0 ≤ euclNorm x := Real.sqrt_nonneg _
  have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  positivity

private lemma volume_real_cube_zero : volume.real (cube (0 : Site d)) = 1 := by
  have e : cube (0 : Site d) = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Set.univ.pi fun _ => Set.Ico (-(1 / 2) : ℝ) (1 / 2) := by
    ext y
    simp [cube]
  have h := (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (s := Set.univ.pi fun _ : Fin d => Set.Ico (-(1 / 2) : ℝ) (1 / 2))
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet
  have h' : volume (cube (0 : Site d)) = 1 := by
    rw [e]
    refine h.trans ?_
    rw [volume_pi_pi]
    norm_num
  rw [measureReal_def, h', ENNReal.toReal_one]

/-- The constant in the comparison of a site with its cube. -/
private noncomputable def bnd (d : ℕ) : ℝ :=
  (Real.exp (d + 1) + 2 ^ (d + 1) + 1) * (Real.sqrt d + 1) ^ (d + 3)

/-- The difference of one term and the term at a point of its cube. -/
private lemma term_sub_le (hd : 1 ≤ d) {x : Site d} (hx : x ≠ 0) {t : V d} (ht : t ∈ cube 0)
    {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ‖term d z (euclNorm x) - term d z ‖pt x + t‖‖
      ≤ bnd d * euclNorm x ^ (-((d : ℝ) + 1 / 2)) := by
  set r := euclNorm x with hrdef
  set r' := ‖pt x + t‖ with hr'def
  set S := Real.sqrt d with hS
  have hr1 : 1 ≤ r := WalkShells.one_le_euclNorm hx
  have hr : 0 < r := lt_of_lt_of_le one_pos hr1
  have hr' : 1 / 2 ≤ r' := half_le_norm hx ht
  have hr'0 : 0 < r' := lt_of_lt_of_le (by norm_num) hr'
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans hz.le)
  have hrr : |r' - r| ≤ S / 2 := by
    have h := abs_norm_sub_norm_le (pt x + t) (pt x)
    rw [add_sub_cancel_left, norm_pt] at h
    exact h.trans (norm_cube_zero ht)
  have hS1 : 1 ≤ S + 1 := by linarith
  have hpow0 : 0 ≤ r ^ (-((d : ℝ) + 1 / 2)) := Real.rpow_nonneg hr.le _
  by_cases hsmall : r ≤ S
  · have h1 : ‖term d z r‖ ≤ 1 := by
      rw [norm_term z hr]
      exact Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith [hre.1])
    have h2 : ‖term d z r'‖ ≤ 2 ^ (d + 1) := by
      rw [norm_term z hr'0]
      refine (Real.rpow_le_rpow_of_nonpos (by norm_num) hr' (by linarith [hre.1])).trans ?_
      rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg,
        ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      push_cast
      linarith [hre.2]
    have h3 : 1 ≤ (S + 1) ^ (d + 3) * r ^ (-((d : ℝ) + 1 / 2)) := by
      have h4 : r ^ ((d : ℝ) + 1 / 2) ≤ (S + 1) ^ (d + 3) := by
        refine (Real.rpow_le_rpow hr.le (show r ≤ S + 1 by linarith) (by positivity)).trans ?_
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hS1 ?_
        push_cast
        linarith
      rw [Real.rpow_neg hr.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hr _)]
      exact h4
    have h5 : (2 : ℝ) ^ (d + 1) + 1 ≤ Real.exp (d + 1) + 2 ^ (d + 1) + 1 := by
      linarith [Real.exp_nonneg ((d : ℝ) + 1)]
    refine (norm_sub_le _ _).trans ?_
    calc ‖term d z r‖ + ‖term d z r'‖ ≤ (2 ^ (d + 1) + 1) * 1 := by linarith
      _ ≤ (Real.exp (d + 1) + 2 ^ (d + 1) + 1)
            * ((S + 1) ^ (d + 3) * r ^ (-((d : ℝ) + 1 / 2))) :=
          mul_le_mul h5 h3 zero_le_one (by positivity)
      _ = bnd d * r ^ (-((d : ℝ) + 1 / 2)) := by rw [bnd, mul_assoc]
  · have hbig : S < r := not_le.1 hsmall
    set L := Real.log r' - Real.log r with hL
    set ζ : ℂ := -((d : ℂ) + z) * (L : ℂ) with hζ
    have e : term d z r - term d z r' = -(term d z r * (Complex.exp ζ - 1)) := by
      have : term d z r' = term d z r * Complex.exp ζ := by
        rw [term, term, ← Complex.exp_add, hζ, hL]
        congr 1
        push_cast
        ring
      rw [this]
      ring
    set q := r' / r with hq
    have hq1 : |q - 1| ≤ S / 2 / r := by
      rw [hq, div_sub_one hr.ne', abs_div, abs_of_pos hr]
      exact div_le_div_of_nonneg_right hrr hr.le
    have hq2 : S / 2 / r ≤ 1 / 2 := by
      rw [div_le_iff₀ hr]
      linarith
    have hqhalf : 1 / 2 ≤ q := by linarith [(abs_le.1 (hq1.trans hq2)).1]
    have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hqhalf
    have hLq : L = Real.log q := by rw [hq, Real.log_div hr'0.ne' hr.ne', hL]
    have hLb : |L| ≤ 2 * |q - 1| := by
      rw [hLq, abs_le]
      have h1 := Real.log_le_sub_one_of_pos hq0
      have h2 := Real.one_sub_inv_le_log_of_pos hq0
      have h3 : -(2 * |q - 1|) ≤ 1 - q⁻¹ := by
        have h4 : q⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hq0 two_pos]
          linarith
        have h5 : 1 - q⁻¹ = (q - 1) * q⁻¹ := by
          rw [sub_mul, mul_inv_cancel₀ hq0.ne', one_mul]
        have h6 : 0 ≤ q⁻¹ := inv_nonneg.2 hq0.le
        rw [h5]
        nlinarith [neg_abs_le (q - 1), abs_nonneg (q - 1)]
      exact ⟨h3.trans h2, by linarith [le_abs_self (q - 1), abs_nonneg (q - 1)]⟩
    have hL1 : |L| ≤ S / r := by
      refine hLb.trans ((mul_le_mul_of_nonneg_left hq1 zero_le_two).trans (le_of_eq ?_))
      ring
    have hL2 : |L| ≤ 1 := hLb.trans (by linarith [hq1.trans hq2])
    have hnd : ‖-((d : ℂ) + z)‖ ≤ (d : ℝ) + 1 / 2 := by
      rw [norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_natCast]
      linarith
    have hζn : ‖ζ‖ = ‖-((d : ℂ) + z)‖ * |L| := by
      rw [hζ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hζ1 : ‖ζ‖ ≤ ((d : ℝ) + 1 / 2) * (S / r) := by
      rw [hζn]
      exact mul_le_mul hnd hL1 (abs_nonneg _) (by positivity)
    have hζ2 : ‖ζ‖ ≤ (d : ℝ) + 1 := by
      rw [hζn]
      refine (mul_le_mul hnd hL2 (abs_nonneg _) (by positivity)).trans ?_
      linarith
    have hexp : ‖Complex.exp ζ - 1‖ ≤ ((d : ℝ) + 1 / 2) * (S / r) * Real.exp (d + 1) := by
      have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ζ 1
      rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one] at h
      exact h.trans (mul_le_mul hζ1 (Real.exp_le_exp.2 hζ2) (Real.exp_nonneg _) (by positivity))
    have ht1 : ‖term d z r‖ ≤ r ^ (-((d : ℝ) - 1 / 2)) := by
      rw [norm_term z hr]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith [hre.1])
    have hpow : r ^ (-((d : ℝ) - 1 / 2)) * r⁻¹ = r ^ (-((d : ℝ) + 1 / 2)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr]
      congr 1
      ring
    have hpoly : ((d : ℝ) + 1 / 2) * S ≤ (S + 1) ^ (d + 3) := by
      have h1 : (S + 1) ^ 3 ≤ (S + 1) ^ (d + 3) := pow_le_pow_right₀ hS1 (by omega)
      have h2 : S ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
      nlinarith [pow_nonneg hS0 3, sq_nonneg S]
    rw [e, norm_neg, norm_mul]
    refine (mul_le_mul ht1 hexp (norm_nonneg _) (Real.rpow_nonneg hr.le _)).trans ?_
    calc r ^ (-((d : ℝ) - 1 / 2)) * (((d : ℝ) + 1 / 2) * (S / r) * Real.exp (d + 1))
        = Real.exp (d + 1) * (((d : ℝ) + 1 / 2) * S)
            * (r ^ (-((d : ℝ) - 1 / 2)) * r⁻¹) := by rw [div_eq_mul_inv]; ring
      _ ≤ (Real.exp (d + 1) + 2 ^ (d + 1) + 1) * (S + 1) ^ (d + 3)
            * r ^ (-((d : ℝ) + 1 / 2)) := by
          rw [hpow]
          refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hpoly (by positivity) (by positivity))
            hpow0
          linarith [pow_nonneg (zero_le_two (α := ℝ)) (d + 1)]
      _ = bnd d * r ^ (-((d : ℝ) + 1 / 2)) := by rw [bnd]

private lemma norm_diff_le (hd : 1 ≤ d) (x : Site d) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ‖diff d x z‖ ≤ bnd d * weight (1 / 2) x := by
  unfold diff
  split_ifs with hx
  · simp [weight, hx]
  rw [WalkShells.weight_of_ne hx]
  have hv := volume_real_cube_zero (d := d)
  have hfin := volume_cube_zero (d := d)
  have : IsFiniteMeasure (volume.restrict (cube (0 : Site d))) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have e : term d z (euclNorm x) - ∫ t in cube (0 : Site d), term d z ‖pt x + t‖
      = ∫ t in cube (0 : Site d), (term d z (euclNorm x) - term d z ‖pt x + t‖) := by
    rw [integral_sub (integrable_const _), setIntegral_const, hv, one_smul]
    exact integrableOn_term z hfin (measurableSet_cube 0) (by fun_prop) fun t ht => log_cube hx ht
  rw [e]
  refine (norm_setIntegral_le_of_norm_le_const hfin fun t ht => term_sub_le hd hx ht hz).trans ?_
  rw [hv, mul_one]

/-! ## The integrals -/

/-- The integral over the outside of the unit ball. -/
private lemma integral_outside (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∫ y in (Metric.ball (0 : V d) 1)ᶜ, term d α ‖y‖
      = ((d * volume.real (Metric.ball (0 : V d) 1) / α : ℝ) : ℂ) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 hd
  set f : ℝ → ℝ := (Set.Ici (1 : ℝ)).indicator fun r => r ^ (-((d : ℝ) + α)) with hf
  have e : ∀ y : V d, (Metric.ball (0 : V d) 1)ᶜ.indicator (fun y => term d α ‖y‖) y
      = ((f ‖y‖ : ℝ) : ℂ) := by
    intro y
    have hm : y ∈ (Metric.ball (0 : V d) 1)ᶜ ↔ ‖y‖ ∈ Set.Ici (1 : ℝ) := by
      simp
    by_cases h : ‖y‖ ∈ Set.Ici (1 : ℝ)
    · rw [Set.indicator_of_mem (hm.2 h), hf, Set.indicator_of_mem h,
        term_ofReal (lt_of_lt_of_le one_pos h)]
    · rw [Set.indicator_of_notMem (mt hm.1 h), hf, Set.indicator_of_notMem h, Complex.ofReal_zero]
  have hr : ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) • f r = 1 / α := by
    have e1 : ∀ r : ℝ, r ^ (d - 1) • f r
        = (Set.Ici (1 : ℝ)).indicator (fun r => r ^ (-1 - α)) r := by
      intro r
      by_cases h : r ∈ Set.Ici (1 : ℝ)
      · rw [hf, Set.indicator_of_mem h, Set.indicator_of_mem h, smul_eq_mul]
        have h0 : 0 < r := lt_of_lt_of_le one_pos h
        rw [WalkShells.pow_mul_rpow h0 hd, one_div, ← Real.rpow_neg h0.le]
        congr 1
        ring
      · rw [hf, Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero]
    simp only [e1]
    have e2 : Set.Ioi (0 : ℝ) ∩ Set.Ici 1 = Set.Ici 1 :=
      Set.inter_eq_right.2 fun r hr => Set.mem_Ioi.2 (lt_of_lt_of_le one_pos hr)
    rw [setIntegral_indicator measurableSet_Ici, e2, integral_Ici_eq_integral_Ioi,
      integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
      show -1 - α + 1 = -α by ring, neg_div_neg_eq]
  rw [← integral_indicator measurableSet_ball.compl]
  simp only [e]
  rw [integral_complex_ofReal, integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin, hr]
  congr 1
  rw [nsmul_eq_mul, smul_eq_mul]
  ring

/-- The part of the integral near the origin. -/
private noncomputable def near (d : ℕ) (z : ℂ) : ℂ :=
  (∫ y in Metric.ball (0 : V d) 1 \ cube 0, term d z ‖y‖)
    - ∫ y in cube (0 : Site d) \ Metric.ball (0 : V d) 1, term d z ‖y‖

private lemma log_in (y : V d) (hy : y ∈ Metric.ball (0 : V d) 1 \ cube 0) :
    0 < ‖y‖ ∧ |Real.log ‖y‖| ≤ Real.log 2 := by
  have h1 := half_le_norm_of_not_mem hy.2
  have h0 : 0 < ‖y‖ := lt_of_lt_of_le (by norm_num) h1
  have h2 : ‖y‖ ≤ 1 := (mem_ball_zero_iff.1 hy.1).le
  have h3 : Real.log (1 / 2) ≤ Real.log ‖y‖ := Real.log_le_log (by norm_num) h1
  rw [one_div, Real.log_inv] at h3
  have h4 := Real.log_nonpos h0.le h2
  have h5 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  exact ⟨h0, abs_le.2 ⟨h3, by linarith⟩⟩

private lemma log_out (y : V d) (hy : y ∈ cube (0 : Site d) \ Metric.ball (0 : V d) 1) :
    0 < ‖y‖ ∧ |Real.log ‖y‖| ≤ Real.sqrt d := by
  have h1 : 1 ≤ ‖y‖ := by simpa using hy.2
  have h2 := norm_cube_zero hy.1
  have h0 : 0 < ‖y‖ := lt_of_lt_of_le one_pos h1
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  exact ⟨h0, (Real.log_le_self h0.le).trans (by linarith [Real.sqrt_nonneg (d : ℝ)])⟩

private lemma differentiable_near : Differentiable ℂ (near d) := by
  refine Differentiable.sub ?_ ?_
  · exact differentiable_integral_term (lt_of_le_of_lt (measure_mono Set.sdiff_subset)
      measure_ball_lt_top) (measurableSet_ball.diff (measurableSet_cube 0)) measurable_norm
      (Real.log_nonneg one_le_two) log_in
  · exact differentiable_integral_term (lt_of_le_of_lt (measure_mono Set.sdiff_subset)
      (volume_cube_zero)) ((measurableSet_cube 0).diff measurableSet_ball) measurable_norm
      (Real.sqrt_nonneg _) log_out

/-! ## The sum of the weights -/

private lemma sum_eq (hd : 1 ≤ d) (hmass : ∀ α : ℝ, 0 < α → Summable fun x : Site d => weight α x)
    {α : ℝ} (hα : 0 < α) :
    ((∑' x : Site d, weight α x : ℝ) : ℂ)
      = ((d * volume.real (Metric.ball (0 : V d) 1) / α : ℝ) : ℂ)
        + ((∑' x : Site d, diff d x α) + near d α) := by
  set g : V d → ℂ := fun y => term d α ‖y‖ with hg
  set B := Metric.ball (0 : V d) 1 with hB
  set Q := cube (0 : Site d) with hQ
  have hBm : MeasurableSet B := measurableSet_ball
  have hQm : MeasurableSet Q := measurableSet_cube 0
  have hin : Integrable ((B \ Q).indicator g) :=
    (integrable_indicator_iff (hBm.diff hQm)).2 (integrableOn_term (α : ℂ)
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top) (hBm.diff hQm)
      measurable_norm log_in)
  have hout : Integrable ((Q \ B).indicator g) :=
    (integrable_indicator_iff (hQm.diff hBm)).2 (integrableOn_term (α : ℂ)
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (volume_cube_zero)) (hQm.diff hBm)
      measurable_norm log_out)
  have hfar : Integrable (Bᶜ.indicator g) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_indicator hBm.compl, hg, hB, integral_outside hd hα]
    have hv : 0 < volume.real (Metric.ball (0 : V d) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
    have : (0 : ℝ) < d := by exact_mod_cast hd
    exact Complex.ofReal_ne_zero.2 (by positivity)
  have hsplit : Qᶜ.indicator g
      = fun y => Bᶜ.indicator g y + (B \ Q).indicator g y - (Q \ B).indicator g y := by
    funext y
    by_cases h1 : y ∈ B <;> by_cases h2 : y ∈ Q <;> simp [Set.indicator, h1, h2]
  have hint : Integrable (Qᶜ.indicator g) := by
    rw [hsplit]
    exact (hfar.add hin).sub hout
  have htot : ∫ y, Qᶜ.indicator g y
      = ((d * volume.real B / α : ℝ) : ℂ) + near d α := by
    have h1 : ∫ y, Bᶜ.indicator g y = ((d * volume.real B / α : ℝ) : ℂ) := by
      rw [integral_indicator hBm.compl]
      exact integral_outside hd hα
    have h2 : (∫ y, (B \ Q).indicator g y) - ∫ y, (Q \ B).indicator g y = near d α := by
      rw [integral_indicator (hBm.diff hQm), integral_indicator (hQm.diff hBm)]
      rfl
    rw [hsplit, ← h1, ← h2, integral_sub (hfar.fun_add hin) hout, integral_add hfar hin]
    ring
  have hsum : HasSum (fun x : Site d => ∫ y in cube x, Qᶜ.indicator g y)
      (∫ y, Qᶜ.indicator g y) := by
    have h := hasSum_integral_iUnion (μ := volume) (f := Qᶜ.indicator g)
      (fun x : Site d => measurableSet_cube x) pairwise_cube hint.integrableOn
    rwa [iUnion_cube, setIntegral_univ] at h
  have hsite : ∀ x : Site d, (∫ y in cube x, Qᶜ.indicator g y) + diff d x α
      = ((weight α x : ℝ) : ℂ) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [setIntegral_congr_fun hQm (g := fun _ => (0 : ℂ))
        (fun y hy => Set.indicator_of_notMem (by simpa using hy) g)]
      simp [diff, weight]
    have hmem : ∀ t ∈ Q, pt x + t ∈ Qᶜ := by
      intro t ht h
      have h1 : pt x + t ∈ cube x := (add_mem_cube x t).2 ht
      exact Set.disjoint_left.1 (pairwise_cube hx) h1 h
    have e : ∫ y in cube x, Qᶜ.indicator g y = ∫ t in Q, term d α ‖pt x + t‖ := by
      rw [← integral_indicator (measurableSet_cube x), ← integral_indicator hQm,
        ← integral_add_left_eq_self (μ := volume) ((cube x).indicator (Qᶜ.indicator g)) (pt x)]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      by_cases ht : t ∈ Q
      · simp only [Set.indicator_of_mem ((add_mem_cube x t).2 ht), Set.indicator_of_mem ht,
          Set.indicator_of_mem (hmem t ht)]
        rfl
      · simp only [Set.indicator_of_notMem (mt (add_mem_cube x t).1 ht),
          Set.indicator_of_notMem ht]
    have hr : 0 < euclNorm x := lt_of_lt_of_le one_pos (WalkShells.one_le_euclNorm hx)
    rw [e, diff, ite_eq_right hx, WalkShells.weight_of_ne hx, term_ofReal hr, hQ]
    ring
  have hw : HasSum (fun x : Site d => ((weight α x : ℝ) : ℂ))
      ((∑' x : Site d, weight α x : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.2 (hmass α hα).hasSum
  have hdiff : HasSum (fun x : Site d => diff d x α)
      (((∑' x : Site d, weight α x : ℝ) : ℂ) - ∫ y, Qᶜ.indicator g y) := by
    have h := hw.sub hsum
    refine h.congr_fun fun x => ?_
    rw [← hsite x]
    ring
  rw [hdiff.tsum_eq, htot]
  ring

/-! ## The inverse -/

theorem EpsAnalyticPiece_holds : EpsAnalyticPiece := by
  intro d hd
  have hmass := (WalkMassPiece_holds d hd).1
  set σ : ℝ := d * volume.real (Metric.ball (0 : V d) 1) with hσ
  have hσ0 : 0 < σ := by
    have hv : 0 < volume.real (Metric.ball (0 : V d) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ0.ne'
  set R : Set ℂ := Metric.ball 0 (1 / 2) with hR
  set G : ℂ → ℂ := fun z => (∑' x : Site d, diff d x z) + near d z with hG
  have hGd : DifferentiableOn ℂ G R := by
    refine DifferentiableOn.add ?_ differentiable_near.differentiableOn
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((hmass (1 / 2) (by norm_num)).mul_left
        (bnd d))
      (fun x => (differentiable_diff x).differentiableOn) Metric.isOpen_ball fun x z hz => ?_
    exact norm_diff_le hd x (mem_ball_zero_iff.1 hz)
  set D : ℂ → ℂ := fun z => (σ : ℂ) + z * G z with hD
  have hDd : DifferentiableOn ℂ D R :=
    (differentiableOn_const _).add (differentiableOn_id.mul hGd)
  have hR0 : R ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ (by norm_num)
  have hD0 : D 0 = σ := by simp [hD]
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), D z ≠ 0 ∧ z ∈ R := by
    refine Filter.Eventually.and ?_ hR0
    exact (hDd.differentiableAt hR0).continuousAt.eventually_ne (by rwa [hD0])
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hne
  refine ⟨ρ, hρ, fun z => z / D z, ?_, ?_, ?_, ?_⟩
  · refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
    exact differentiableOn_id.div (hDd.mono fun z hz => (hball z hz).2) fun z hz => (hball z hz).1
  · simp
  · have h := (hasDerivAt_id (0 : ℂ)).fun_div (hDd.differentiableAt hR0).hasDerivAt
      (by rwa [hD0])
    have e : (1 * D 0 - id 0 * deriv D 0) / D 0 ^ 2 = (σ : ℂ)⁻¹ := by
      rw [hD0, id_eq, zero_mul, sub_zero, one_mul, sq, div_mul_cancel_left₀ hσc]
    rw [e] at h
    exact h.deriv
  · intro α hα
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα.1.ne'
    have h := sum_eq hd hmass hα.1
    rw [← hσ] at h
    unfold eps
    rw [Complex.ofReal_inv, h, Complex.ofReal_div]
    have e : (σ : ℂ) / α + G α = D α / α := by
      rw [hD]
      field_simp
    change _ = ((σ : ℂ) / α + G α)⁻¹
    rw [e, inv_div]

end ArwLongrange.StageB
