/-
The variance of the membrane field on tests of integral zero (l.1812-1820).  On such a
test `φ`, the sum of the scale field and the pinned field is centred Gaussian with the
membrane covariance with `ν = ν_*`.

The integral of a continuous Gaussian field against `φ` is the limit of finite sums, so it
is Gaussian.  With `K(r) = ∫∫ κ(e^r (x-y)) φ(x) φ(y)`, the scale field up to time `l`
contributes `∫_0^l K`, and the pinned field contributes `∫_{-∞}^0 K`, because `∫ φ = 0`.
The Fourier representation of `κ` gives the integral of `K` over the line.
-/
import D4.Stage2.Large
import LatticeProb.Gauss.Limit
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap FourierTransform RealInnerProductSpace

namespace D4

/-! ### Finite sums for the integral of a continuous function -/

/-- The point of the dyadic lattice with index `k`. -/
noncomputable def Q2_variance_pt (n : ℕ) (k : Fin 4 → ℤ) : E4 :=
  WithLp.toLp 2 fun i => (k i : ℝ) / 2 ^ n

/-- The index of the dyadic cell of `x`. -/
noncomputable def Q2_variance_ix (n : ℕ) (x : E4) : Fin 4 → ℤ := fun i => ⌊2 ^ n * x i⌋

/-- The indices of the cells which meet the ball of radius `R`. -/
noncomputable def Q2_variance_set (R : ℝ) (n : ℕ) : Finset (Fin 4 → ℤ) :=
  Finset.Icc (fun _ => ⌊-(2 ^ n * R)⌋) (fun _ => ⌊2 ^ n * R⌋)

/-- The integral of `g` over one cell. -/
noncomputable def Q2_variance_coef (g : E4 → ℝ) (n : ℕ) (k : Fin 4 → ℤ) : ℝ :=
  ∫ x, Set.indicator {x | Q2_variance_ix n x = k} g x

lemma Q2_variance_ix_meas (n : ℕ) : Measurable (Q2_variance_ix n) := by
  refine Measurable.of_eval fun i => Int.measurable_floor.comp ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).const_mul _).measurable

lemma Q2_variance_coord (n : ℕ) (x : E4) (i : Fin 4) :
    |Q2_variance_pt n (Q2_variance_ix n x) i - x i| ≤ (1 / 2 : ℝ) ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have e : Q2_variance_pt n (Q2_variance_ix n x) i = (⌊2 ^ n * x i⌋ : ℝ) / 2 ^ n := rfl
  have e' : (⌊2 ^ n * x i⌋ : ℝ) / 2 ^ n - x i = -(Int.fract (2 ^ n * x i) / 2 ^ n) := by
    rw [Int.fract]
    field_simp
    ring
  rw [e, e', abs_neg, abs_of_nonneg (div_nonneg (Int.fract_nonneg _) h2.le), div_pow, one_pow]
  exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le h2.le

lemma Q2_variance_tendsto_pt (x : E4) :
    Tendsto (fun n => Q2_variance_pt n (Q2_variance_ix n x)) atTop (𝓝 x) := by
  have h : Tendsto (fun n => fun i => Q2_variance_pt n (Q2_variance_ix n x) i) atTop
      (𝓝 fun i => x i) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)))
    rw [Real.norm_eq_abs]
    exact Q2_variance_coord n x i
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).tendsto _).comp h

lemma Q2_variance_norm_pt (n : ℕ) (x : E4) :
    ‖Q2_variance_pt n (Q2_variance_ix n x)‖ ≤ ‖x‖ + 2 := by
  have h : ‖Q2_variance_pt n (Q2_variance_ix n x) - x‖ ≤ 2 := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have h1 : ∀ i : Fin 4, ‖(Q2_variance_pt n (Q2_variance_ix n x) - x) i‖ ^ 2 ≤ 1 := by
      intro i
      have := (Q2_variance_coord n x i).trans (pow_le_one₀ (by norm_num) (by norm_num))
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) this
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    norm_num
  have := norm_le_norm_add_norm_sub' (Q2_variance_pt n (Q2_variance_ix n x)) x
  linarith

lemma Q2_variance_mem (R : ℝ) (n : ℕ) (x : E4) (hx : ‖x‖ ≤ R) :
    Q2_variance_ix n x ∈ Q2_variance_set R n := by
  have h : ∀ i, |2 ^ n * x i| ≤ 2 ^ n * R := by
    intro i
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ n)]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hx) (by positivity)
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le x i
  exact Finset.mem_Icc.2 ⟨fun i => Int.floor_le_floor (abs_le.1 (h i)).1,
    fun i => Int.floor_le_floor (abs_le.1 (h i)).2⟩

/-- On the support of `g` the value at the cell point is a finite sum over the cells. -/
lemma Q2_variance_step {g : E4 → ℝ} {R : ℝ} (hR : ∀ x, g x ≠ 0 → ‖x‖ ≤ R) (n : ℕ)
    (w : (Fin 4 → ℤ) → ℝ) (x : E4) :
    w (Q2_variance_ix n x) * g x =
      ∑ k ∈ Q2_variance_set R n, w k * Set.indicator {x | Q2_variance_ix n x = k} g x := by
  by_cases hg : g x = 0
  · simp [hg, Set.indicator_apply]
  rw [Finset.sum_eq_single (Q2_variance_ix n x)]
  · rw [Set.indicator_of_mem (by exact rfl)]
  · intro k _ hk
    rw [Set.indicator_of_notMem (by exact fun h => hk h.symm), mul_zero]
  · exact fun h => absurd (Q2_variance_mem R n x (hR x hg)) h

lemma Q2_variance_cell_int {g : E4 → ℝ} (hg : Integrable g) (n : ℕ) (k : Fin 4 → ℤ) :
    Integrable (Set.indicator {x | Q2_variance_ix n x = k} g) :=
  hg.indicator (Q2_variance_ix_meas n (measurableSet_singleton k))

/-- The finite sums converge to the integral. -/
lemma Q2_variance_sum_tendsto {g : E4 → ℝ} (hg : Integrable g) {R : ℝ}
    (hR : ∀ x, g x ≠ 0 → ‖x‖ ≤ R) (w : E4 → ℝ) (hw : Continuous w) :
    Tendsto (fun n => ∑ k ∈ Q2_variance_set R n,
      Q2_variance_coef g n k * w (Q2_variance_pt n k)) atTop (𝓝 (∫ x, w x * g x)) := by
  have e : ∀ n, ∑ k ∈ Q2_variance_set R n, Q2_variance_coef g n k * w (Q2_variance_pt n k) =
      ∫ x, w (Q2_variance_pt n (Q2_variance_ix n x)) * g x := by
    intro n
    rw [integral_congr_ae (ae_of_all _ fun x => Q2_variance_step hR n
      (fun k => w (Q2_variance_pt n k)) x),
      integral_finsetSum _ fun k _ => (Q2_variance_cell_int hg n k).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, mul_comm]
    rfl
  simp_rw [e]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E4) (R + 2)).exists_bound_of_continuousOn
    hw.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun x => M * |g x|) (fun n => ?_)
    (hg.abs.const_mul M) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · have hm : Measurable fun x => w (Q2_variance_pt n (Q2_variance_ix n x)) :=
      (Measurable.of_discrete (f := fun k => w (Q2_variance_pt n k))).comp
        (Q2_variance_ix_meas n)
    exact hm.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · by_cases h0 : g x = 0
    · simp [h0]
    rw [norm_mul, Real.norm_eq_abs (g x)]
    refine mul_le_mul_of_nonneg_right (hM _ ?_) (abs_nonneg _)
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [Q2_variance_norm_pt n x, hR x h0]
  · exact ((hw.tendsto x).comp (Q2_variance_tendsto_pt x)).mul_const _

/-- The same for a continuous function of two variables. -/
lemma Q2_variance_sum_tendsto2 {g : E4 → ℝ} (hg : Integrable g) {R : ℝ}
    (hR : ∀ x, g x ≠ 0 → ‖x‖ ≤ R) (C : E4 → E4 → ℝ) (hC : Continuous fun p : E4 × E4 => C p.1 p.2) :
    Tendsto (fun n => ∑ k ∈ Q2_variance_set R n, ∑ l ∈ Q2_variance_set R n,
      Q2_variance_coef g n k * Q2_variance_coef g n l *
        C (Q2_variance_pt n k) (Q2_variance_pt n l)) atTop
      (𝓝 (∫ p : E4 × E4, C p.1 p.2 * (g p.1 * g p.2))) := by
  have hgg : Integrable (fun p : E4 × E4 => g p.1 * g p.2) := hg.mul_prod hg
  have e : ∀ n, ∑ k ∈ Q2_variance_set R n, ∑ l ∈ Q2_variance_set R n,
      Q2_variance_coef g n k * Q2_variance_coef g n l *
        C (Q2_variance_pt n k) (Q2_variance_pt n l) =
      ∫ p : E4 × E4, C (Q2_variance_pt n (Q2_variance_ix n p.1))
        (Q2_variance_pt n (Q2_variance_ix n p.2)) * (g p.1 * g p.2) := by
    intro n
    have hs : ∀ p : E4 × E4, C (Q2_variance_pt n (Q2_variance_ix n p.1))
        (Q2_variance_pt n (Q2_variance_ix n p.2)) * (g p.1 * g p.2) =
        ∑ k ∈ Q2_variance_set R n, ∑ l ∈ Q2_variance_set R n,
          C (Q2_variance_pt n k) (Q2_variance_pt n l) *
            (Set.indicator {x | Q2_variance_ix n x = k} g p.1 *
              Set.indicator {x | Q2_variance_ix n x = l} g p.2) := by
      intro p
      have h1 := Q2_variance_step hR n (fun k => ∑ l ∈ Q2_variance_set R n,
        C (Q2_variance_pt n k) (Q2_variance_pt n l) *
          Set.indicator {x | Q2_variance_ix n x = l} g p.2) p.1
      have h2 := Q2_variance_step hR n (fun l =>
        C (Q2_variance_pt n (Q2_variance_ix n p.1)) (Q2_variance_pt n l)) p.2
      calc _ = (C (Q2_variance_pt n (Q2_variance_ix n p.1))
              (Q2_variance_pt n (Q2_variance_ix n p.2)) * g p.2) * g p.1 := by ring
        _ = _ := by
          rw [h2, h1]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
    have hi : ∀ k l, Integrable (fun p : E4 × E4 =>
        C (Q2_variance_pt n k) (Q2_variance_pt n l) *
          (Set.indicator {x | Q2_variance_ix n x = k} g p.1 *
            Set.indicator {x | Q2_variance_ix n x = l} g p.2)) := fun k l =>
      ((Q2_variance_cell_int hg n k).mul_prod (Q2_variance_cell_int hg n l)).const_mul _
    rw [integral_congr_ae (ae_of_all _ hs),
      integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => hi k l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul, mul_comm]
    rfl
  simp_rw [e]
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : E4) (R + 2)).prod
    (isCompact_closedBall (0 : E4) (R + 2))).exists_bound_of_continuousOn hC.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun p => M * |g p.1 * g p.2|) (fun n => ?_)
    (hgg.abs.const_mul M) (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
  · have hm : Measurable fun p : E4 × E4 => C (Q2_variance_pt n (Q2_variance_ix n p.1))
        (Q2_variance_pt n (Q2_variance_ix n p.2)) :=
      (Measurable.of_discrete (f := fun q : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
          C (Q2_variance_pt n q.1) (Q2_variance_pt n q.2))).comp
        (((Q2_variance_ix_meas n).comp measurable_fst).prodMk
          ((Q2_variance_ix_meas n).comp measurable_snd))
    exact hm.aestronglyMeasurable.mul hgg.aestronglyMeasurable
  · by_cases h0 : g p.1 * g p.2 = 0
    · simp [h0]
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
    rw [norm_mul, Real.norm_eq_abs (g p.1 * g p.2)]
    refine mul_le_mul_of_nonneg_right
      (hM (Q2_variance_pt n (Q2_variance_ix n p.1), Q2_variance_pt n (Q2_variance_ix n p.2))
        ⟨?_, ?_⟩) (abs_nonneg _)
    · rw [Metric.mem_closedBall, dist_zero_right]
      linarith [Q2_variance_norm_pt n p.1, hR _ h1]
    · rw [Metric.mem_closedBall, dist_zero_right]
      linarith [Q2_variance_norm_pt n p.2, hR _ h2]
  · exact ((hC.tendsto p).comp ((Q2_variance_tendsto_pt p.1).prodMk_nhds
      (Q2_variance_tendsto_pt p.2))).mul_const _

/-! ### Gaussianity of the finite sums -/

lemma Q2_variance_gauss {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (W : E4 → Ω → ℝ) (hW : IsGaussianProcess W P)
    (h0 : ∀ x, ∫ ω, W x ω ∂P = 0) (C : E4 → E4 → ℝ)
    (hC : ∀ x y, ∫ ω, W x ω * W y ω ∂P = C x y) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (p : ι → E4) :
    P.map (fun ω => ∑ k ∈ s, c k * W (p k) ω) =
        gaussianReal 0 (∑ k ∈ s, ∑ l ∈ s, c k * c l * C (p k) (p l)).toNNReal ∧
      0 ≤ ∑ k ∈ s, ∑ l ∈ s, c k * c l * C (p k) (p l) := by
  have h2 : ∀ x, MemLp (W x) 2 P := fun x => (hW.hasGaussianLaw_eval x).memLp_two
  have hS : HasGaussianLaw (fun ω => ∑ k ∈ s, c k * W (p k) ω) P := by
    have h := (hW.comp_right p).hasGaussianLaw s
    have h' := h.map_fun (∑ k : s, c k • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : s => ℝ) k)
    have e : (fun ω => (∑ k : s, c k • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : s => ℝ) k) fun i : s => W (p i) ω) =
        fun ω => ∑ k ∈ s, c k * W (p k) ω := by
      funext ω
      rw [sum_apply, ← Finset.sum_coe_sort s (fun k => c k * W (p k) ω)]
      rfl
    exact (congrArg (HasGaussianLaw · P) e).mp h'
  have hm : ∫ ω, ∑ k ∈ s, c k * W (p k) ω ∂P = 0 := by
    rw [integral_finsetSum _ fun k _ => ((h2 (p k)).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun k _ => by rw [integral_const_mul, h0, mul_zero]
  have hsq : ∫ ω, (∑ k ∈ s, c k * W (p k) ω) ^ 2 ∂P =
      ∑ k ∈ s, ∑ l ∈ s, c k * c l * C (p k) (p l) := by
    have e : ∀ ω, (∑ k ∈ s, c k * W (p k) ω) ^ 2 =
        ∑ k ∈ s, ∑ l ∈ s, c k * c l * (W (p k) ω * W (p l) ω) := by
      intro ω
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hi : ∀ k l, Integrable (fun ω => c k * c l * (W (p k) ω * W (p l) ω)) P :=
      fun k l => ((h2 (p k)).integrable_mul (h2 (p l))).const_mul _
    simp_rw [e]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => hi k l]
    exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul, hC]
  refine ⟨?_, hsq ▸ integral_nonneg fun ω => sq_nonneg _⟩
  rw [hS.map_eq_gaussianReal, hm, variance_of_integral_eq_zero hS.memLp_two.aemeasurable hm,
    hsq]

/-! ### The Fourier side -/

/-- The kernel `χ(|ξ|/2)` is integrable on `ℝ^4`. -/
lemma Q2_variance_chi_int (χ : 𝓢(ℝ, ℝ)) :
    Integrable (fun ξ : E4 => χ (‖ξ‖ / 2)) := by
  obtain ⟨C0, _, h0⟩ := χ.decay 0 0
  obtain ⟨C6, _, h6⟩ := χ.decay 6 0
  have hb : Integrable (fun ξ : E4 => (C0 + 64 * C6) * 32 * (1 + ‖ξ‖) ^ (-(6 : ℝ))) := by
    refine (integrable_one_add_norm ?_).const_mul _
    rw [finrank_euclideanSpace_fin]; norm_num
  refine hb.mono' (χ.continuous.comp (continuous_norm.div_const 2)).aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  have ha := h0 (‖ξ‖ / 2)
  have hc := h6 (‖ξ‖ / 2)
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at ha hc
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ξ‖ / 2), div_pow] at hc
  have h1 : (1 + ‖ξ‖) ^ 6 ≤ 32 * (1 + ‖ξ‖ ^ 6) := by
    have := add_pow_le (zero_le_one (α := ℝ)) (norm_nonneg ξ) 6
    norm_num at this ⊢
    exact this
  have h2 : (1 + ‖ξ‖ ^ 6) * ‖χ (‖ξ‖ / 2)‖ ≤ C0 + 64 * C6 := by
    have e : ‖ξ‖ ^ 6 * ‖χ (‖ξ‖ / 2)‖ = 64 * (‖ξ‖ ^ 6 / 2 ^ 6 * ‖χ (‖ξ‖ / 2)‖) := by ring
    rw [add_mul, one_mul, e]
    exact add_le_add ha (mul_le_mul_of_nonneg_left hc (by norm_num))
  have h3 : (1 + ‖ξ‖) ^ 6 * ‖χ (‖ξ‖ / 2)‖ ≤ (C0 + 64 * C6) * 32 := by
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
    rw [mul_assoc, mul_comm (C0 + 64 * C6)]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have h4 : (0 : ℝ) < (1 + ‖ξ‖) ^ 6 := by positivity
  rw [Real.rpow_neg (by positivity), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ h4, mul_comm]
  exact h3

/-- `I_4 > 0`. -/
lemma Q2_variance_moment_pos {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) : 0 < moment χ 4 := by
  obtain ⟨t, ht, hχt⟩ : ∃ t : ℝ, 0 < t ∧ χ t ≠ 0 := by
    have h1 : ∃ t : ℝ, t ≠ 0 ∧ χ t ≠ 0 := by
      by_contra h
      push Not at h
      have h2 : (χ : ℝ → ℝ) = fun _ => 0 :=
        Continuous.ext_on (dense_compl_singleton (0 : ℝ)) χ.continuous continuous_const
          fun t ht => h t ht
      exact hχ.ne_zero (DFunLike.ext _ _ fun t => congrFun h2 t)
    obtain ⟨t, ht, hχt⟩ := h1
    rcases lt_or_gt_of_ne ht with h | h
    · exact ⟨-t, by linarith, by rwa [hχ.even]⟩
    · exact ⟨t, h, hχt⟩
  have hi : IntegrableOn (fun t => t ^ (4 - 1) * χ t) (Set.Ioi 0) := by
    refine (χ.integrable_pow_mul volume 3).integrableOn.mono'
      ((continuous_pow _).mul χ.continuous).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [norm_mul, norm_pow]
  unfold moment
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hi).2 ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun s hs => mul_nonneg (pow_nonneg (le_of_lt hs) _) (hχ.nonneg s))
  · have ho : IsOpen (Function.support (fun t => t ^ (4 - 1) * χ t) ∩ Set.Ioi 0) :=
      (((continuous_pow _).mul χ.continuous).isOpen_support).inter isOpen_Ioi
    exact ho.measure_pos volume ⟨t, mul_ne_zero (pow_ne_zero _ ht.ne') hχt, ht⟩

/-- `∫_ℝ e^{-4r} χ(a e^{-r}) dr = I_4 / a^4`. -/
lemma Q2_variance_radial {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) (a : ℝ) (ha : 0 < a) :
    ∫⁻ r : ℝ, ENNReal.ofReal (Real.exp (-4 * r) * χ (a * Real.exp (-r))) =
      ENNReal.ofReal (moment χ 4 / a ^ 4) := by
  have hd : ∀ r : ℝ, HasDerivAt (fun r => a * Real.exp (-r)) (-(a * Real.exp (-r))) r := by
    intro r
    have h := ((hasDerivAt_neg r).exp).const_mul a
    exact h.congr_deriv (by ring)
  have himg : (fun r => a * Real.exp (-r)) '' Set.univ = Set.Ioi 0 := by
    ext t
    constructor
    · rintro ⟨r, _, rfl⟩
      exact mul_pos ha (Real.exp_pos _)
    · intro ht
      refine ⟨-Real.log (t / a), trivial, ?_⟩
      simp only [neg_neg]
      rw [Real.exp_log (div_pos ht ha)]
      field_simp
  have hinj : Set.InjOn (fun r => a * Real.exp (-r)) Set.univ := by
    intro r _ s _ h
    exact neg_injective (Real.exp_injective (mul_left_cancel₀ ha.ne' h))
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun r _ => (hd r).hasDerivWithinAt) hinj (fun t => ENNReal.ofReal (t ^ 3 * χ t))
  rw [himg, Measure.restrict_univ] at h
  have hi : IntegrableOn (fun t => t ^ 3 * χ t) (Set.Ioi 0) := by
    refine (χ.integrable_pow_mul volume 3).integrableOn.mono'
      ((continuous_pow _).mul χ.continuous).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [norm_mul, norm_pow]
  have hI : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ 3 * χ t) =
      ENNReal.ofReal (moment χ 4) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun s hs => mul_nonneg (pow_nonneg (le_of_lt hs) _) (hχ.nonneg s)))]
    rfl
  have e : ∀ r, ENNReal.ofReal (|(-(a * Real.exp (-r)))|) *
      ENNReal.ofReal ((a * Real.exp (-r)) ^ 3 * χ (a * Real.exp (-r))) =
      ENNReal.ofReal (a ^ 4) *
        ENNReal.ofReal (Real.exp (-4 * r) * χ (a * Real.exp (-r))) := by
    intro r
    have h1 : 0 < a * Real.exp (-r) := mul_pos ha (Real.exp_pos _)
    have h4 : Real.exp (-4 * r) = Real.exp (-r) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [abs_neg, abs_of_pos h1, ← ENNReal.ofReal_mul h1.le,
      ← ENNReal.ofReal_mul (pow_nonneg ha.le 4), h4]
    congr 1
    ring
  rw [hI, lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have ha4 : (0 : ℝ) < a ^ 4 := pow_pos ha 4
  rw [ENNReal.ofReal_div_of_pos ha4, h, mul_comm, ENNReal.mul_div_cancel_right
    (ENNReal.ofReal_pos.2 ha4).ne' ENNReal.ofReal_ne_top]

private lemma Q2_variance_trig {g : E4 → ℝ} (hg : Integrable g) (hgc : Continuous g) (ζ : E4) :
    Integrable (fun x : E4 => Real.cos ⟪x, ζ⟫ * g x) ∧
      Integrable (fun x : E4 => Real.sin ⟪x, ζ⟫ * g x) := by
  have hc : Integrable (fun x : E4 => Real.cos ⟪x, ζ⟫ * g x) := by
    refine hg.norm.mono' (((Real.continuous_cos.comp
      (continuous_id.inner continuous_const)).mul hgc).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have hs : Integrable (fun x : E4 => Real.sin ⟪x, ζ⟫ * g x) := by
    refine hg.norm.mono' (((Real.continuous_sin.comp
      (continuous_id.inner continuous_const)).mul hgc).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs (Real.sin _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  exact ⟨hc, hs⟩

/-- The Fourier transform at `ζ / 2π` by its real and imaginary parts. -/
lemma Q2_variance_fourier {g : E4 → ℝ} (hg : Integrable g) (hgc : Continuous g)
    (ζ : E4) :
    ‖𝓕 (fun x => (g x : ℂ)) ((2 * Real.pi)⁻¹ • ζ)‖ ^ 2 =
      (∫ x, Real.cos ⟪x, ζ⟫ * g x) ^ 2 + (∫ x, Real.sin ⟪x, ζ⟫ * g x) ^ 2 := by
  obtain ⟨hc, hs⟩ := Q2_variance_trig hg hgc ζ
  have e : 𝓕 (fun x => (g x : ℂ)) ((2 * Real.pi)⁻¹ • ζ) =
      ((∫ x, Real.cos ⟪x, ζ⟫ * g x : ℝ) : ℂ) -
        ((∫ x, Real.sin ⟪x, ζ⟫ * g x : ℝ) : ℂ) * Complex.I := by
    rw [Real.fourier_eq', ← integral_complex_ofReal, ← integral_complex_ofReal,
      ← integral_mul_const, ← integral_sub hc.ofReal (hs.ofReal.mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h1 : -2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • ζ⟫ = -⟪x, ζ⟫ := by
      rw [real_inner_smul_right]
      field_simp
    simp only [h1, smul_eq_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [e, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- `∫∫ cos⟨x-y, ζ⟩ g(x) g(y) = |ĝ(ζ/2π)|²`. -/
lemma Q2_variance_cos {g : E4 → ℝ} (hg : Integrable g) (hgc : Continuous g) (ζ : E4) :
    ∫ p : E4 × E4, Real.cos (⟪p.1, ζ⟫ - ⟪p.2, ζ⟫) * (g p.1 * g p.2) =
      ‖𝓕 (fun x => (g x : ℂ)) ((2 * Real.pi)⁻¹ • ζ)‖ ^ 2 := by
  obtain ⟨hc, hs⟩ := Q2_variance_trig hg hgc ζ
  have e : ∀ p : E4 × E4, Real.cos (⟪p.1, ζ⟫ - ⟪p.2, ζ⟫) * (g p.1 * g p.2) =
      (Real.cos ⟪p.1, ζ⟫ * g p.1) * (Real.cos ⟪p.2, ζ⟫ * g p.2) +
        (Real.sin ⟪p.1, ζ⟫ * g p.1) * (Real.sin ⟪p.2, ζ⟫ * g p.2) := by
    intro p
    rw [Real.cos_sub]; ring
  have i1 : Integrable (fun p : E4 × E4 =>
      (Real.cos ⟪p.1, ζ⟫ * g p.1) * (Real.cos ⟪p.2, ζ⟫ * g p.2)) := hc.mul_prod hc
  have i2 : Integrable (fun p : E4 × E4 =>
      (Real.sin ⟪p.1, ζ⟫ * g p.1) * (Real.sin ⟪p.2, ζ⟫ * g p.2)) := hs.mul_prod hs
  rw [Q2_variance_fourier hg hgc, integral_congr_ae (ae_of_all _ e), integral_add i1 i2,
    Measure.volume_eq_prod,
    integral_prod_mul (fun x : E4 => Real.cos ⟪x, ζ⟫ * g x) (fun x => Real.cos ⟪x, ζ⟫ * g x),
    integral_prod_mul (fun x : E4 => Real.sin ⟪x, ζ⟫ * g x) (fun x => Real.sin ⟪x, ζ⟫ * g x),
    ← sq, ← sq]

/-- `|ĝ(η)|² / |η|^4` is integrable when `g` is a test of integral zero. -/
lemma Q2_variance_hat_int (φ : E4 → ℝ) (hφ : IsTestFn Set.univ φ)
    (h0 : ∫ x, φ x = 0) :
    Integrable (fun η : E4 => ‖𝓕 (fun x => (φ x : ℂ)) η‖ ^ 2 / ‖η‖ ^ 4) ∧
      Continuous (fun η : E4 => ‖𝓕 (fun x => (φ x : ℂ)) η‖ ^ 2) := by
  have hcs : HasCompactSupport (fun x => (φ x : ℂ)) :=
    hφ.2.1.comp_left Complex.ofReal_zero
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ.1
  obtain ⟨G, hG⟩ : ∃ G : 𝓢(E4, ℂ), (G : E4 → ℂ) = fun x => (φ x : ℂ) :=
    ⟨hcs.toSchwartzMap hsm, rfl⟩
  have hF : 𝓕 (fun x => (φ x : ℂ)) = ⇑(𝓕 G : 𝓢(E4, ℂ)) := by
    rw [SchwartzMap.fourier_coe, hG]
  have hcont : Continuous (fun η : E4 => ‖𝓕 (fun x => (φ x : ℂ)) η‖ ^ 2) := by
    rw [hF]
    exact ((𝓕 G : 𝓢(E4, ℂ)).continuous.norm).pow 2
  have h2 : Integrable (fun η : E4 => ‖𝓕 (fun x => (φ x : ℂ)) η‖ ^ 2) := by
    rw [hF]
    exact (memLp_two_iff_integrable_sq_norm
      (𝓕 G : 𝓢(E4, ℂ)).continuous.aestronglyMeasurable).1 ((𝓕 G : 𝓢(E4, ℂ)).memLp 2)
  have hφi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hxφ : Integrable (fun x : E4 => ‖x‖ * |φ x|) :=
    (continuous_norm.mul hφ.1.continuous.abs).integrable_of_hasCompactSupport
      ((hφ.2.1.comp_left abs_zero).mul_left)
  set B : ℝ := 2 * Real.pi * ∫ x : E4, ‖x‖ * |φ x| with hB
  have hlin : ∀ η : E4, ‖𝓕 (fun x => (φ x : ℂ)) η‖ ≤ B * ‖η‖ := by
    intro η
    have hce : Continuous fun x : E4 => Complex.exp (((-2 * Real.pi * ⟪x, η⟫ : ℝ) : ℂ) *
        Complex.I) := by fun_prop
    have i1 : Integrable (fun x : E4 => Complex.exp (((-2 * Real.pi * ⟪x, η⟫ : ℝ) : ℂ) *
        Complex.I) * (φ x : ℂ)) := by
      refine hφi.norm.mono' (hce.mul (Complex.continuous_ofReal.comp
        hφ.1.continuous)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    have i2 : Integrable (fun x : E4 => (φ x : ℂ)) := hφi.ofReal
    have e : 𝓕 (fun x => (φ x : ℂ)) η = ∫ x : E4,
        (Complex.exp (((-2 * Real.pi * ⟪x, η⟫ : ℝ) : ℂ) * Complex.I) - 1) * (φ x : ℂ) := by
      simp_rw [sub_mul, one_mul]
      rw [integral_sub i1 i2, integral_complex_ofReal, h0, Complex.ofReal_zero, sub_zero,
        Real.fourier_eq']
      rfl
    rw [e, hB, mul_right_comm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hxφ.const_mul _) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs (φ x), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [mul_comm ((-2 * Real.pi * ⟪x, η⟫ : ℝ) : ℂ)]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    have h3 : |⟪x, η⟫| ≤ ‖x‖ * ‖η‖ := abs_real_inner_le_norm x η
    have h4 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    calc ‖-2 * Real.pi * ⟪x, η⟫‖ = 2 * Real.pi * |⟪x, η⟫| := by
          rw [neg_mul, neg_mul, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg h4]
      _ ≤ 2 * Real.pi * (‖x‖ * ‖η‖) := mul_le_mul_of_nonneg_left h3 h4
      _ = 2 * Real.pi * ‖η‖ * ‖x‖ := by ring
  have hm : Measurable (fun η : E4 => ‖𝓕 (fun x => (φ x : ℂ)) η‖ ^ 2 / ‖η‖ ^ 4) :=
    hcont.measurable.div (measurable_norm.pow_const 4)
  have hnn : ∀ η : E4, ‖‖𝓕 (fun x => (φ x : ℂ)) η‖ ^ 2 / ‖η‖ ^ 4‖ =
      ‖𝓕 (fun x => (φ x : ℂ)) η‖ ^ 2 / ‖η‖ ^ 4 := fun η =>
    Real.norm_of_nonneg (by positivity)
  have hball : IntegrableOn (fun η : E4 => ‖𝓕 (fun x => (φ x : ℂ)) η‖ ^ 2 / ‖η‖ ^ 4)
      (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := B ^ 2) (α := 2) ?_ ?_
      (ae_of_all _ fun η => ?_) hm.aestronglyMeasurable
    · rw [finrank_euclideanSpace_fin]; norm_num
    · rw [finrank_euclideanSpace_fin]; norm_num
    rw [hnn, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    rcases eq_or_lt_of_le (norm_nonneg η) with h | h
    · rw [← h]; simp
    have h5 : ‖𝓕 (fun x => (φ x : ℂ)) η‖ ^ 2 ≤ (B * ‖η‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hlin η) 2
    refine (div_le_div_of_nonneg_right h5 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hout : IntegrableOn (fun η : E4 => ‖𝓕 (fun x => (φ x : ℂ)) η‖ ^ 2 / ‖η‖ ^ 4)
      (Metric.ball 0 1)ᶜ := by
    refine h2.integrableOn.mono' hm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_ball.compl).2 (ae_of_all _ fun η hη => ?_))
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hη
    rw [hnn]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ hη)
  refine ⟨?_, hcont⟩
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : E4) 1)]
  exact hball.union hout

lemma Q2_variance_kappa_bound {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) (z : E4) :
    |kappa χ z| ≤ |4 * nuStar ^ 2 / (moment χ 4 * (2 * Real.pi) ^ 4)| *
      ∫ ξ : E4, χ (‖ξ‖ / 2) := by
  unfold kappa
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (Q2_variance_chi_int χ) (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hχ.nonneg _)]
  exact mul_le_of_le_one_left (hχ.nonneg _) (Real.abs_cos_le_one _)

/-- The integral of `K` over the line is the membrane variance. -/
lemma Q2_variance_line {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ)
    (φ : E4 → ℝ) (hφ : IsTestFn Set.univ φ) (h0 : ∫ x, φ x = 0) :
    Integrable (fun r : ℝ => ∫ p : E4 × E4,
        kappa χ (Real.exp r • (p.1 - p.2)) * (φ p.1 * φ p.2)) ∧
      ∫ r : ℝ, ∫ p : E4 × E4, kappa χ (Real.exp r • (p.1 - p.2)) * (φ p.1 * φ p.2) =
        membraneCov4 (nuStar ^ 2) φ φ ∧ 0 ≤ membraneCov4 (nuStar ^ 2) φ φ := by
  have hφc : Continuous φ := hφ.1.continuous
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφ.2.1
  have hgg : Integrable (fun p : E4 × E4 => φ p.1 * φ p.2) := hφi.mul_prod hφi
  have hI : 0 < moment χ 4 := Q2_variance_moment_pos hχ
  obtain ⟨hAi, hAc⟩ := Q2_variance_hat_int φ hφ h0
  set A : E4 → ℝ := fun η => ‖𝓕 (fun x => (φ x : ℂ)) η‖ ^ 2 with hA
  set c1 : ℝ := 4 * nuStar ^ 2 / (moment χ 4 * (2 * Real.pi) ^ 4) with hc1
  have hc1n : 0 ≤ c1 := by rw [hc1]; positivity
  set K : ℝ → ℝ := fun r => ∫ p : E4 × E4,
    kappa χ (Real.exp r • (p.1 - p.2)) * (φ p.1 * φ p.2) with hK
  have hχi := Q2_variance_chi_int χ
  -- the Fourier form of `K`
  have hK1 : ∀ r : ℝ, K r = c1 * ∫ ξ : E4,
      χ (‖ξ‖ / 2) * A ((2 * Real.pi)⁻¹ • (Real.exp r • ξ)) := by
    intro r
    set H : E4 × E4 → E4 → ℝ := fun p ξ =>
      Real.cos (⟪p.1, Real.exp r • ξ⟫ - ⟪p.2, Real.exp r • ξ⟫) * (φ p.1 * φ p.2) *
        χ (‖ξ‖ / 2) with hH
    have hHi : Integrable (Function.uncurry H)
        ((volume : Measure (E4 × E4)).prod (volume : Measure E4)) := by
      have hdom : Integrable (fun q : (E4 × E4) × E4 => |φ q.1.1 * φ q.1.2| * χ (‖q.2‖ / 2))
          ((volume : Measure (E4 × E4)).prod (volume : Measure E4)) := hgg.abs.mul_prod hχi
      have hHc : Continuous (Function.uncurry H) := by
        have h1 : Continuous fun q : (E4 × E4) × E4 => χ (‖q.2‖ / 2) :=
          χ.continuous.comp (continuous_snd.norm.div_const 2)
        simp only [hH]
        fun_prop
      refine hdom.mono' hHc.aestronglyMeasurable (ae_of_all _ fun q => ?_)
      simp only [Function.uncurry, hH]
      rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.cos _), Real.norm_eq_abs (φ _ * φ _),
        Real.norm_of_nonneg (hχ.nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)) (hχ.nonneg _)
    have e1 : ∀ p : E4 × E4, kappa χ (Real.exp r • (p.1 - p.2)) * (φ p.1 * φ p.2) =
        c1 * ∫ ξ, H p ξ := by
      intro p
      unfold kappa
      rw [mul_assoc, ← integral_mul_const]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      have h : ⟪Real.exp r • (p.1 - p.2), ξ⟫ =
          ⟪p.1, Real.exp r • ξ⟫ - ⟪p.2, Real.exp r • ξ⟫ := by
        rw [real_inner_smul_left, inner_sub_left, real_inner_smul_right, real_inner_smul_right]
        ring
      simp only [hH, h]
      ring
    have e2 : ∀ ξ : E4, ∫ p, H p ξ =
        χ (‖ξ‖ / 2) * A ((2 * Real.pi)⁻¹ • (Real.exp r • ξ)) := by
      intro ξ
      simp only [hH]
      rw [integral_mul_const, Q2_variance_cos hφi hφc, mul_comm]
    simp only [hK]
    rw [integral_congr_ae (ae_of_all _ e1), integral_const_mul, integral_integral_swap hHi,
      integral_congr_ae (ae_of_all _ e2)]
  set G : ℝ → E4 → ℝ := fun r η => c1 * (2 * Real.pi) ^ 4 * A η *
    (Real.exp (-4 * r) * χ (Real.pi * ‖η‖ * Real.exp (-r))) with hG
  have hGn : ∀ r η, 0 ≤ G r η := fun r η => by
    have := hχ.nonneg (Real.pi * ‖η‖ * Real.exp (-r))
    have hAn : 0 ≤ A η := sq_nonneg _
    simp only [hG]
    positivity
  have hsc : ∀ r : ℝ, K r = ∫ η, G r η ∧ Integrable (G r) := by
    intro r
    set R : ℝ := (2 * Real.pi)⁻¹ * Real.exp r with hR
    have hR0 : 0 < R := by rw [hR]; positivity
    set f : E4 → ℝ := fun η => χ (‖R⁻¹ • η‖ / 2) * A η with hf
    have hfR : ∀ ξ : E4, χ (‖ξ‖ / 2) * A ((2 * Real.pi)⁻¹ • (Real.exp r • ξ)) = f (R • ξ) := by
      intro ξ
      simp only [hf]
      rw [inv_smul_smul₀ hR0.ne', smul_smul]
    have hRn : ∀ η : E4, ‖R⁻¹ • η‖ / 2 = Real.pi * ‖η‖ * Real.exp (-r) := by
      intro η
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, hR, mul_inv, inv_inv, Real.exp_neg]
      ring
    have hR4 : (R ^ 4)⁻¹ = (2 * Real.pi) ^ 4 * Real.exp (-4 * r) := by
      have h4 : Real.exp (-4 * r) = (Real.exp r ^ 4)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
      rw [h4, hR, mul_pow, inv_pow, mul_inv, inv_inv]
    have hGf : ∀ η, G r η = c1 * ((R ^ 4)⁻¹ * f η) := by
      intro η
      simp only [hG, hf]
      rw [hRn, hR4]
      ring
    have hfi : Integrable f := by
      obtain ⟨M, _, hM⟩ := χ.decay 0 0
      have hAint : Integrable A := by
        have hcs : HasCompactSupport (fun x => (φ x : ℂ)) :=
          hφ.2.1.comp_left Complex.ofReal_zero
        have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x => (φ x : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp hφ.1
        obtain ⟨F, hF⟩ : ∃ F : 𝓢(E4, ℂ), (F : E4 → ℂ) = fun x => (φ x : ℂ) :=
          ⟨hcs.toSchwartzMap hsm, rfl⟩
        have e : A = fun η => ‖(𝓕 F : 𝓢(E4, ℂ)) η‖ ^ 2 := by
          rw [hA, SchwartzMap.fourier_coe, hF]
        rw [e]
        exact (memLp_two_iff_integrable_sq_norm
          (𝓕 F : 𝓢(E4, ℂ)).continuous.aestronglyMeasurable).1 ((𝓕 F : 𝓢(E4, ℂ)).memLp 2)
      refine (hAint.const_mul M).mono' ?_ (ae_of_all _ fun η => ?_)
      · exact ((χ.continuous.comp ((continuous_const_smul R⁻¹).norm.div_const 2)).mul
          hAc).aestronglyMeasurable
      have h := hM (‖R⁻¹ • η‖ / 2)
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
      simp only [hf]
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _ : 0 ≤ A η)]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    refine ⟨?_, ?_⟩
    · rw [hK1 r, integral_congr_ae (ae_of_all _ hfR), Measure.integral_comp_smul volume f R,
        finrank_euclideanSpace_fin, abs_of_nonneg (inv_nonneg.2 (pow_nonneg hR0.le 4)),
        smul_eq_mul, integral_congr_ae (ae_of_all _ hGf), integral_const_mul, integral_const_mul]
    · exact ((hfi.const_mul (R ^ 4)⁻¹).const_mul c1).congr
        (ae_of_all _ fun η => (hGf η).symm)
  have hKn : ∀ r, 0 ≤ K r := fun r => by
    rw [(hsc r).1]; exact integral_nonneg (hGn r)
  have hGm : Measurable (Function.uncurry G) := by
    have h1 : Measurable fun q : ℝ × E4 => A q.2 := hAc.measurable.comp measurable_snd
    have h2 : Continuous fun q : ℝ × E4 =>
        Real.exp (-4 * q.1) * χ (Real.pi * ‖q.2‖ * Real.exp (-q.1)) := by
      have h3 : Continuous fun q : ℝ × E4 => χ (Real.pi * ‖q.2‖ * Real.exp (-q.1)) :=
        χ.continuous.comp (by fun_prop)
      fun_prop
    exact (h1.const_mul (c1 * (2 * Real.pi) ^ 4)).mul h2.measurable
  have hKm : Measurable K := by
    have : K = fun r => ∫ η, G r η := funext fun r => (hsc r).1
    rw [this]
    exact (hGm.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  set k : ℝ := 4 * nuStar ^ 2 / Real.pi ^ 4 with hk
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have htot : ∫⁻ r, ENNReal.ofReal (K r) = ENNReal.ofReal (k * ∫ η, A η / ‖η‖ ^ 4) := by
    have h1 : ∀ r, ENNReal.ofReal (K r) = ∫⁻ η, ENNReal.ofReal (G r η) := fun r => by
      rw [(hsc r).1, ofReal_integral_eq_lintegral_ofReal (hsc r).2 (ae_of_all _ (hGn r))]
    have h2 : ∀ᵐ η : E4, ∫⁻ r, ENNReal.ofReal (G r η) =
        ENNReal.ofReal (k * (A η / ‖η‖ ^ 4)) := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E4))] with η hη
      have hη0 : η ≠ 0 := hη
      have hn : 0 < ‖η‖ := norm_pos_iff.2 hη0
      have ha : 0 < Real.pi * ‖η‖ := mul_pos Real.pi_pos hn
      have hAn : 0 ≤ A η := sq_nonneg _
      have hb : 0 ≤ c1 * (2 * Real.pi) ^ 4 * A η := by positivity
      have e : ∀ r, ENNReal.ofReal (G r η) = ENNReal.ofReal (c1 * (2 * Real.pi) ^ 4 * A η) *
          ENNReal.ofReal (Real.exp (-4 * r) * χ (Real.pi * ‖η‖ * Real.exp (-r))) := fun r => by
        simp only [hG]
        rw [ENNReal.ofReal_mul hb]
      rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        Q2_variance_radial hχ _ ha, ← ENNReal.ofReal_mul hb]
      congr 1
      rw [hc1, hk]
      have := Real.pi_ne_zero
      have := hI.ne'
      have := hn.ne'
      field_simp
    rw [lintegral_congr h1, lintegral_lintegral_swap
      (hGm.ennreal_ofReal.aemeasurable), lintegral_congr_ae h2,
      ← ofReal_integral_eq_lintegral_ofReal (hAi.const_mul k)
        (ae_of_all _ fun η => mul_nonneg hk0 (div_nonneg (sq_nonneg _) (by positivity))),
      integral_const_mul]
  have hKi : Integrable K := by
    refine ⟨hKm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hKn), htot]
    exact ENNReal.ofReal_lt_top
  have hmem : membraneCov4 (nuStar ^ 2) φ φ = k * ∫ η, A η / ‖η‖ ^ 4 := by
    unfold membraneCov4
    have e : ∀ η : E4, (𝓕 (fun x => (φ x : ℂ)) η *
        (starRingEnd ℂ) (𝓕 (fun x => (φ x : ℂ)) η) /
        ((2 * Real.pi * ‖η‖ : ℝ) ^ 4 : ℂ)).re = ((2 * Real.pi) ^ 4)⁻¹ * (A η / ‖η‖ ^ 4) := by
      intro η
      rw [Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, mul_pow, hA]
      beta_reduce
      ring
    rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, hk]
    have := Real.pi_ne_zero
    field_simp
    ring
  have hI0 : 0 ≤ ∫ η, A η / ‖η‖ ^ 4 :=
    integral_nonneg fun η => div_nonneg (sq_nonneg _) (by positivity)
  refine ⟨hKi, ?_, hmem ▸ mul_nonneg hk0 hI0⟩
  rw [hmem, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hKn) hKm.aestronglyMeasurable, htot,
    ENNReal.toReal_ofReal (mul_nonneg hk0 hI0)]

/-! ### The statement -/

set_option maxHeartbeats 800000 in
-- the proof is one long argument with many local definitions
theorem Q2_variance_holds (h1 : S07_kappa) (_h2 : S13_pinnedGrowth) : Q2_variance := by
  intro χ hχ Ω _ P _ X F hin Xlim hXl φ hφ h0
  obtain ⟨hκc, _, Cκ, hCκ⟩ := h1 χ hχ
  have hφc : Continuous φ := hφ.1.continuous
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφ.2.1
  have hgg : Integrable (fun p : E4 × E4 => φ p.1 * φ p.2) := hφi.mul_prod hφi
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, φ x ≠ 0 → ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := hφ.2.1.isCompact.isBounded.subset_closedBall (0 : E4)
    refine ⟨max R 0, le_max_right _ _, fun x hx => le_trans ?_ (le_max_left R 0)⟩
    have := hR (subset_tsupport φ hx)
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  obtain ⟨hKi, hKint, hv0⟩ := Q2_variance_line hχ φ hφ h0
  set K : ℝ → ℝ := fun r => ∫ p : E4 × E4,
    kappa χ (Real.exp r • (p.1 - p.2)) * (φ p.1 * φ p.2) with hK
  have hX := hin.scale
  have hF := hin.pinned
  -- the two covariances
  set CX : ℕ → E4 → E4 → ℝ := fun l x y =>
    ∫ r in (0 : ℝ)..(l : ℝ), kappa χ (Real.exp r • (x - y)) with hCX
  have hCXcov : ∀ (l : ℕ) x y,
      ∫ ω, X (l : ℝ≥0) x ω * X (l : ℝ≥0) y ω ∂P = CX l x y := by
    intro l x y
    rw [hX.covariance, min_self, hCX, NNReal.coe_natCast]
  have hCXc : ∀ l, Continuous fun p : E4 × E4 => CX l p.1 p.2 := by
    intro l
    have h : Continuous (Function.uncurry fun (p : E4 × E4) (r : ℝ) =>
        kappa χ (Real.exp r • (p.1 - p.2))) :=
      hκc.comp ((Real.continuous_exp.comp continuous_snd).smul
        ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 (l : ℝ)
  set hh : E4 × E4 → ℝ → ℝ := fun p t => (kappa χ (t⁻¹ • (p.1 - p.2)) - kappa χ (t⁻¹ • p.1) -
    kappa χ (t⁻¹ • p.2) + 1) / t with hhh
  have hhb : ∀ (p : E4 × E4) (t : ℝ), 1 < t → ‖hh p t‖ ≤
      (Cκ * ‖p.1 - p.2‖ ^ 2 + Cκ * ‖p.1‖ ^ 2 + Cκ * ‖p.2‖ ^ 2) * t ^ (-3 : ℝ) := by
    intro p t ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    have hz : ∀ z : E4, 0 ≤ 1 - kappa χ (t⁻¹ • z) ∧
        1 - kappa χ (t⁻¹ • z) ≤ Cκ * ‖z‖ ^ 2 / t ^ 2 := by
      intro z
      refine ⟨(hCκ _).1, (hCκ _).2.trans (le_of_eq ?_)⟩
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, mul_pow, inv_pow]
      ring
    have e : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by
      rw [Real.rpow_neg ht0.le, ← Real.rpow_natCast]; norm_num
    have hn : |kappa χ (t⁻¹ • (p.1 - p.2)) - kappa χ (t⁻¹ • p.1) - kappa χ (t⁻¹ • p.2) + 1| ≤
        Cκ * ‖p.1 - p.2‖ ^ 2 / t ^ 2 + Cκ * ‖p.1‖ ^ 2 / t ^ 2 + Cκ * ‖p.2‖ ^ 2 / t ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [(hz (p.1 - p.2)).1, (hz (p.1 - p.2)).2, (hz p.1).1,
        (hz p.1).2, (hz p.2).1, (hz p.2).2]
    simp only [hhh]
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg ht0.le, e]
    refine (div_le_div_of_nonneg_right hn ht0.le).trans (le_of_eq ?_)
    field_simp
  have hhm : Measurable (Function.uncurry hh) := by
    have h : ∀ z : (E4 × E4) × ℝ → E4, Measurable z →
        Measurable fun q : (E4 × E4) × ℝ => kappa χ (q.2⁻¹ • z q) := fun z hz =>
      hκc.measurable.comp (measurable_snd.inv.smul hz)
    exact ((((h _ ((measurable_fst.comp measurable_fst).sub
      (measurable_snd.comp measurable_fst))).sub
      (h _ (measurable_fst.comp measurable_fst))).sub
      (h _ (measurable_snd.comp measurable_fst))).add_const 1).div measurable_snd
  have ht3 : Integrable (fun t : ℝ => t ^ (-3 : ℝ)) (volume.restrict (Set.Ioi 1)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have hCFc : Continuous fun p : E4 × E4 => pinnedCov χ p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun p0 => ?_
    have e : (fun p : E4 × E4 => pinnedCov χ p.1 p.2) =
        fun p => ∫ t in Set.Ioi (1 : ℝ), hh p t := rfl
    rw [e]
    set M : ℝ := ‖p0‖ + 1 with hM
    refine continuousAt_of_dominated (bound := fun t : ℝ => (|Cκ| * (2 * M) ^ 2 +
      |Cκ| * M ^ 2 + |Cκ| * M ^ 2) * t ^ (-3 : ℝ)) ?_ ?_ (ht3.const_mul _) ?_
    · exact Eventually.of_forall fun p =>
        (hhm.comp measurable_prodMk_left).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds p0 one_pos] with p hp
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      have hpn : ‖p‖ ≤ M := by
        rw [Metric.mem_ball, dist_eq_norm] at hp
        have := norm_le_norm_add_norm_sub' p p0
        rw [hM]; linarith
      have h1' : ‖p.1‖ ≤ M := (norm_fst_le p).trans hpn
      have h2' : ‖p.2‖ ≤ M := (norm_snd_le p).trans hpn
      have h3' : ‖p.1 - p.2‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith)
      refine (hhb p t ht).trans (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg (le_of_lt (lt_trans one_pos ht)) _))
      have hC : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → Cκ * a ^ 2 ≤ |Cκ| * b ^ 2 := fun a b ha hab =>
        mul_le_mul (le_abs_self _) (pow_le_pow_left₀ ha hab 2) (sq_nonneg _) (abs_nonneg _)
      exact add_le_add (add_le_add (hC _ _ (norm_nonneg _) h3') (hC _ _ (norm_nonneg _) h1'))
        (hC _ _ (norm_nonneg _) h2')
    · refine ae_of_all _ fun t => Continuous.continuousAt ?_
      have h : ∀ z : E4 × E4 → E4, Continuous z →
          Continuous fun p : E4 × E4 => kappa χ (t⁻¹ • z p) := fun z hz =>
        hκc.comp (show Continuous fun p => t⁻¹ • z p by fun_prop)
      exact ((((h _ (continuous_fst.sub continuous_snd)).sub (h _ continuous_fst)).sub
        (h _ continuous_snd)).add continuous_const).div_const _
  -- Gaussianity of the sum at a finite scale
  set Z : ℕ → Ω → ℝ := fun l ω =>
    (∫ x, X (l : ℝ≥0) x ω * φ x) + ∫ x, F x ω * φ x with hZ
  set VX : ℕ → ℝ := fun l => ∫ p : E4 × E4, CX l p.1 p.2 * (φ p.1 * φ p.2) with hVX
  set VF : ℝ := ∫ p : E4 × E4, pinnedCov χ p.1 p.2 * (φ p.1 * φ p.2) with hVF
  have hXc : ∀ (l : ℕ) (ω : Ω), Continuous fun x => X (l : ℝ≥0) x ω := fun l ω =>
    (hX.continuous ω).comp (continuous_const.prodMk continuous_id)
  have hXg : ∀ l : ℕ, IsGaussianProcess (fun x ω => X (l : ℝ≥0) x ω) P := fun l =>
    hX.gaussian.comp_right fun x => ((l : ℝ≥0), x)
  set SX : ℕ → ℕ → Ω → ℝ := fun l n ω => ∑ k ∈ Q2_variance_set R n,
    Q2_variance_coef φ n k * X (l : ℝ≥0) (Q2_variance_pt n k) ω with hSX
  set SF : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ Q2_variance_set R n,
    Q2_variance_coef φ n k * F (Q2_variance_pt n k) ω with hSF
  have hSXm : ∀ l n, Measurable (SX l n) := fun l n =>
    Finset.measurable_sum _ fun k _ => (hX.measurable _ _).const_mul _
  have hSFm : ∀ n, Measurable (SF n) := fun n =>
    Finset.measurable_sum _ fun k _ => (hF.measurable _).const_mul _
  have hSXt : ∀ l ω, Tendsto (fun n => SX l n ω) atTop (𝓝 (∫ x, X (l : ℝ≥0) x ω * φ x)) :=
    fun l ω => Q2_variance_sum_tendsto hφi hR _ (hXc l ω)
  have hSFt : ∀ ω, Tendsto (fun n => SF n ω) atTop (𝓝 (∫ x, F x ω * φ x)) :=
    fun ω => Q2_variance_sum_tendsto hφi hR _ (hF.continuous ω)
  have hZm : ∀ l, Measurable (Z l) := fun l =>
    (measurable_of_tendsto_metrizable (hSXm l) (tendsto_pi_nhds.2 (hSXt l))).add
      (measurable_of_tendsto_metrizable hSFm (tendsto_pi_nhds.2 hSFt))
  have hlaw : ∀ l : ℕ, P.map (Z l) = gaussianReal 0 (VX l + VF).toNNReal ∧
      0 ≤ VX l + VF := by
    intro l
    set σX : ℕ → ℝ := fun n => ∑ k ∈ Q2_variance_set R n, ∑ j ∈ Q2_variance_set R n,
      Q2_variance_coef φ n k * Q2_variance_coef φ n j *
        CX l (Q2_variance_pt n k) (Q2_variance_pt n j) with hσX
    set σF : ℕ → ℝ := fun n => ∑ k ∈ Q2_variance_set R n, ∑ j ∈ Q2_variance_set R n,
      Q2_variance_coef φ n k * Q2_variance_coef φ n j *
        pinnedCov χ (Q2_variance_pt n k) (Q2_variance_pt n j) with hσF
    have gX : ∀ n, P.map (SX l n) = gaussianReal 0 (σX n).toNNReal ∧ 0 ≤ σX n := fun n =>
      Q2_variance_gauss (fun x ω => X (l : ℝ≥0) x ω) (hXg l) (fun x => hX.centred _ x)
        (CX l) (hCXcov l) _ _ _
    have gF : ∀ n, P.map (SF n) = gaussianReal 0 (σF n).toNNReal ∧ 0 ≤ σF n := fun n =>
      Q2_variance_gauss F hF.gaussian hF.centred (pinnedCov χ) hF.covariance _ _ _
    have hind : ∀ n, IndepFun (SX l n) (SF n) P := by
      intro n
      have m1 : Measurable fun q : ℝ≥0 × E4 → ℝ => ∑ k ∈ Q2_variance_set R n,
          Q2_variance_coef φ n k * q ((l : ℝ≥0), Q2_variance_pt n k) :=
        Finset.measurable_sum _ fun k _ => (measurable_pi_apply _).const_mul _
      have m2 : Measurable fun q : E4 → ℝ => ∑ k ∈ Q2_variance_set R n,
          Q2_variance_coef φ n k * q (Q2_variance_pt n k) :=
        Finset.measurable_sum _ fun k _ => (measurable_pi_apply _).const_mul _
      have h := hin.indep.comp m1 m2
      simp only [Function.comp_def] at h
      simp only [hSX, hSF]
      exact h
    have hsum : ∀ n, P.map (SX l n + SF n) =
        gaussianReal 0 ((σX n).toNNReal + (σF n).toNNReal) := by
      intro n
      have h := gaussianReal_add_gaussianReal_of_indepFun (hind n)
        ⟨(hSXm l n).aemeasurable, (gX n).1⟩ ⟨(hSFm n).aemeasurable, (gF n).1⟩
      rwa [add_zero] at h
    have hσt : Tendsto (fun n => σX n + σF n) atTop (𝓝 (VX l + VF)) :=
      (Q2_variance_sum_tendsto2 hφi hR (CX l) (hCXc l)).add
        (Q2_variance_sum_tendsto2 hφi hR (pinnedCov χ) hCFc)
    have h0' : 0 ≤ VX l + VF :=
      ge_of_tendsto' hσt fun n => add_nonneg (gX n).2 (gF n).2
    refine ⟨?_, h0'⟩
    refine LatticeProb.map_eq_gaussianReal_of_tendsto_ae
      (fun n => (hSXm l n).add (hSFm n)) (hZm l) hsum
      (ae_of_all _ fun ω => (hSXt l ω).add (hSFt ω)) ?_
    rw [Real.coe_toNNReal _ h0']
    refine hσt.congr fun n => ?_
    rw [NNReal.coe_add, Real.coe_toNNReal _ (gX n).2, Real.coe_toNNReal _ (gF n).2]
  -- the variance of the scale part
  have hKX : ∀ l : ℕ, VX l = ∫ r in (0 : ℝ)..(l : ℝ), K r := by
    intro l
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) l) with hμ
    have : IsFiniteMeasure μ := by rw [hμ]; infer_instance
    set G : E4 × E4 → ℝ → ℝ := fun p r =>
      kappa χ (Real.exp r • (p.1 - p.2)) * (φ p.1 * φ p.2) with hG
    set Mκ : ℝ := |4 * nuStar ^ 2 / (moment χ 4 * (2 * Real.pi) ^ 4)| *
      ∫ ξ : E4, χ (‖ξ‖ / 2) with hMκ
    have hGi : Integrable (Function.uncurry G) ((volume : Measure (E4 × E4)).prod μ) := by
      have hdom : Integrable (fun q : (E4 × E4) × ℝ => Mκ * |φ q.1.1 * φ q.1.2| * 1)
          ((volume : Measure (E4 × E4)).prod μ) :=
        Integrable.mul_prod (f := fun p : E4 × E4 => Mκ * |φ p.1 * φ p.2|)
          (g := fun _ : ℝ => (1 : ℝ)) (hgg.abs.const_mul Mκ) (integrable_const 1)
      have hGc : Continuous (Function.uncurry G) := by
        have a1 : Continuous fun q : (E4 × E4) × ℝ =>
            kappa χ (Real.exp q.2 • (q.1.1 - q.1.2)) :=
          hκc.comp ((Real.continuous_exp.comp continuous_snd).smul
            ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)))
        have a2 : Continuous fun q : (E4 × E4) × ℝ => φ q.1.1 * φ q.1.2 :=
          (hφc.comp (continuous_fst.comp continuous_fst)).mul
            (hφc.comp (continuous_snd.comp continuous_fst))
        exact a1.mul a2
      refine hdom.mono' hGc.aestronglyMeasurable (ae_of_all _ fun q => ?_)
      simp only [Function.uncurry, hG]
      rw [norm_mul, mul_one, Real.norm_eq_abs (φ q.1.1 * φ q.1.2), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (Q2_variance_kappa_bound hχ _) (abs_nonneg _)
    have e1 : ∀ p : E4 × E4, CX l p.1 p.2 * (φ p.1 * φ p.2) = ∫ r, G p r ∂μ := by
      intro p
      simp only [hCX, hG]
      rw [intervalIntegral.integral_of_le hl, ← hμ, integral_mul_const]
    simp only [hVX]
    rw [integral_congr_ae (ae_of_all _ e1), integral_integral_swap hGi,
      intervalIntegral.integral_of_le hl]
  -- the variance of the pinned part
  have hKF : VF = ∫ r in Set.Iic (0 : ℝ), K r := by
    set μ : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ)) with hμ
    set G : E4 × E4 → ℝ → ℝ := fun p t => hh p t * (φ p.1 * φ p.2) with hG
    have hGi : Integrable (Function.uncurry G) ((volume : Measure (E4 × E4)).prod μ) := by
      set M : ℝ := |Cκ| * (2 * R) ^ 2 + |Cκ| * R ^ 2 + |Cκ| * R ^ 2 with hM
      have hdom : Integrable (fun q : (E4 × E4) × ℝ => M * |φ q.1.1 * φ q.1.2| *
          q.2 ^ (-3 : ℝ)) ((volume : Measure (E4 × E4)).prod μ) :=
        Integrable.mul_prod (f := fun p : E4 × E4 => M * |φ p.1 * φ p.2|)
          (g := fun t : ℝ => t ^ (-3 : ℝ)) (hgg.abs.const_mul M) ht3
      have hGm : Measurable (Function.uncurry G) := by
        have a2 : Measurable fun q : (E4 × E4) × ℝ => φ q.1.1 * φ q.1.2 :=
          (hφc.measurable.comp (measurable_fst.comp measurable_fst)).mul
            (hφc.measurable.comp (measurable_snd.comp measurable_fst))
        exact hhm.mul a2
      refine hdom.mono' hGm.aestronglyMeasurable ?_
      have hmem : ∀ᵐ q : (E4 × E4) × ℝ ∂(volume : Measure (E4 × E4)).prod μ, 1 < q.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hmem] with q hq
      have ht0 : (0 : ℝ) ≤ q.2 ^ (-3 : ℝ) := Real.rpow_nonneg (le_of_lt (lt_trans one_pos hq)) _
      simp only [Function.uncurry, hG]
      by_cases hz : φ q.1.1 * φ q.1.2 = 0
      · simp [hz]
      obtain ⟨z1, z2⟩ := mul_ne_zero_iff.1 hz
      have h1' : ‖q.1.1‖ ≤ R := hR _ z1
      have h2' : ‖q.1.2‖ ≤ R := hR _ z2
      have h3' : ‖q.1.1 - q.1.2‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
      have hC : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → Cκ * a ^ 2 ≤ |Cκ| * b ^ 2 := fun a b ha hab =>
        mul_le_mul (le_abs_self _) (pow_le_pow_left₀ ha hab 2) (sq_nonneg _) (abs_nonneg _)
      rw [norm_mul, Real.norm_eq_abs (φ q.1.1 * φ q.1.2), mul_right_comm]
      refine mul_le_mul_of_nonneg_right ((hhb q.1 q.2 hq).trans
        (mul_le_mul_of_nonneg_right ?_ ht0)) (abs_nonneg _)
      exact add_le_add (add_le_add (hC _ _ (norm_nonneg _) h3') (hC _ _ (norm_nonneg _) h1'))
        (hC _ _ (norm_nonneg _) h2')
    have e1 : ∀ p : E4 × E4, pinnedCov χ p.1 p.2 * (φ p.1 * φ p.2) = ∫ t, G p t ∂μ := by
      intro p
      simp only [hG]
      rw [integral_mul_const]
      rfl
    have e2 : ∀ t : ℝ, 1 < t → ∫ p : E4 × E4, G p t = t⁻¹ * K (-Real.log t) := by
      intro t ht
      have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
      have hb : ∀ q : E4 → ℝ, Continuous q → Integrable (fun x => q x * φ x) := fun q hq =>
        (hq.mul hφc).integrable_of_hasCompactSupport hφ.2.1.mul_left
      have hk1 : Continuous fun x : E4 => kappa χ (t⁻¹ • x) := hκc.comp (continuous_const_smul _)
      have i1 : Integrable (fun p : E4 × E4 =>
          kappa χ (t⁻¹ • (p.1 - p.2)) * (φ p.1 * φ p.2)) := by
        refine (hgg.abs.const_mul (|4 * nuStar ^ 2 / (moment χ 4 * (2 * Real.pi) ^ 4)| *
          ∫ ξ : E4, χ (‖ξ‖ / 2))).mono' ?_ (ae_of_all _ fun p => ?_)
        · have c1 : Continuous fun p : E4 × E4 => kappa χ (t⁻¹ • (p.1 - p.2)) :=
            hκc.comp (by fun_prop)
          exact (c1.mul ((hφc.comp continuous_fst).mul
            (hφc.comp continuous_snd))).aestronglyMeasurable
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (Q2_variance_kappa_bound hχ _) (abs_nonneg _)
      have i2 : Integrable (fun p : E4 × E4 => (kappa χ (t⁻¹ • p.1) * φ p.1) * φ p.2) :=
        (hb _ hk1).mul_prod hφi
      have i3 : Integrable (fun p : E4 × E4 => φ p.1 * (kappa χ (t⁻¹ • p.2) * φ p.2)) :=
        hφi.mul_prod (hb _ hk1)
      have v2 : ∫ p : E4 × E4, (kappa χ (t⁻¹ • p.1) * φ p.1) * φ p.2 = 0 := by
        rw [Measure.volume_eq_prod,
          integral_prod_mul (fun x : E4 => kappa χ (t⁻¹ • x) * φ x) φ, h0, mul_zero]
      have v3 : ∫ p : E4 × E4, φ p.1 * (kappa χ (t⁻¹ • p.2) * φ p.2) = 0 := by
        rw [Measure.volume_eq_prod,
          integral_prod_mul φ (fun x : E4 => kappa χ (t⁻¹ • x) * φ x), h0, zero_mul]
      have v4 : ∫ p : E4 × E4, φ p.1 * φ p.2 = 0 := by
        rw [Measure.volume_eq_prod, integral_prod_mul φ φ, h0, zero_mul]
      have e : ∀ p : E4 × E4, G p t = t⁻¹ *
          (kappa χ (t⁻¹ • (p.1 - p.2)) * (φ p.1 * φ p.2) -
            (kappa χ (t⁻¹ • p.1) * φ p.1) * φ p.2 -
            φ p.1 * (kappa χ (t⁻¹ • p.2) * φ p.2) + φ p.1 * φ p.2) := by
        intro p
        simp only [hG, hhh]
        ring
      have j1 : Integrable (fun p : E4 × E4 => kappa χ (t⁻¹ • (p.1 - p.2)) * (φ p.1 * φ p.2) -
          (kappa χ (t⁻¹ • p.1) * φ p.1) * φ p.2) := i1.sub i2
      have j2 : Integrable (fun p : E4 × E4 => kappa χ (t⁻¹ • (p.1 - p.2)) * (φ p.1 * φ p.2) -
          (kappa χ (t⁻¹ • p.1) * φ p.1) * φ p.2 -
          φ p.1 * (kappa χ (t⁻¹ • p.2) * φ p.2)) := j1.sub i3
      rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, integral_add j2 hgg,
        integral_sub j1 i3, integral_sub i1 i2, v2, v3, v4, sub_zero, sub_zero, add_zero]
      simp only [hK]
      rw [Real.exp_neg, Real.exp_log ht0]
    have himg : Real.exp '' Set.Ioi 0 = Set.Ioi 1 := by
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact Real.one_lt_exp_iff.2 hu
      · intro ht
        exact ⟨Real.log t, Real.log_pos ht, Real.exp_log (lt_trans one_pos ht)⟩
    have hcv := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
      (f := Real.exp) (f' := Real.exp) measurableSet_Ioi
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
      (fun t => t⁻¹ * K (-Real.log t))
    rw [himg] at hcv
    have e3 : ∀ u : ℝ, |Real.exp u| • ((Real.exp u)⁻¹ * K (-Real.log (Real.exp u))) = K (-u) := by
      intro u
      rw [abs_of_pos (Real.exp_pos u), smul_eq_mul, Real.log_exp, ← mul_assoc,
        mul_inv_cancel₀ (Real.exp_pos u).ne', one_mul]
    simp only [hVF]
    rw [integral_congr_ae (ae_of_all _ e1), integral_integral_swap hGi,
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => e2 t ht), hcv,
      integral_congr_ae (ae_of_all _ e3), integral_comp_neg_Ioi, neg_zero]
  -- the limit in the scale
  have hVt : Tendsto (fun l : ℕ => VX l + VF) atTop (𝓝 (membraneCov4 (nuStar ^ 2) φ φ)) := by
    have h : Tendsto (fun l : ℕ => ∫ r in (0 : ℝ)..(l : ℝ), K r) atTop
        (𝓝 (∫ r in Set.Ioi (0 : ℝ), K r)) :=
      intervalIntegral_tendsto_integral_Ioi 0 hKi.integrableOn tendsto_natCast_atTop_atTop
    have h' := h.add_const VF
    have e : (∫ r in Set.Ioi (0 : ℝ), K r) + VF = membraneCov4 (nuStar ^ 2) φ φ := by
      rw [hKF, add_comm, intervalIntegral.integral_Iic_add_Ioi hKi.integrableOn
        hKi.integrableOn, hKint]
    rw [e] at h'
    exact h'.congr fun l => by rw [hKX]
  obtain ⟨hL2, hconv⟩ := hXl φ hφ
  have hXm : ∀ l : ℕ, Measurable fun ω => ∫ x, X (l : ℝ≥0) x ω * φ x := fun l =>
    measurable_of_tendsto_metrizable (hSXm l) (tendsto_pi_nhds.2 (hSXt l))
  have hmeas : TendstoInMeasure P (fun (l : ℕ) ω => ∫ x, X (l : ℝ≥0) x ω * φ x) atTop
      (Xlim φ) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hconv.comp tendsto_natCast_atTop_atTop)
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hYae : AEMeasurable (fun ω => Xlim φ ω + ∫ x, F x ω * φ x) P :=
    hL2.aemeasurable.add
      (measurable_of_tendsto_metrizable hSFm (tendsto_pi_nhds.2 hSFt)).aemeasurable
  refine ⟨hYae, ?_⟩
  rw [Measure.map_congr hYae.ae_eq_mk]
  refine LatticeProb.map_eq_gaussianReal_of_tendsto_ae (fun i => hZm (ns i))
    hYae.measurable_mk (fun i => (hlaw (ns i)).1) ?_ ?_
  · filter_upwards [hae, hYae.ae_eq_mk] with ω hω hω'
    rw [← hω']
    exact hω.add_const _
  · rw [Real.coe_toNNReal _ hv0]
    refine (hVt.comp hns.tendsto_atTop).congr fun i => ?_
    rw [Function.comp_apply, Real.coe_toNNReal _ (hlaw (ns i)).2]

end D4

#print axioms D4.Q2_variance_holds
