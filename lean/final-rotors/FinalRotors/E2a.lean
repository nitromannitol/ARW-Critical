/-
The smoothing kernels and the tails of the weights.

The kernels are symmetric probability densities whose logarithmic derivative is bounded by the inverse
scale. The weights are the integrals of the unsmoothed rule against them; the rule is a partition of
unity, lives within one of the index, and is at least `1/16` on a square of side `1/2`. The upper tail
comes from the mass of a kernel on a window of length two, the lower tail from its mass near the index.
-/
import FinalRotors.Ready
import FinalRotors.M0

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex MeasureTheory
open scoped ENNReal

namespace E2a

open M0

/-! ### The one-dimensional kernel -/

/-- The mass of the unnormalised kernel at scale one. -/
noncomputable def Z1 : ℝ := ∫ t, M0.bump 1 t

theorem Z1_pos : 0 < Z1 := integral_bump_pos one_pos

theorem bump_scale (s t : ℝ) : M0.bump s t = M0.bump 1 (t / s) := by
  unfold M0.bump; rw [div_one]

theorem integral_bump {s : ℝ} (hs : 0 < s) : ∫ t, M0.bump s t = s * Z1 := by
  simp only [bump_scale s]
  rw [Measure.integral_comp_div (M0.bump 1) s, abs_of_pos hs, smul_eq_mul, Z1]

theorem kern1_formula {s : ℝ} (hs : 0 < s) (t : ℝ) : kern1 s t = M0.bump s t / (s * Z1) := by
  rw [kern1_eq, integral_bump hs]

theorem integrable_kern1 {s : ℝ} (hs : 0 < s) : Integrable (kern1 s) :=
  (integrable_bump hs).div_const _

theorem integral_kern1 {s : ℝ} (hs : 0 < s) : ∫ t, kern1 s t = 1 := by
  simp only [kern1_eq]
  rw [integral_div, div_self (integral_bump_pos hs).ne']

theorem kern1_neg (s t : ℝ) : kern1 s (-t) = kern1 s t := by
  simp only [kern1_eq, bump_neg]

theorem continuous_kern1 (s : ℝ) : Continuous (kern1 s) :=
  (continuous_bump s).div_const _

/-- The logarithmic derivative. -/
noncomputable def lg (s t : ℝ) : ℝ := -(t / s ^ 2) / Real.sqrt (1 + (t / s) ^ 2)

theorem continuous_lg (s : ℝ) : Continuous (lg s) := by
  unfold lg
  refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
  exact (Real.sqrt_pos.mpr (by positivity)).ne'

theorem abs_lg_le {s : ℝ} (hs : 0 < s) (t : ℝ) : |lg s t| ≤ 1 / s := by
  unfold lg
  have h0 : 0 < Real.sqrt (1 + (t / s) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : |t / s| ≤ Real.sqrt (1 + (t / s) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith
  rw [abs_div, abs_neg, abs_of_pos h0, div_le_iff₀ h0]
  have h2 : |t / s ^ 2| = 1 / s * |t / s| := by
    rw [abs_div, abs_div, abs_of_pos hs, abs_of_pos (pow_pos hs 2)]
    field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem hasDerivAt_kern1 {s : ℝ} (hs : 0 < s) (t : ℝ) : HasDerivAt (kern1 s) (kern1 s t * lg s t) t := by
  have h0 : (0 : ℝ) < 1 + (t / s) ^ 2 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => 1 + (x / s) ^ 2) (2 * (t / s) * (1 / s)) t := by
    have := ((hasDerivAt_id t).div_const s).pow 2
    simpa using this.const_add 1
  have h2 := ((h1.sqrt h0.ne').neg).exp
  have h3 := h2.div_const (∫ t', M0.bump s t')
  refine h3.congr_deriv ?_
  have hr : Real.sqrt (1 + (t / s) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  have hs' := hs.ne'
  simp only [kern1_eq, M0.bump, lg, Pi.neg_apply]
  field_simp

/-! ### The kernel in the plane -/

theorem kern0_nonneg {s : ℝ} (hs : 0 < s) (u : ℂ) : 0 ≤ kern0 s u :=
  mul_nonneg (kern1_pos hs _).le (kern1_pos hs _).le

theorem kern0_neg (s : ℝ) (u : ℂ) : kern0 s (-u) = kern0 s u := by
  simp only [kern0, neg_re, neg_im, kern1_neg]

theorem continuous_kern0 (s : ℝ) : Continuous (kern0 s) :=
  ((continuous_kern1 s).comp continuous_re).mul ((continuous_kern1 s).comp continuous_im)

theorem integrable_kern0 {s : ℝ} (hs : 0 < s) : Integrable (kern0 s) :=
  integrable_re_im (integrable_kern1 hs) (integrable_kern1 hs)

theorem integral_re_im (f g : ℝ → ℝ) : ∫ u : ℂ, f u.re * g u.im = (∫ t, f t) * ∫ t, g t :=
  (volume_preserving_equiv_real_prod.integral_comp measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => f p.1 * g p.2)).trans (integral_prod_mul f g)

theorem integral_kern0 {s : ℝ} (hs : 0 < s) : ∫ u, kern0 s u = 1 := by
  unfold kern0
  rw [integral_re_im, integral_kern1 hs, mul_one]

/-- The derivative of `kern0`. -/
noncomputable def dk0 (s : ℝ) (u : ℂ) : ℂ →L[ℝ] ℝ :=
  kern0 s u • (lg s u.re • reCLM + lg s u.im • imCLM)

theorem hasFDerivAt_kern0 {s : ℝ} (hs : 0 < s) (u : ℂ) : HasFDerivAt (kern0 s) (dk0 s u) u := by
  have h1 := (hasDerivAt_kern1 hs u.re).comp_hasFDerivAt u reCLM.hasFDerivAt
  have h2 := (hasDerivAt_kern1 hs u.im).comp_hasFDerivAt u imCLM.hasFDerivAt
  refine (h1.mul h2).congr_fderiv ?_
  unfold dk0 kern0
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Function.comp_apply, reCLM_apply, imCLM_apply]
  ring

theorem continuous_dk0 (s : ℝ) : Continuous (dk0 s) := by
  unfold dk0
  refine (continuous_kern0 s).smul (Continuous.add ?_ ?_)
  · exact ((continuous_lg s).comp continuous_re).smul continuous_const
  · exact ((continuous_lg s).comp continuous_im).smul continuous_const

theorem norm_dk0_le {s : ℝ} (hs : 0 < s) (u : ℂ) : ‖dk0 s u‖ ≤ 2 / s * kern0 s u := by
  have h0 := kern0_nonneg hs u
  unfold dk0
  rw [norm_smul, Real.norm_of_nonneg h0, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ h0
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, reCLM_norm, imCLM_norm, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := abs_lg_le hs u.re
  have h2 := abs_lg_le hs u.im
  have e : 2 / s = 1 / s + 1 / s := by ring
  linarith

/-! ### The three kernels -/

theorem sval_pos {σ : ℝ} (hσ : 0 < σ) (s : Scale) : 0 < sval σ s := by
  cases s <;> simp [sval, hσ]

/-- The derivative of `kern`. -/
noncomputable def dk (Cst σ : ℝ) : Scale → ℂ → ℂ →L[ℝ] ℝ
  | .sharp, u => (1 - Cst * σ ^ 2) • dk0 σ u + (Cst * σ ^ 2) • dk0 1 u
  | .one, u => dk0 1 u
  | .thirtytwo, u => dk0 32 u

section Kern

variable {Cst σ : ℝ} (hC : 0 ≤ Cst) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hh : Cst * σ ^ 2 ≤ 1 / 2)

include hC hσ hh in
theorem kern_nonneg (s : Scale) (u : ℂ) : 0 ≤ kern Cst σ s u := by
  cases s
  · exact add_nonneg (mul_nonneg (by linarith) (kern0_nonneg hσ u))
      (mul_nonneg (mul_nonneg hC (sq_nonneg σ)) (kern0_nonneg one_pos u))
  · exact kern0_nonneg one_pos u
  · exact kern0_nonneg (by norm_num : (0 : ℝ) < 32) u

theorem kern_neg (s : Scale) (u : ℂ) : kern Cst σ s (-u) = kern Cst σ s u := by
  cases s <;> simp only [kern, kern0_neg]

theorem continuous_kern (s : Scale) : Continuous (kern Cst σ s) := by
  cases s
  · exact ((continuous_kern0 σ).const_mul _).add ((continuous_kern0 1).const_mul _)
  · exact continuous_kern0 1
  · exact continuous_kern0 32

theorem continuous_dk (s : Scale) : Continuous (dk Cst σ s) := by
  cases s
  · exact ((continuous_dk0 σ).const_smul (1 - Cst * σ ^ 2)).add ((continuous_dk0 1).const_smul (Cst * σ ^ 2))
  · exact continuous_dk0 1
  · exact continuous_dk0 32

include hσ in
theorem integrable_kern (s : Scale) : Integrable (kern Cst σ s) := by
  cases s
  · exact ((integrable_kern0 hσ).const_mul _).add ((integrable_kern0 one_pos).const_mul _)
  · exact integrable_kern0 one_pos
  · exact integrable_kern0 (by norm_num : (0 : ℝ) < 32)

include hσ in
theorem integral_kern (s : Scale) : ∫ u, kern Cst σ s u = 1 := by
  cases s
  · simp only [kern]
    rw [integral_add ((integrable_kern0 hσ).const_mul _) ((integrable_kern0 one_pos).const_mul _),
      integral_const_mul, integral_const_mul, integral_kern0 hσ, integral_kern0 one_pos]
    ring
  · exact integral_kern0 one_pos
  · exact integral_kern0 (by norm_num : (0 : ℝ) < 32)

include hσ in
theorem hasFDerivAt_kern (s : Scale) (u : ℂ) : HasFDerivAt (kern Cst σ s) (dk Cst σ s u) u := by
  cases s
  · exact ((hasFDerivAt_kern0 hσ u).const_mul _).add ((hasFDerivAt_kern0 one_pos u).const_mul _)
  · exact hasFDerivAt_kern0 one_pos u
  · exact hasFDerivAt_kern0 (by norm_num : (0 : ℝ) < 32) u

include hC hσ hσ1 hh in
theorem sval_norm_dk_le (s : Scale) (u : ℂ) : sval σ s * ‖dk Cst σ s u‖ ≤ 2 * kern Cst σ s u := by
  have scaled : ∀ t : ℝ, 0 < t → t * ‖dk0 t u‖ ≤ 2 * kern0 t u := by
    intro t ht
    have := mul_le_mul_of_nonneg_left (norm_dk0_le ht u) ht.le
    refine this.trans (le_of_eq ?_)
    field_simp
  cases s
  · have a : (0 : ℝ) ≤ 1 - Cst * σ ^ 2 := by linarith
    have b : 0 ≤ Cst * σ ^ 2 := mul_nonneg hC (sq_nonneg σ)
    have h1 := mul_le_mul_of_nonneg_left (scaled σ hσ) a
    have h2 := mul_le_mul_of_nonneg_left (scaled 1 one_pos) b
    rw [one_mul] at h2
    have h3 : ‖dk Cst σ .sharp u‖ ≤ (1 - Cst * σ ^ 2) * ‖dk0 σ u‖ + (Cst * σ ^ 2) * ‖dk0 1 u‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg a, Real.norm_of_nonneg b]
    have h4 := mul_le_mul_of_nonneg_left h3 hσ.le
    have h5 : σ * (Cst * σ ^ 2 * ‖dk0 1 u‖) ≤ Cst * σ ^ 2 * ‖dk0 1 u‖ :=
      mul_le_of_le_one_left (mul_nonneg b (norm_nonneg _)) hσ1
    simp only [sval, kern]
    linarith
  · exact scaled 1 one_pos
  · exact scaled 32 (by norm_num)

end Kern

/-! ### Second moments -/

/-- The second moment at scale one. -/
noncomputable def M2 : ℝ := ∫ t, t ^ 2 * kern1 1 t

theorem M2_nonneg : 0 ≤ M2 :=
  integral_nonneg fun t => mul_nonneg (sq_nonneg t) (kern1_pos one_pos t).le

theorem integrable_sq_kern1 {s : ℝ} (hs : 0 < s) : Integrable (fun t => t ^ 2 * kern1 s t) := by
  set δ : ℝ := min 1 (1 / (4 * s)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδs : 2 * δ ≤ 1 / (2 * s) := by
    have h := min_le_right 1 (1 / (4 * s))
    rw [← hδdef] at h
    have e : 1 / (2 * s) = 2 * (1 / (4 * s)) := by field_simp; ring
    linarith
  refine Integrable.mono' ((integrable_exp_mul_kern1 hs hδs).const_mul (1 / δ ^ 2))
    (((continuous_pow 2).mul (continuous_kern1 s)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (kern1_pos hs t).le)]
  have h1 := sq_le_exp hδ hδ1 (abs_nonneg t)
  have h2 : t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have h3 := mul_le_mul_of_nonneg_right (h2.trans h1) (kern1_pos hs t).le
  refine h3.trans (le_of_eq ?_)
  ring

theorem integral_sq_kern1 {s : ℝ} (hs : 0 < s) : ∫ t, t ^ 2 * kern1 s t = s ^ 2 * M2 := by
  have e : ∀ t, t ^ 2 * kern1 s t = s * ((t / s) ^ 2 * kern1 1 (t / s)) := by
    intro t
    have hs' := hs.ne'
    have hz := Z1_pos.ne'
    rw [kern1_formula hs, kern1_formula one_pos, one_mul, ← bump_scale]
    field_simp
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => x ^ 2 * kern1 1 x) s, abs_of_pos hs,
    smul_eq_mul, M2]
  ring

theorem normSq_mul_kern0 (s : ℝ) (u : ℂ) :
    ‖u‖ ^ 2 * kern0 s u = (u.re ^ 2 * kern1 s u.re) * kern1 s u.im
      + kern1 s u.re * (u.im ^ 2 * kern1 s u.im) := by
  rw [Complex.sq_norm, Complex.normSq_apply, kern0]
  ring

theorem integrable_sq_kern0 {s : ℝ} (hs : 0 < s) : Integrable (fun u => ‖u‖ ^ 2 * kern0 s u) := by
  simp only [normSq_mul_kern0]
  exact (integrable_re_im (integrable_sq_kern1 hs) (integrable_kern1 hs)).add
    (integrable_re_im (integrable_kern1 hs) (integrable_sq_kern1 hs))

theorem integral_sq_kern0 {s : ℝ} (hs : 0 < s) : ∫ u : ℂ, ‖u‖ ^ 2 * kern0 s u = 2 * s ^ 2 * M2 := by
  simp only [normSq_mul_kern0]
  rw [integral_add (integrable_re_im (integrable_sq_kern1 hs) (integrable_kern1 hs))
      (integrable_re_im (integrable_kern1 hs) (integrable_sq_kern1 hs)),
    integral_re_im (fun t => t ^ 2 * kern1 s t) (kern1 s), integral_re_im (kern1 s) fun t => t ^ 2 * kern1 s t,
    integral_sq_kern1 hs, integral_kern1 hs]
  ring

/-! ### The unsmoothed rule -/

theorem measurable_w0 (one : Bool) (k ℓ : Z2) : Measurable (fun y : ℂ => w0 one y k ℓ) := by
  have hc : ∀ i : Fin 2, Measurable fun y : ℂ => (![y.re, y.im] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    exacts [measurable_re, measurable_im]
  unfold w0
  cases one
  · simp only [Bool.false_eq_true, if_false]
    refine Measurable.ite ?_ ?_ measurable_const
    · simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => measurableSet_eq_fun measurable_const (hc i).floor
    · refine Finset.measurable_prod _ fun i _ => ?_
      refine Measurable.ite (MeasurableSet.const _) ((hc i).sub measurable_const) ?_
      exact Measurable.ite (MeasurableSet.const _) (measurable_const.sub ((hc i).sub measurable_const))
        measurable_const
  · simp only [if_true]
    refine Measurable.ite ?_ ?_ measurable_const
    · simp only [Set.setOf_forall, round_eq]
      exact MeasurableSet.iInter fun i =>
        measurableSet_eq_fun measurable_const ((hc i).add measurable_const).floor
    · refine Finset.measurable_prod _ fun i _ => ?_
      refine Measurable.ite (MeasurableSet.const _)
        (((hc i).sub measurable_const).add measurable_const) ?_
      exact Measurable.ite (MeasurableSet.const _) (measurable_const.sub ((hc i).sub measurable_const))
        measurable_const

/-- The partners of `k`. -/
def partL (k : Z2) : Finset Z2 := Fintype.piFinset fun i => {k i, k i - 1}

/-- The partners of `ℓ`. -/
def partK (ℓ : Z2) : Finset Z2 := Fintype.piFinset fun i => {ℓ i + 1, ℓ i}

theorem mem_partL {k ℓ : Z2} : ℓ ∈ partL k ↔ Compatible k ℓ := by
  unfold partL Compatible
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem mem_partK {k ℓ : Z2} : k ∈ partK ℓ ↔ Compatible k ℓ := by
  unfold partK Compatible
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem card_partL (k : Z2) : (partL k).card ≤ 4 := by
  unfold partL
  rw [Fintype.card_piFinset, Fin.prod_univ_two]
  exact Nat.mul_le_mul (Finset.card_le_two) (Finset.card_le_two)

theorem card_partK (ℓ : Z2) : (partK ℓ).card ≤ 4 := by
  unfold partK
  rw [Fintype.card_piFinset, Fin.prod_univ_two]
  exact Nat.mul_le_mul (Finset.card_le_two) (Finset.card_le_two)

/-- The unsmoothed rule is a probability. -/
theorem hasSum_w0 (one : Bool) (y : ℂ) : HasSum (fun a : Z2 × Z2 => w0 one y a.1 a.2) 1 := by
  set y' : Fin 2 → ℝ := ![y.re, y.im] with hy'
  cases one
  · set l : Z2 := fun i => ⌊y' i⌋ with hl
    have total : ∑ a ∈ partK l ×ˢ {l}, w0 false y a.1 a.2 = 1 := by
      rw [Finset.sum_product]
      simp only [Finset.sum_singleton]
      have e : ∀ k : Z2, w0 false y k l
          = ∏ i, (if k i = l i + 1 then y' i - l i else if k i = l i then 1 - (y' i - l i) else 0) := by
        intro k
        unfold w0
        simp only [← hy', Bool.false_eq_true, if_false]
        exact if_pos fun i => rfl
      simp only [e]
      unfold partK
      rw [← Finset.prod_univ_sum (fun i => ({l i + 1, l i} : Finset ℤ))
        fun i x => if x = l i + 1 then y' i - l i else if x = l i then 1 - (y' i - l i) else 0]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [Finset.sum_pair (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]
      ring
    rw [← total]
    refine hasSum_sum_of_ne_finset_zero fun a ha => ?_
    by_contra hne
    apply ha
    have h1 : ∀ i, a.2 i = ⌊y' i⌋ := by
      by_contra h
      apply hne
      unfold w0
      simp only [← hy', Bool.false_eq_true, if_false]
      exact if_neg h
    have h2 : a.2 = l := funext h1
    have h3 := ((w0_facts false y a.1 a.2).2.2 hne).1
    rw [Finset.mem_product, Finset.mem_singleton, mem_partK, ← h2]
    exact ⟨h3, rfl⟩
  · set r : Z2 := fun i => round (y' i) with hr
    have total : ∑ a ∈ {r} ×ˢ partL r, w0 true y a.1 a.2 = 1 := by
      rw [Finset.sum_product]
      simp only [Finset.sum_singleton]
      have e : ∀ ℓ : Z2, w0 true y r ℓ
          = ∏ i, (if ℓ i = r i then y' i - r i + 1 / 2
              else if ℓ i = r i - 1 then 1 / 2 - (y' i - r i) else 0) := by
        intro ℓ
        unfold w0
        simp only [← hy', if_true]
        exact if_pos fun i => rfl
      simp only [e]
      unfold partL
      rw [← Finset.prod_univ_sum (fun i => ({r i, r i - 1} : Finset ℤ))
        fun i x => if x = r i then y' i - r i + 1 / 2 else if x = r i - 1 then 1 / 2 - (y' i - r i) else 0]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [Finset.sum_pair (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]
      ring
    rw [← total]
    refine hasSum_sum_of_ne_finset_zero fun a ha => ?_
    by_contra hne
    apply ha
    have h1 : ∀ i, a.1 i = round (y' i) := by
      by_contra h
      apply hne
      unfold w0
      simp only [← hy', if_true]
      exact if_neg h
    have h2 : a.1 = r := funext h1
    have h3 := ((w0_facts true y a.1 a.2).2.2 hne).1
    rw [Finset.mem_product, Finset.mem_singleton, mem_partL, ← h2]
    exact ⟨rfl, h3⟩

/-- On a square of side `1/2` about a point near `k`, the rule is at least `1/16`. -/
theorem le_w0 (one : Bool) {k ℓ : Z2} (h : Compatible k ℓ) :
    ∃ y0 : Fin 2 → ℝ, (∀ i, |y0 i - k i| ≤ 1 / 2) ∧
      ∀ y : ℂ, |y.re - y0 0| ≤ 1 / 4 → |y.im - y0 1| ≤ 1 / 4 → 1 / 16 ≤ w0 one y k ℓ := by
  have prod : ∀ f : Fin 2 → ℝ, (∀ i, 1 / 4 ≤ f i) → (1 : ℝ) / 16 ≤ ∏ i, f i := by
    intro f hf
    rw [Fin.prod_univ_two]
    have := mul_le_mul (hf 0) (hf 1) (by norm_num) (le_trans (by norm_num) (hf 0))
    linarith
  cases one
  · refine ⟨fun i => ℓ i + 1 / 2, fun i => ?_, fun y h0 h1 => ?_⟩
    · dsimp only
      rcases h i with hi | hi
      · have e : (ℓ i : ℝ) = k i := by exact_mod_cast (show ℓ i = k i by omega)
        rw [e, add_sub_cancel_left, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      · have e : (ℓ i : ℝ) = k i - 1 := by exact_mod_cast (show ℓ i = k i - 1 by omega)
        rw [e, abs_le]
        constructor <;> linarith
    · set y' : Fin 2 → ℝ := ![y.re, y.im] with hy'
      have hb : ∀ i, 1 / 4 ≤ y' i - ℓ i ∧ y' i - ℓ i ≤ 3 / 4 := by
        intro i
        fin_cases i
        · have := abs_le.mp h0
          change 1 / 4 ≤ y.re - ℓ 0 ∧ y.re - ℓ 0 ≤ 3 / 4
          constructor <;> linarith [this.1, this.2]
        · have := abs_le.mp h1
          change 1 / 4 ≤ y.im - ℓ 1 ∧ y.im - ℓ 1 ≤ 3 / 4
          constructor <;> linarith [this.1, this.2]
      have hfl : ∀ i, ℓ i = ⌊y' i⌋ := fun i => by
        symm
        rw [Int.floor_eq_iff]
        constructor <;> linarith [hb i]
      unfold w0
      simp only [← hy', Bool.false_eq_true, if_false]
      rw [if_pos hfl]
      refine prod _ fun i => ?_
      have := hb i
      rcases h i with hi | hi
      · rw [if_neg (by omega), if_pos (by omega)]
        linarith [this.2]
      · rw [if_pos (by omega)]
        exact this.1
  · refine ⟨fun i => k i, fun i => by simp, fun y h0 h1 => ?_⟩
    set y' : Fin 2 → ℝ := ![y.re, y.im] with hy'
    have hb : ∀ i, |y' i - k i| ≤ 1 / 4 := by
      intro i
      fin_cases i
      exacts [h0, h1]
    have hr : ∀ i, k i = round (y' i) := fun i => by
      symm
      rw [round_eq, Int.floor_eq_iff]
      have := abs_le.mp (hb i)
      constructor <;> linarith [this.1, this.2]
    unfold w0
    simp only [← hy', if_true]
    rw [if_pos hr]
    refine prod _ fun i => ?_
    have := abs_le.mp (hb i)
    rcases h i with hi | hi
    · rw [if_pos (by omega)]
      linarith [this.1]
    · rw [if_neg (by omega), if_pos (by omega)]
      linarith [this.2]

/-! ### The weights -/

theorem integrable_w0_mul (one : Bool) (ζ : ℂ) (k ℓ : Z2) {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (fun u => w0 one (ζ - u) k ℓ * f u) := by
  refine hf.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun u => ?_)
  · exact ((measurable_w0 one k ℓ).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · obtain ⟨h0, h1, _⟩ := w0_facts one (ζ - u) k ℓ
    rwa [Real.norm_of_nonneg h0]

/-- The mass of a one-dimensional kernel on the window of length two about `a`. -/
noncomputable def Iw (s a : ℝ) : ℝ := ∫ t in Set.Icc (a - 1) (a + 1), kern1 s t

theorem Iw_nonneg {s : ℝ} (hs : 0 < s) (a : ℝ) : 0 ≤ Iw s a :=
  setIntegral_nonneg measurableSet_Icc fun t _ => (kern1_pos hs t).le

/-- The rule lives on the window, so its integral against a product kernel is bounded by the masses. -/
theorem integral_w0_kern0_le (one : Bool) (ζ : ℂ) (k ℓ : Z2) {s : ℝ} (hs : 0 < s) :
    ∫ u, w0 one (ζ - u) k ℓ * kern0 s u ≤ Iw s (ζ.re - k 0) * Iw s (ζ.im - k 1) := by
  set J0 := Set.Icc (ζ.re - k 0 - 1) (ζ.re - k 0 + 1) with hJ0
  set J1 := Set.Icc (ζ.im - k 1 - 1) (ζ.im - k 1 + 1) with hJ1
  have e : Iw s (ζ.re - k 0) * Iw s (ζ.im - k 1)
      = ∫ u : ℂ, J0.indicator (kern1 s) u.re * J1.indicator (kern1 s) u.im := by
    rw [integral_re_im, integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc]
    rfl
  rw [e]
  refine integral_mono (integrable_w0_mul one ζ k ℓ (integrable_kern0 hs))
    (integrable_re_im ((integrable_kern1 hs).indicator measurableSet_Icc)
      ((integrable_kern1 hs).indicator measurableSet_Icc)) fun u => ?_
  obtain ⟨h0, h1, hsupp⟩ := w0_facts one (ζ - u) k ℓ
  have nonneg : ∀ (J : Set ℝ) (t : ℝ), 0 ≤ J.indicator (kern1 s) t := fun J t =>
    Set.indicator_nonneg (fun x _ => (kern1_pos hs x).le) t
  by_cases hz : w0 one (ζ - u) k ℓ = 0
  · simp only [hz, zero_mul]
    exact mul_nonneg (nonneg _ _) (nonneg _ _)
  obtain ⟨_, a0, a1⟩ := hsupp hz
  have m0 : u.re ∈ J0 := by
    have := abs_le.mp a0
    rw [sub_re] at this
    constructor <;> linarith [this.1, this.2]
  have m1 : u.im ∈ J1 := by
    have := abs_le.mp a1
    rw [sub_im] at this
    constructor <;> linarith [this.1, this.2]
  simp only [Set.indicator_of_mem m0, Set.indicator_of_mem m1]
  exact mul_le_of_le_one_left (kern0_nonneg hs u) h1

/-- The constant of the upper tail. -/
noncomputable def A : ℝ := Real.exp 2 + 2 * Real.exp 1 / Z1

theorem A_pos : 0 < A := add_pos (Real.exp_pos _) (div_pos (by positivity) Z1_pos)

theorem Iw_le_of_bound {s a B : ℝ} (hs : 0 < s) (h : ∀ t ∈ Set.Icc (a - 1) (a + 1), kern1 s t ≤ B) :
    Iw s a ≤ 2 * B := by
  have h1 : Iw s a ≤ ∫ _ in Set.Icc (a - 1) (a + 1), B :=
    setIntegral_mono_on (integrable_kern1 hs).integrableOn (integrableOn_const (by simp))
      measurableSet_Icc h
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at h1
  linarith

theorem abs_window {a t : ℝ} (h : t ∈ Set.Icc (a - 1) (a + 1)) : |a| - 1 ≤ |t| := by
  have h1 : |a - t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have := abs_sub_abs_le_abs_sub a t
  linarith

/-- The upper tail at the scales at most one, with exponent one. -/
theorem Iw_small {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (a : ℝ) : Iw s a ≤ A * Real.exp (-|a|) := by
  have hz := Z1_pos
  by_cases ha : |a| ≤ 2
  · have h1 : Iw s a ≤ 1 := by
      rw [← integral_kern1 hs]
      exact setIntegral_le_integral (integrable_kern1 hs)
        (Filter.Eventually.of_forall fun t => (kern1_pos hs t).le)
    have h2 : 1 ≤ Real.exp 2 * Real.exp (-|a|) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have h3 : Real.exp 2 * Real.exp (-|a|) ≤ A * Real.exp (-|a|) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le
    linarith
  · have pt : ∀ t ∈ Set.Icc (a - 1) (a + 1), kern1 s t ≤ Real.exp (1 - |a|) / Z1 := by
      intro t ht
      have h1 := abs_window ht
      have ht1 : 1 ≤ |t| := by linarith
      -- the factor `1/s` is paid by the decay away from the origin
      have h2 : Real.exp (-(|t| / s)) / s ≤ Real.exp (-|t|) := by
        have hx : 1 ≤ 1 / s := (one_le_div hs).mpr hs1
        have h3 : 1 / s ≤ Real.exp (|t| * (1 / s - 1)) := by
          have h4 := Real.add_one_le_exp (1 / s - 1)
          rw [sub_add_cancel] at h4
          exact h4.trans (Real.exp_le_exp.mpr (le_mul_of_one_le_left (by linarith) ht1))
        have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(|t| / s))).le
        rw [mul_one_div, ← Real.exp_add] at h5
        refine h5.trans (Real.exp_le_exp.mpr (le_of_eq ?_))
        ring
      rw [kern1_formula hs, ← div_div]
      refine div_le_div_of_nonneg_right ?_ hz.le
      refine (div_le_div_of_nonneg_right (bump_le s t) hs.le).trans (h2.trans ?_)
      exact Real.exp_le_exp.mpr (by linarith)
    refine (Iw_le_of_bound hs pt).trans ?_
    have e : 2 * (Real.exp (1 - |a|) / Z1) = 2 * Real.exp 1 / Z1 * Real.exp (-|a|) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.exp_pos _).le

/-- The upper tail at scale `32`. -/
theorem Iw_32 (a : ℝ) : Iw 32 a ≤ A * Real.exp (-(1 / 32 * |a|)) := by
  have h32 : (0 : ℝ) < 32 := by norm_num
  have hz := Z1_pos
  have pt : ∀ t ∈ Set.Icc (a - 1) (a + 1), kern1 32 t ≤ Real.exp (1 - 1 / 32 * |a|) / Z1 := by
    intro t ht
    have h1 := abs_window ht
    rw [kern1_formula h32, ← div_div]
    refine div_le_div_of_nonneg_right ?_ hz.le
    have h2 := bump_le 32 t
    have h3 : Real.exp (-(|t| / 32)) ≤ Real.exp (1 - 1 / 32 * |a|) :=
      Real.exp_le_exp.mpr (by linarith)
    have h4 : M0.bump 32 t / 32 ≤ M0.bump 32 t := by
      linarith [bump_pos 32 t]
    exact h4.trans (h2.trans h3)
  refine (Iw_le_of_bound h32 pt).trans ?_
  have e : 2 * (Real.exp (1 - 1 / 32 * |a|) / Z1) = 2 * Real.exp 1 / Z1 * Real.exp (-(1 / 32 * |a|)) := by
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.exp_pos _).le

theorem two_windows {s γ a b : ℝ} (hs : 0 < s) (ha : Iw s a ≤ A * Real.exp (-(γ * |a|)))
    (hb : Iw s b ≤ A * Real.exp (-(γ * |b|))) : Iw s a * Iw s b ≤ A ^ 2 * Real.exp (-γ * (|a| + |b|)) := by
  refine (mul_le_mul ha hb (Iw_nonneg hs b) (mul_nonneg A_pos.le (Real.exp_pos _).le)).trans (le_of_eq ?_)
  have e : -γ * (|a| + |b|) = -(γ * |a|) + -(γ * |b|) := by ring
  rw [e, Real.exp_add]
  ring

theorem Wtail_eq (γ : ℝ) (ζ : ℂ) (k : Z2) :
    Wtail γ ζ (toC k) = Real.exp (-γ * (|ζ.re - k 0| + |ζ.im - k 1|)) := by
  unfold Wtail
  rw [abs_sub_comm ζ.re, abs_sub_comm ζ.im]
  rfl

section Weights

variable {Cst σ : ℝ} (hC : 0 ≤ Cst) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hh : Cst * σ ^ 2 ≤ 1 / 2)

include hC hσ hh in
theorem wt_nonneg (s : Scale) (one : Bool) (ζ : ℂ) (k ℓ : Z2) : 0 ≤ wt_a Cst σ s one ζ k ℓ :=
  integral_nonneg fun u => mul_nonneg (w0_facts one (ζ - u) k ℓ).1 (kern_nonneg hC hσ hh s u)

include hC hσ hσ1 hh in
theorem wt_le (s : Scale) (one : Bool) (ζ : ℂ) (k ℓ : Z2) {γ : ℝ} (hγ : Allowed s γ) :
    wt_a Cst σ s one ζ k ℓ ≤ A ^ 2 * Wtail γ ζ (toC k) := by
  rw [Wtail_eq]
  -- a window at a scale at most one satisfies both exponents
  have small : ∀ t : ℝ, 0 < t → t ≤ 1 → γ ≤ 1 →
      ∫ u, w0 one (ζ - u) k ℓ * kern0 t u
        ≤ A ^ 2 * Real.exp (-γ * (|ζ.re - k 0| + |ζ.im - k 1|)) := by
    intro t ht ht1 hγ1
    have w : ∀ a : ℝ, Iw t a ≤ A * Real.exp (-(γ * |a|)) := fun a =>
      (Iw_small ht ht1 a).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_left (abs_nonneg a) hγ1))) A_pos.le)
    exact (integral_w0_kern0_le one ζ k ℓ ht).trans (two_windows ht (w _) (w _))
  have hγ1 : γ ≤ 1 := by
    rcases hγ with h | h
    · rw [h]; norm_num
    · exact h.1.le
  cases s with
  | sharp =>
    have a : (0 : ℝ) ≤ 1 - Cst * σ ^ 2 := by linarith
    have b : 0 ≤ Cst * σ ^ 2 := mul_nonneg hC (sq_nonneg σ)
    have split : wt_a Cst σ .sharp one ζ k ℓ
        = (1 - Cst * σ ^ 2) * (∫ u, w0 one (ζ - u) k ℓ * kern0 σ u)
          + Cst * σ ^ 2 * ∫ u, w0 one (ζ - u) k ℓ * kern0 1 u := by
      unfold wt_a
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((integrable_w0_mul one ζ k ℓ (integrable_kern0 hσ)).const_mul _)
          ((integrable_w0_mul one ζ k ℓ (integrable_kern0 one_pos)).const_mul _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [kern]
      ring
    rw [split]
    have h1 := mul_le_mul_of_nonneg_left (small σ hσ hσ1 hγ1) a
    have h2 := mul_le_mul_of_nonneg_left (small 1 one_pos le_rfl hγ1) b
    linarith
  | one => exact small 1 one_pos le_rfl hγ1
  | thirtytwo =>
    have hγ' : γ = 1 / 32 := by
      rcases hγ with h | h
      · exact h
      · exact absurd rfl h.2
    subst hγ'
    have h32 : (0 : ℝ) < 32 := by norm_num
    exact (integral_w0_kern0_le one ζ k ℓ h32).trans (two_windows h32 (Iw_32 _) (Iw_32 _))

include hC hσ hh in
/-- The derivative of a weight in the phase is bounded by the weight divided by the scale. -/
theorem wt_deriv (hσ1 : σ ≤ 1) (s : Scale) (one : Bool) (ζ : ℂ) (k ℓ : Z2) :
    DifferentiableAt ℝ (fun z => wt_a Cst σ s one z k ℓ) ζ ∧
      sval σ s * ‖fderiv ℝ (fun z => wt_a Cst σ s one z k ℓ) ζ‖ ≤ 2 * wt_a Cst σ s one ζ k ℓ := by
  have hs := sval_pos hσ s
  set F : ℂ → ℂ → ℝ := fun z v => w0 one v k ℓ * kern Cst σ s (z - v) with hF
  set F' : ℂ → ℂ → (ℂ →L[ℝ] ℝ) := fun z v => w0 one v k ℓ • dk Cst σ s (z - v) with hF'
  have swap : ∀ z, wt_a Cst σ s one z k ℓ = ∫ v, F z v := by
    intro z
    unfold wt_a
    rw [← integral_sub_left_eq_self (F z) volume z]
    simp only [hF, sub_sub_cancel]
  set S : Set ℂ := Metric.closedBall (toC k) 2 with hS
  have supp : ∀ v, w0 one v k ℓ ≠ 0 → v ∈ S := by
    intro v hv
    obtain ⟨_, a0, a1⟩ := (w0_facts one v k ℓ).2.2 hv
    rw [hS, Metric.mem_closedBall, dist_eq_norm]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have e0 : (v - toC k).re = v.re - k 0 := rfl
    have e1 : (v - toC k).im = v.im - k 1 := rfl
    rw [e0, e1]
    linarith
  -- a bound for the derivative, uniform in the point
  have bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ w, ‖dk Cst σ s w‖ ≤ B := by
    have k1 : ∀ t : ℝ, 0 < t → ∀ x, kern1 t x ≤ 1 / (t * Z1) := by
      intro t ht x
      rw [kern1_formula ht]
      refine div_le_div_of_nonneg_right ?_ (mul_pos ht Z1_pos).le
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
    have k0 : ∀ t : ℝ, 0 < t → ∀ w, kern0 t w ≤ (1 / (t * Z1)) ^ 2 := by
      intro t ht w
      rw [sq]
      exact mul_le_mul (k1 t ht _) (k1 t ht _) (kern1_pos ht _).le
        (div_nonneg zero_le_one (mul_pos ht Z1_pos).le)
    have kb : ∃ B : ℝ, 0 ≤ B ∧ ∀ w, kern Cst σ s w ≤ B := by
      cases s with
      | sharp =>
        have a : (0 : ℝ) ≤ 1 - Cst * σ ^ 2 := by linarith
        have b : 0 ≤ Cst * σ ^ 2 := mul_nonneg hC (sq_nonneg σ)
        exact ⟨_, add_nonneg (mul_nonneg a (sq_nonneg _)) (mul_nonneg b (sq_nonneg _)), fun w =>
          add_le_add (mul_le_mul_of_nonneg_left (k0 σ hσ w) a) (mul_le_mul_of_nonneg_left (k0 1 one_pos w) b)⟩
      | one => exact ⟨_, sq_nonneg _, k0 1 one_pos⟩
      | thirtytwo => exact ⟨_, sq_nonneg _, k0 32 (by norm_num)⟩
    obtain ⟨B, hB, h⟩ := kb
    refine ⟨2 * B / sval σ s, div_nonneg (by linarith) hs.le, fun w => ?_⟩
    rw [le_div_iff₀ hs, mul_comm]
    exact (sval_norm_dk_le hC hσ hσ1 hh s w).trans (by linarith [h w])
  obtain ⟨B, hB, hdk⟩ := bdd
  have mw : AEStronglyMeasurable (fun v => w0 one v k ℓ) volume :=
    (measurable_w0 one k ℓ).aestronglyMeasurable
  have intF : ∀ z, Integrable (F z) := by
    intro z
    refine ((integrable_kern hσ s).comp_sub_left z).bdd_mul (c := 1) mw
      (Filter.Eventually.of_forall fun v => ?_)
    obtain ⟨h0, h1, _⟩ := w0_facts one v k ℓ
    rwa [Real.norm_of_nonneg h0]
  have measF' : AEStronglyMeasurable (F' ζ) volume :=
    mw.smul ((continuous_dk s).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have bound : ∀ v z, ‖F' z v‖ ≤ S.indicator (fun _ => B) v := by
    intro v z
    obtain ⟨h0, h1, _⟩ := w0_facts one v k ℓ
    simp only [hF', norm_smul, Real.norm_of_nonneg h0]
    by_cases hz : w0 one v k ℓ = 0
    · rw [hz, zero_mul]
      exact Set.indicator_nonneg (fun _ _ => hB) v
    rw [Set.indicator_of_mem (supp v hz)]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hdk _)
  have intb : Integrable (S.indicator fun _ => B) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (measure_closedBall_lt_top.ne))
  have diff : ∀ v z, HasFDerivAt (fun y => F y v) (F' z v) z := by
    intro v z
    have h1 := (hasFDerivAt_kern (Cst := Cst) hσ s (z - v)).comp z ((hasFDerivAt_id z).sub_const v)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.const_mul (w0 one v k ℓ)
  have main : HasFDerivAt (fun z => ∫ v, F z v) (∫ v, F' ζ v) ζ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun z => (intF z).aestronglyMeasurable) (intF ζ) measF'
      (Filter.Eventually.of_forall fun v z _ => bound v z) intb
      (Filter.Eventually.of_forall fun v z _ => diff v z)
  have fe : (fun z => wt_a Cst σ s one z k ℓ) = fun z => ∫ v, F z v := funext swap
  rw [fe, swap ζ]
  refine ⟨main.differentiableAt, ?_⟩
  rw [main.fderiv]
  have h1 : ‖∫ v, F' ζ v‖ ≤ ∫ v, 2 / sval σ s * F ζ v := by
    refine norm_integral_le_of_norm_le ((intF ζ).const_mul _) (Filter.Eventually.of_forall fun v => ?_)
    obtain ⟨h0, _, _⟩ := w0_facts one v k ℓ
    simp only [hF', hF, norm_smul, Real.norm_of_nonneg h0]
    have h2 := sval_norm_dk_le hC hσ hσ1 hh s (ζ - v)
    have h3 : ‖dk Cst σ s (ζ - v)‖ ≤ 2 / sval σ s * kern Cst σ s (ζ - v) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs, mul_comm]
      exact h2
    exact (mul_le_mul_of_nonneg_left h3 h0).trans (le_of_eq (by ring))
  rw [integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hs.le
  refine h2.trans (le_of_eq ?_)
  field_simp

include hC hσ hσ1 hh in
/-- A sum of at most four weights, with its derivative. -/
theorem sum_weights (s : Scale) (one : Bool) (ζ : ℂ) (P : Finset (Z2 × Z2)) (hP : P.card ≤ 4) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ p ∈ P, wt_a Cst σ s one ζ p.1 p.2 ≤ B) :
    DifferentiableAt ℝ (fun z => ∑ p ∈ P, wt_a Cst σ s one z p.1 p.2) ζ ∧
      (∑ p ∈ P, wt_a Cst σ s one ζ p.1 p.2)
        + sval σ s * ‖fderiv ℝ (fun z => ∑ p ∈ P, wt_a Cst σ s one z p.1 p.2) ζ‖ ≤ 12 * B := by
  have hs := sval_pos hσ s
  have d := fun p : Z2 × Z2 => wt_deriv hC hσ hh hσ1 s one ζ p.1 p.2
  refine ⟨DifferentiableAt.fun_sum fun p _ => (d p).1, ?_⟩
  rw [fderiv_fun_sum fun p _ => (d p).1]
  have h1 := mul_le_mul_of_nonneg_left (norm_sum_le P fun p => fderiv ℝ (fun z => wt_a Cst σ s one z p.1 p.2) ζ)
    hs.le
  rw [Finset.mul_sum] at h1
  have h2 : ∑ p ∈ P, (wt_a Cst σ s one ζ p.1 p.2
      + sval σ s * ‖fderiv ℝ (fun z => wt_a Cst σ s one z p.1 p.2) ζ‖) ≤ ∑ _p ∈ P, 3 * B :=
    Finset.sum_le_sum fun p hp => by
      have := (d p).2
      have := h p hp
      linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : (P.card : ℝ) * (3 * B) ≤ 4 * (3 * B) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hP) (by linarith)
  linarith

end Weights

end E2a

open M0 E2a

theorem kernFacts_holds : kernFacts := by
  refine ⟨2, fun Cst hC => ⟨2 * M2 * (1 + Cst), fun σ hσ hσ1 hh s => ?_⟩⟩
  have h32 : (0 : ℝ) < 32 := by norm_num
  have b : 0 ≤ Cst * σ ^ 2 := mul_nonneg hC (sq_nonneg σ)
  have hM := M2_nonneg
  have split : (fun u : ℂ => ‖u‖ ^ 2 * kern Cst σ .sharp u)
      = fun u => (1 - Cst * σ ^ 2) * (‖u‖ ^ 2 * kern0 σ u) + Cst * σ ^ 2 * (‖u‖ ^ 2 * kern0 1 u) := by
    funext u
    simp only [kern]
    ring
  refine ⟨fun u => ⟨kern_nonneg hC hσ hh s u, kern_neg s u⟩, integrable_kern hσ s, integral_kern hσ s,
    fun u => ⟨(hasFDerivAt_kern hσ s u).differentiableAt, ?_⟩, ?_, ?_⟩
  · rw [(hasFDerivAt_kern hσ s u).fderiv]
    exact sval_norm_dk_le hC hσ hσ1 hh s u
  · cases s with
    | sharp =>
      rw [split]
      exact ((integrable_sq_kern0 hσ).const_mul _).add ((integrable_sq_kern0 one_pos).const_mul _)
    | one => exact integrable_sq_kern0 one_pos
    | thirtytwo => exact integrable_sq_kern0 h32
  · have big : ∀ t : ℝ, 2 * t ^ 2 * M2 ≤ 2 * M2 * (1 + Cst) * t ^ 2 := by
      intro t
      have := mul_nonneg (mul_nonneg hM hC) (sq_nonneg t)
      linarith
    cases s with
    | sharp =>
      rw [split, integral_add ((integrable_sq_kern0 hσ).const_mul _) ((integrable_sq_kern0 one_pos).const_mul _),
        integral_const_mul, integral_const_mul, integral_sq_kern0 hσ, integral_sq_kern0 one_pos]
      have h1 : (1 - Cst * σ ^ 2) * (2 * σ ^ 2 * M2) ≤ 2 * σ ^ 2 * M2 :=
        mul_le_of_le_one_left (mul_nonneg (by positivity) hM) (by linarith)
      simp only [sval]
      linarith
    | one => exact (integral_sq_kern0 one_pos).le.trans (big 1)
    | thirtytwo => exact (integral_sq_kern0 h32).le.trans (big 32)

theorem weightUpper_holds : weightUpper := by
  have hA := A_pos
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine ⟨12 * A ^ 2 * Real.exp 1, by positivity, fun Cst σ hC hσ hσ1 hh s one ζ => ?_⟩
  have zero : ∀ k ℓ, ¬ Compatible k ℓ → wt_a Cst σ s one ζ k ℓ = 0 := fun k ℓ => wt_eq_zero Cst σ s one ζ
  -- the two marginals are finite sums
  have mK : ∀ (z : ℂ) (k : Z2), margK Cst σ s one z k
      = ∑ p ∈ (partL k).map ⟨fun ℓ => (k, ℓ), Prod.mk_right_injective k⟩, wt_a Cst σ s one z p.1 p.2 := by
    intro z k
    rw [Finset.sum_map]
    exact tsum_eq_sum fun ℓ hℓ => wt_eq_zero Cst σ s one z (mt mem_partL.mpr hℓ)
  have mL : ∀ (z : ℂ) (ℓ : Z2), margL Cst σ s one z ℓ
      = ∑ p ∈ (partK ℓ).map ⟨fun k => (k, ℓ), Prod.mk_left_injective ℓ⟩, wt_a Cst σ s one z p.1 p.2 := by
    intro z ℓ
    rw [Finset.sum_map]
    exact tsum_eq_sum fun k hk => wt_eq_zero Cst σ s one z (mt mem_partK.mpr hk)
  refine ⟨fun k ℓ => ⟨wt_nonneg hC hσ hh s one ζ k ℓ, zero k ℓ⟩, ?_,
    fun k ℓ => (wt_deriv hC hσ hh hσ1 s one ζ k ℓ).1, fun k => ?_, fun ℓ => ?_, fun γ hγ => ?_⟩
  · have key := hasSum_integral_of_dominated_convergence (μ := volume)
      (F := fun (a : Z2 × Z2) u => w0 one (ζ - u) a.1 a.2 * kern Cst σ s u)
      (f := kern Cst σ s) (fun (a : Z2 × Z2) u => w0 one (ζ - u) a.1 a.2 * kern Cst σ s u)
      (fun a => (integrable_w0_mul one ζ a.1 a.2 (integrable_kern hσ s)).aestronglyMeasurable)
    have tot : ∀ u, HasSum (fun a : Z2 × Z2 => w0 one (ζ - u) a.1 a.2 * kern Cst σ s u) (kern Cst σ s u) := by
      intro u
      have := (hasSum_w0 one (ζ - u)).mul_right (kern Cst σ s u)
      rwa [one_mul] at this
    rw [← integral_kern (Cst := Cst) hσ s]
    refine key (fun a => Filter.Eventually.of_forall fun u => le_of_eq ?_)
      (Filter.Eventually.of_forall fun u => (tot u).summable) ?_ (Filter.Eventually.of_forall tot)
    · exact Real.norm_of_nonneg (mul_nonneg (w0_facts one (ζ - u) a.1 a.2).1 (kern_nonneg hC hσ hh s u))
    · refine (integrable_kern (Cst := Cst) hσ s).congr (Filter.Eventually.of_forall fun u => ?_)
      exact (tot u).tsum_eq.symm
  · simp only [mK]
    exact DifferentiableAt.fun_sum fun p _ => (wt_deriv hC hσ hh hσ1 s one ζ p.1 p.2).1
  · simp only [mL]
    exact DifferentiableAt.fun_sum fun p _ => (wt_deriv hC hσ hh hσ1 s one ζ p.1 p.2).1
  have W0 : ∀ t : ℂ, 0 ≤ Wtail γ ζ t := fun t => (Real.exp_pos _).le
  have hγ0 : 0 ≤ γ ∧ γ ≤ 1 := by
    rcases hγ with h | h
    · rw [h]; norm_num
    · rw [h.1]; norm_num
  have up : ∀ X : ℝ, 0 ≤ X → 12 * (A ^ 2 * X) ≤ 12 * A ^ 2 * Real.exp 1 * X := by
    intro X hX
    have := mul_le_mul_of_nonneg_left he (mul_nonneg (show (0 : ℝ) ≤ 12 * A ^ 2 by positivity) hX)
    linarith
  refine ⟨fun k ℓ => ?_, fun k => ?_, fun ℓ => ?_⟩
  · have h1 := wt_le hC hσ hσ1 hh s one ζ k ℓ hγ
    have h2 := (wt_deriv hC hσ hh hσ1 s one ζ k ℓ).2
    have h3 := up _ (W0 (toC k))
    have h4 := mul_nonneg (sq_nonneg A) (W0 (toC k))
    linarith
  · simp only [mK]
    refine (sum_weights hC hσ hσ1 hh s one ζ _ (by rw [Finset.card_map]; exact card_partL k)
      (mul_nonneg (sq_nonneg A) (W0 (toC k))) fun p hp => ?_).2.trans (up _ (W0 _))
    obtain ⟨ℓ, _, rfl⟩ := Finset.mem_map.mp hp
    exact wt_le hC hσ hσ1 hh s one ζ k ℓ hγ
  · simp only [mL]
    refine (sum_weights hC hσ hσ1 hh s one ζ _ (by rw [Finset.card_map]; exact card_partK ℓ)
      (B := A ^ 2 * (Real.exp 1 * Wtail γ ζ (toC ℓ + hhalf)))
      (mul_nonneg (sq_nonneg A) (mul_nonneg (Real.exp_pos _).le (W0 _))) fun p hp => ?_).2.trans
        (le_of_eq (by ring))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hp
    refine (wt_le hC hσ hσ1 hh s one ζ k ℓ hγ).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg A))
    -- the partner is at distance one from the centre of the face
    have hc := mem_partK.mp hk
    have half : ∀ i, |(ℓ i : ℝ) + 1 / 2 - k i| = 1 / 2 := by
      intro i
      rcases hc i with h | h
      · have e : (ℓ i : ℝ) = k i := by exact_mod_cast (show ℓ i = k i by omega)
        rw [e, add_sub_cancel_left, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      · have e : (ℓ i : ℝ) = k i - 1 := by exact_mod_cast (show ℓ i = k i - 1 by omega)
        rw [e, show (k i : ℝ) - 1 + 1 / 2 - k i = -(1 / 2) by ring, abs_neg,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have re : (toC ℓ + hhalf).re = ℓ 0 + 1 / 2 := by simp [hhalf, toC]
    have im : (toC ℓ + hhalf).im = ℓ 1 + 1 / 2 := by simp [hhalf, toC]
    have kre : (toC k).re = k 0 := rfl
    have kim : (toC k).im = k 1 := rfl
    unfold Wtail
    rw [← Real.exp_add, re, im, kre, kim]
    apply Real.exp_le_exp.mpr
    have t : ∀ (i : Fin 2) (z : ℝ), |(ℓ i : ℝ) + 1 / 2 - z| ≤ |(k i : ℝ) - z| + 1 / 2 := by
      intro i z
      have := abs_sub_le ((ℓ i : ℝ) + 1 / 2) (k i) z
      rw [half i] at this
      linarith
    have s2 := add_le_add (t 0 ζ.re) (t 1 ζ.im)
    have h5 := mul_le_mul_of_nonneg_left s2 hγ0.1
    nlinarith [hγ0.2]

theorem weightLower_holds : weightLower := by
  have hz := Z1_pos
  have h32 : (0 : ℝ) < 32 := by norm_num
  set B : ℝ := Real.exp (-2) / (64 * Z1) with hB
  have hB0 : 0 < B := div_pos (Real.exp_pos _) (by positivity)
  refine ⟨B ^ 2 / 16, by positivity, fun Cst σ hC hσ hσ1 hh one ζ k ℓ hkl => ?_⟩
  obtain ⟨y0, hy, hw⟩ := le_w0 one hkl
  set J0 := Set.Icc (ζ.re - y0 0 - 1 / 4) (ζ.re - y0 0 + 1 / 4) with hJ0
  set J1 := Set.Icc (ζ.im - y0 1 - 1 / 4) (ζ.im - y0 1 + 1 / 4) with hJ1
  -- the integral over the square bounds the weight from below
  have low : ∀ t : ℝ, 0 < t → ∀ m0 m1 : ℝ, 0 ≤ m0 → 0 ≤ m1 → (∀ x ∈ J0, m0 ≤ kern1 t x) →
      (∀ x ∈ J1, m1 ≤ kern1 t x) →
      (m0 / 2) * (m1 / 2) / 16 ≤ ∫ u, w0 one (ζ - u) k ℓ * kern0 t u := by
    intro t ht m0 m1 h0 h1 l0 l1
    have vol : ∀ (c m : ℝ), 0 ≤ m → ∫ x, (Set.Icc (c - 1 / 4) (c + 1 / 4)).indicator (fun _ => m) x = m / 2 := by
      intro c m _
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le (by linarith),
        smul_eq_mul]
      ring
    have e : (m0 / 2) * (m1 / 2) / 16
        = ∫ u : ℂ, 1 / 16 * (J0.indicator (fun _ => m0) u.re * J1.indicator (fun _ => m1) u.im) := by
      rw [integral_const_mul, integral_re_im, hJ0, hJ1, vol _ _ h0, vol _ _ h1]
      ring
    have ii : ∀ (c m : ℝ), Integrable ((Set.Icc (c - 1 / 4) (c + 1 / 4)).indicator fun _ : ℝ => m) := fun c m =>
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
    rw [e]
    refine integral_mono ((integrable_re_im (ii _ _) (ii _ _)).const_mul _)
      (integrable_w0_mul one ζ k ℓ (integrable_kern0 ht)) fun u => ?_
    have nn : 0 ≤ w0 one (ζ - u) k ℓ * kern0 t u :=
      mul_nonneg (w0_facts one (ζ - u) k ℓ).1 (kern0_nonneg ht u)
    by_cases a : u.re ∈ J0
    swap
    · simp only [Set.indicator_of_notMem a, zero_mul, mul_zero]
      exact nn
    by_cases b : u.im ∈ J1
    swap
    · simp only [Set.indicator_of_notMem b, mul_zero]
      exact nn
    simp only [Set.indicator_of_mem a, Set.indicator_of_mem b]
    have r : |(ζ - u).re - y0 0| ≤ 1 / 4 := by
      rw [sub_re, abs_le]
      constructor <;> linarith [a.1, a.2]
    have s : |(ζ - u).im - y0 1| ≤ 1 / 4 := by
      rw [sub_im, abs_le]
      constructor <;> linarith [b.1, b.2]
    exact mul_le_mul (hw _ r s) (mul_le_mul (l0 _ a) (l1 _ b) h1 (kern1_pos ht _).le)
      (mul_nonneg h0 h1) (w0_facts one (ζ - u) k ℓ).1
  have near : ∀ (i : Fin 2) (z x : ℝ), x ∈ Set.Icc (z - y0 i - 1 / 4) (z - y0 i + 1 / 4) →
      |x| ≤ |(k i : ℝ) - z| + 3 / 4 := by
    intro i z x hx
    have h1 := abs_le.mp (hy i)
    have h2 := le_abs_self ((k i : ℝ) - z)
    have h3 := neg_abs_le ((k i : ℝ) - z)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, hx.1, hx.2]
  set a0 : ℝ := |(k 0 : ℝ) - ζ.re| with ha0
  set a1 : ℝ := |(k 1 : ℝ) - ζ.im| with ha1
  have W : ∀ γ : ℝ, Wtail γ ζ (toC k) = Real.exp (-γ * (a0 + a1)) := fun γ => rfl
  -- scales one and thirty-two
  have at_scale : ∀ t γ : ℝ, 0 < t → γ = 1 / t → 1 ≤ t → t ≤ 32 →
      B ^ 2 / 16 * Wtail γ ζ (toC k) ≤ ∫ u, w0 one (ζ - u) k ℓ * kern0 t u := by
    intro t γ ht hγ ht1 ht32
    have pt : ∀ (a x : ℝ), 0 ≤ a → |x| ≤ a + 3 / 4 → Real.exp (-2) * Real.exp (-(γ * a)) / (32 * Z1) ≤ kern1 t x := by
      intro a x _ hx
      rw [kern1_formula ht, ← Real.exp_add]
      have h1 : Real.exp (-2 + -(γ * a)) ≤ M0.bump t x := by
        refine le_trans (Real.exp_le_exp.mpr ?_) (le_bump ht x)
        have h2 : |x| / t ≤ (a + 3 / 4) / t := div_le_div_of_nonneg_right hx ht.le
        have h3 : (a + 3 / 4) / t = γ * a + 3 / 4 / t := by rw [hγ]; ring
        have h4 : 3 / 4 / t ≤ 1 := by
          rw [div_le_one ht]; linarith
        linarith
      exact div_le_div₀ (bump_pos t x).le h1 (mul_pos ht hz)
        (mul_le_mul_of_nonneg_right ht32 hz.le)
    set m0 : ℝ := Real.exp (-2) * Real.exp (-(γ * a0)) / (32 * Z1) with hm0
    set m1 : ℝ := Real.exp (-2) * Real.exp (-(γ * a1)) / (32 * Z1) with hm1
    have n0 : 0 ≤ m0 := div_nonneg (by positivity) (by positivity)
    have n1 : 0 ≤ m1 := div_nonneg (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) (low t ht m0 m1 n0 n1
      (fun x hx => pt a0 x (abs_nonneg _) (near 0 ζ.re x hx))
      fun x hx => pt a1 x (abs_nonneg _) (near 1 ζ.im x hx))
    have ex : Real.exp (-γ * (a0 + a1)) = Real.exp (-(γ * a0)) * Real.exp (-(γ * a1)) := by
      rw [← Real.exp_add]; ring_nf
    rw [W, ex, hB, hm0, hm1]
    field_simp
    ring
  have one' := at_scale 1 1 one_pos (by norm_num) le_rfl (by norm_num)
  refine ⟨at_scale 32 (1 / 32) h32 rfl (by norm_num) le_rfl, one', ?_⟩
  -- the sharp kernel contains the kernel of scale one with weight `Cst σ²`
  have a : (0 : ℝ) ≤ 1 - Cst * σ ^ 2 := by linarith
  have b : 0 ≤ Cst * σ ^ 2 := mul_nonneg hC (sq_nonneg σ)
  have h1 : Cst * σ ^ 2 * (∫ u, w0 one (ζ - u) k ℓ * kern0 1 u) ≤ wt_a Cst σ .sharp one ζ k ℓ := by
    unfold wt_a
    rw [← integral_const_mul]
    refine integral_mono ((integrable_w0_mul one ζ k ℓ (integrable_kern0 one_pos)).const_mul _)
      (integrable_w0_mul one ζ k ℓ (integrable_kern hσ .sharp)) fun u => ?_
    have h0 := (w0_facts one (ζ - u) k ℓ).1
    have := mul_nonneg h0 (mul_nonneg a (kern0_nonneg hσ u))
    simp only [kern]
    linarith
  have h2 := mul_le_mul_of_nonneg_left one' b
  linarith

end FinalRotors

#print axioms FinalRotors.kernFacts_holds
#print axioms FinalRotors.weightUpper_holds
#print axioms FinalRotors.weightLower_holds
