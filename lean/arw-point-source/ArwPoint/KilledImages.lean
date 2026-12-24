/-
The killed walk on `{0, ..., s - 1}` by the method of images: it is the alternating sum of the free
kernel over the reflections in the two killed sites `-1` and `s`.
-/
import ArwPoint.PiecesA
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.ODE.ExistUnique

open MeasureTheory Filter Set
open scoped Topology

namespace ArwPoint

/-! ## The free kernel -/

lemma freeLine_neg (t : ℝ) (k : ℤ) : freeLine t (-k) = freeLine t k := by
  simp only [freeLine, Int.cast_neg, neg_mul, Real.cos_neg]

private lemma freeLine_zero (k : ℤ) : freeLine 0 k = if k = 0 then 1 else 0 := by
  have h : ∫ θ in (-Real.pi)..Real.pi, Real.cos (k * θ)
      = if k = 0 then 2 * Real.pi else 0 := by
    split_ifs with h
    · subst h
      simp
      ring
    · have hk : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 h
      rw [intervalIntegral.integral_comp_mul_left Real.cos hk, integral_cos, mul_neg, Real.sin_neg,
        Real.sin_int_mul_pi]
      simp
  unfold freeLine
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, h]
  split_ifs
  · field_simp
  · rw [mul_zero]

lemma freeLine_deriv (t : ℝ) (k : ℤ) :
    HasDerivAt (fun t => freeLine t k)
      ((freeLine t (k - 1) + freeLine t (k + 1)) / 2 - freeLine t k) t := by
  set F : ℤ → ℝ → ℝ → ℝ :=
    fun k x θ => Real.exp (-x * (1 - Real.cos θ)) * Real.cos (k * θ) with hF
  have hc : ∀ k x, Continuous (F k x) := fun k x => by
    simp only [hF]
    fun_prop
  have hi : ∀ k x, IntervalIntegrable (F k x) volume (-Real.pi) Real.pi :=
    fun k x => (hc k x).intervalIntegrable _ _
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x θ => F k x θ) (F' := fun x θ => -(1 - Real.cos θ) * F k x θ)
    (x₀ := t) (s := Ioo (t - 1) (t + 1)) (bound := fun _ => 2 * Real.exp (2 * (|t| + 1)))
    (a := -Real.pi) (b := Real.pi)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun x => (hc k x).aestronglyMeasurable) (hi k t)
    ((continuous_const.sub Real.continuous_cos).neg.mul (hc k t)).aestronglyMeasurable
    (Eventually.of_forall fun θ _ x hx => ?_) intervalIntegrable_const
    (Eventually.of_forall fun θ _ x _ => ?_)).2
  · have h' := h.const_mul (2 * Real.pi)⁻¹
    refine h'.congr_deriv ?_
    have e : ∀ θ, -(1 - Real.cos θ) * F k t θ
        = (F (k - 1) t θ + F (k + 1) t θ) / 2 - F k t θ := fun θ => by
      simp only [hF, Int.cast_sub, Int.cast_add, Int.cast_one, sub_mul, add_mul, one_mul,
        Real.cos_sub, Real.cos_add]
      ring
    simp only [e]
    rw [intervalIntegral.integral_sub (((hi _ _).add (hi _ _)).div_const 2) (hi _ _),
      intervalIntegral.integral_div, intervalIntegral.integral_add (hi _ _) (hi _ _)]
    simp only [freeLine, hF]
    ring
  · have h1 := Real.neg_one_le_cos θ
    have h2 := Real.cos_le_one θ
    have hx' : |x| ≤ |t| + 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, le_abs_self t, neg_abs_le t]
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    refine mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) ?_ (abs_nonneg _) zero_le_two
    simp only [hF]
    rw [abs_mul, Real.abs_exp]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
      (Real.exp_le_exp.2 ?_)
    calc -x * (1 - Real.cos θ) ≤ |x| * (1 - Real.cos θ) :=
          mul_le_mul_of_nonneg_right (neg_le_abs x) (by linarith)
      _ ≤ (|t| + 1) * 2 := mul_le_mul hx' (by linarith) (by linarith) (by positivity)
      _ = 2 * (|t| + 1) := mul_comm _ _
  · simp only [hF]
    refine ((((hasDerivAt_id x).neg.mul_const (1 - Real.cos θ)).exp).mul_const
      (Real.cos (k * θ))).congr_deriv ?_
    simp only [Pi.neg_apply, id]
    ring

lemma freeLine_le (hnn : ∀ t : ℝ, 0 ≤ t → ∀ k, 0 ≤ freeLine t k) {t T : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) (k : ℤ) : freeLine t k ≤ Real.exp T * freeLine T k := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => Real.exp x * freeLine x k)
      (Real.exp x * ((freeLine x (k - 1) + freeLine x (k + 1)) / 2)) x := fun x => by
    refine ((Real.hasDerivAt_exp x).mul (freeLine_deriv x k)).congr_deriv ?_
    ring
  have hm : MonotoneOn (fun x => Real.exp x * freeLine x k) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    have h1 := hnn x (le_of_lt hx) (k - 1)
    have h2 := hnn x (le_of_lt hx) (k + 1)
    exact mul_nonneg (Real.exp_pos x).le (by linarith)
  calc freeLine t k ≤ Real.exp t * freeLine t k :=
        le_mul_of_one_le_left (hnn t ht k) (Real.one_le_exp ht)
    _ ≤ Real.exp T * freeLine T k := hm ht (ht.trans htT) htT

/-! ## The periodised kernel -/

private noncomputable def perLine (s : ℕ) (t : ℝ) (z : ℤ) : ℝ :=
  ∑' m : ℤ, freeLine t (z + m * (2 * s + 2))

lemma summable_freeLine_period (hF : FreeLine) (s : ℕ) {t : ℝ} (ht : 0 ≤ t) (z : ℤ) :
    Summable fun m : ℤ => freeLine t (z + m * (2 * s + 2)) := by
  obtain ⟨C, hC⟩ := hF
  refine (hC t ht).2.1.summable.comp_injective (i := fun m : ℤ => z + m * (2 * s + 2))
    fun a b h => ?_
  exact mul_right_cancel₀ (by omega : (2 * (s : ℤ) + 2) ≠ 0) (add_left_cancel h)

private lemma perLine_neg (s : ℕ) (t : ℝ) (z : ℤ) : perLine s t (-z) = perLine s t z := by
  unfold perLine
  rw [← (Equiv.neg ℤ).tsum_eq fun m : ℤ => freeLine t (z + m * (2 * s + 2))]
  refine tsum_congr fun m => ?_
  rw [← freeLine_neg]
  congr 1
  simp only [Equiv.neg_apply]
  ring

private lemma perLine_add (s : ℕ) (t : ℝ) (z : ℤ) :
    perLine s t (z + (2 * s + 2)) = perLine s t z := by
  unfold perLine
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq fun m : ℤ => freeLine t (z + m * (2 * s + 2))]
  refine tsum_congr fun m => ?_
  congr 1
  simp only [Equiv.coe_addRight]
  ring

private lemma perLine_deriv (hF : FreeLine) (s : ℕ) {t : ℝ} (ht : 0 ≤ t) (z : ℤ) :
    HasDerivWithinAt (fun t => perLine s t z)
      ((perLine s t (z - 1) + perLine s t (z + 1)) / 2 - perLine s t z) (Ici 0) t := by
  have hnn : ∀ t : ℝ, 0 ≤ t → ∀ k, 0 ≤ freeLine t k := by
    obtain ⟨C, hC⟩ := hF
    exact fun t ht => (hC t ht).1
  have hcont : ∀ (T : ℝ), 0 ≤ T → ∀ w, ContinuousOn (fun t => perLine s t w) (Icc 0 T) := by
    intro T hT w
    refine continuousOn_tsum (fun m => ?_)
      ((summable_freeLine_period hF s hT w).mul_left (Real.exp T)) fun m x hx => ?_
    · exact (continuous_iff_continuousAt.2
        fun x => (freeLine_deriv x _).continuousAt).continuousOn
    · rw [Real.norm_of_nonneg (hnn x hx.1 _)]
      exact freeLine_le hnn hx.1 hx.2 _
  have hder : ∀ T x : ℝ, x ∈ Ioo 0 T → HasDerivAt (fun t => perLine s t z)
      ((perLine s x (z - 1) + perLine s x (z + 1)) / 2 - perLine s x z) x := by
    intro T x hx
    have hT : 0 ≤ T := (hx.1.trans hx.2).le
    have hS := fun w => summable_freeLine_period hF s hT w
    have e : ∀ m : ℤ, z + m * (2 * s + 2) - 1 = z - 1 + m * (2 * s + 2) ∧
        z + m * (2 * s + 2) + 1 = z + 1 + m * (2 * s + 2) := fun m => by constructor <;> ring
    have h := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
      (g := fun (m : ℤ) t => freeLine t (z + m * (2 * s + 2)))
      (g' := fun (m : ℤ) t => (freeLine t (z - 1 + m * (2 * s + 2))
        + freeLine t (z + 1 + m * (2 * s + 2))) / 2 - freeLine t (z + m * (2 * s + 2)))
      (u := fun m : ℤ => (Real.exp T * freeLine T (z - 1 + m * (2 * s + 2))
        + Real.exp T * freeLine T (z + 1 + m * (2 * s + 2))) / 2
        + Real.exp T * freeLine T (z + m * (2 * s + 2)))
      (t := Ioo 0 T) (y₀ := x) (y := x)
      (((((hS (z - 1)).mul_left _).add ((hS (z + 1)).mul_left _)).div_const 2).add
        ((hS z).mul_left _))
      isOpen_Ioo isPreconnected_Ioo
      (fun m y _ => by
        have := freeLine_deriv y (z + m * (2 * s + 2))
        rwa [(e m).1, (e m).2] at this)
      (fun m y hy => by
        have hb := fun k => freeLine_le hnn hy.1.le hy.2.le k
        have h0 := fun k => hnn y hy.1.le k
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hb (z - 1 + m * (2 * s + 2)), hb (z + 1 + m * (2 * s + 2)),
          hb (z + m * (2 * s + 2)), h0 (z - 1 + m * (2 * s + 2)), h0 (z + 1 + m * (2 * s + 2)),
          h0 (z + m * (2 * s + 2))])
      hx (summable_freeLine_period hF s hx.1.le z) hx
    have hx0 := fun w => summable_freeLine_period hF s hx.1.le w
    refine h.congr_deriv ?_
    rw [Summable.tsum_sub (((hx0 _).add (hx0 _)).div_const 2) (hx0 _), tsum_div_const,
      Summable.tsum_add (hx0 _) (hx0 _)]
    rfl
  rcases ht.eq_or_lt with rfl | ht'
  · refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 1)
      (fun x hx => (hder 1 x hx).differentiableAt.differentiableWithinAt) ?_
      (Ioo_mem_nhdsGT one_pos) ?_
    · exact ((hcont 1 zero_le_one z) 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self
    · have hlim : ∀ w, Tendsto (fun t => perLine s t w) (𝓝[>] 0) (𝓝 (perLine s 0 w)) := by
        intro w
        have h := ((hcont 1 zero_le_one w) 0 ⟨le_rfl, zero_le_one⟩).mono
          (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
        rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT one_pos] at h
      refine ((((hlim (z - 1)).add (hlim (z + 1))).div_const 2).sub (hlim z)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
      exact (hder 1 x hx).deriv.symm
  · exact (hder (t + 1) t ⟨ht', lt_add_one t⟩).hasDerivWithinAt

/-! ## The images -/

/-- The alternating sum of the free kernel over the images of the start. -/
noncomputable def reflLine (s : ℕ) (t : ℝ) (x y : ℤ) : ℝ :=
  ∑' m : ℤ, (freeLine t (y - x + m * (2 * s + 2)) - freeLine t (y + x + 2 + m * (2 * s + 2)))

private lemma reflLine_eq (hF : FreeLine) (s : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : ℤ) :
    reflLine s t x y = perLine s t (y - x) - perLine s t (y + x + 2) :=
  Summable.tsum_sub (summable_freeLine_period hF s ht _) (summable_freeLine_period hF s ht _)

private lemma reflLine_deriv (hF : FreeLine) (s : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : ℤ) :
    HasDerivWithinAt (fun t => reflLine s t x y)
      ((reflLine s t x (y - 1) + reflLine s t x (y + 1)) / 2 - reflLine s t x y) (Ici 0) t := by
  refine (((perLine_deriv hF s ht (y - x)).sub (perLine_deriv hF s ht (y + x + 2))).congr
    (fun u hu => reflLine_eq hF s hu x y) (reflLine_eq hF s ht x y)).congr_deriv ?_
  have e1 : y - 1 - x = y - x - 1 := by ring
  have e2 : y - 1 + x + 2 = y + x + 2 - 1 := by ring
  have e3 : y + 1 - x = y - x + 1 := by ring
  have e4 : y + 1 + x + 2 = y + x + 2 + 1 := by ring
  simp only [reflLine_eq hF s ht, e1, e2, e3, e4]
  ring

private lemma reflLine_boundary (hF : FreeLine) (s : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℤ) :
    reflLine s t x (-1) = 0 ∧ reflLine s t x s = 0 := by
  constructor
  · rw [reflLine_eq hF s ht, show -1 - x = -(x + 1) by ring, perLine_neg,
      show -1 + x + 2 = x + 1 by ring, sub_self]
  · rw [reflLine_eq hF s ht, show (s : ℤ) + x + 2 = -(s - x) + (2 * s + 2) by ring, perLine_add,
      perLine_neg, sub_self]

private lemma perLine_zero (s : ℕ) (z : ℤ) (h1 : -(2 * (s : ℤ) + 2) < z)
    (h2 : z < 2 * s + 2) : perLine s 0 z = if z = 0 then 1 else 0 := by
  unfold perLine
  rw [tsum_eq_single 0, zero_mul, add_zero, freeLine_zero]
  intro m hm
  rw [freeLine_zero, ite_eq_right]
  intro h
  refine hm ?_
  have h3 : -1 < m := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) (by omega : (0 : ℤ) ≤ 2 * s + 2)
    omega
  have h4 : m < 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) (by omega : (0 : ℤ) ≤ 2 * s + 2)
    omega
  omega

private lemma reflLine_zero (hF : FreeLine) (s : ℕ) (x y : Fin s) :
    reflLine s 0 x y = if x = y then 1 else 0 := by
  have hx := x.isLt
  have hy := y.isLt
  rw [reflLine_eq hF s le_rfl, perLine_zero s _ (by omega) (by omega),
    perLine_zero s _ (by omega) (by omega), ite_eq_right (show ¬((y : ℤ) + x + 2 = 0) by omega),
    sub_zero]
  exact if_congr (by rw [Fin.ext_iff]; omega) rfl rfl

/-! ## The killed kernel is the sum of the images -/

private lemma sum_fin_pick (s : ℕ) (f : ℤ → ℝ) (h0 : f (-1) = 0) (h1 : f s = 0) (c : ℤ)
    (hc : -1 ≤ c) (hc' : c ≤ s) : ∑ z : Fin s, (if (z : ℤ) = c then f z else 0) = f c := by
  by_cases h : 0 ≤ c ∧ c < s
  · rw [Finset.sum_eq_single (⟨c.toNat, by omega⟩ : Fin s)]
    · have e : ((c.toNat : ℕ) : ℤ) = c := by omega
      simp [e]
    · intro z _ hz
      rw [ite_eq_right]
      intro e
      exact hz (Fin.ext (show (z : ℕ) = c.toNat by omega))
    · simp
  · have hfc : f c = 0 := by
      rcases (show c = -1 ∨ c = s by omega) with e | e <;> rw [e] <;> assumption
    rw [hfc]
    refine Finset.sum_eq_zero fun z _ => ite_eq_right ?_
    have := z.isLt
    omega

lemma lineWalk_mulVec (s : ℕ) (f : ℤ → ℝ) (h0 : f (-1) = 0) (h1 : f s = 0) (y : Fin s) :
    (lineWalk s - 1).mulVec (fun z : Fin s => f z) y = (f (y - 1) + f (y + 1)) / 2 - f y := by
  have hy := y.isLt
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  congr 1
  have e : ∀ z : Fin s, lineWalk s y z * f z
      = (if (z : ℤ) = y - 1 then f z else 0) / 2 + (if (z : ℤ) = y + 1 then f z else 0) / 2 := by
    intro z
    unfold lineWalk
    rw [Matrix.of_apply]
    split_ifs <;> first | (exfalso; omega) | ring
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_div, sum_fin_pick s f h0 h1 _ (by omega) (by omega),
    sum_fin_pick s f h0 h1 _ (by omega) (by omega)]
  ring

open scoped Matrix.Norms.Operator in
private lemma exp_entry_deriv (s : ℕ) (x y : Fin s) (t : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (lineWalk s - 1)) x y)
      ((lineWalk s - 1).mulVec (fun z => NormedSpace.exp (t • (lineWalk s - 1)) x z) y) t := by
  have h := (Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const (lineWalk s - 1) t)
  refine h.congr_deriv ?_
  change (NormedSpace.exp (t • (lineWalk s - 1)) * (lineWalk s - 1)) x y = _
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hsym : (lineWalk s - 1) z y = (lineWalk s - 1) y z := by
    simp only [lineWalk, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, eq_comm (a := z),
      or_comm]
  rw [hsym, mul_comm]

/-- The method of images, for all sites between the two killed ones and at them. -/
lemma killedLine_eq_reflLine (hF : FreeLine) (s : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : Fin s) (y : ℤ)
    (hy : -1 ≤ y) (hy' : y ≤ s) : killedLine s t x y = reflLine s t x y := by
  by_cases h : 0 ≤ y ∧ y.toNat < s
  swap
  · have hb := reflLine_boundary hF s ht x
    unfold killedLine
    rw [dite_eq_right h]
    rcases (show y = -1 ∨ y = s by omega) with e | e <;> rw [e]
    exacts [hb.1.symm, hb.2.symm]
  let f : ℝ → Fin s → ℝ := fun u z => reflLine s u x z
  let g : ℝ → Fin s → ℝ := fun u z => NormedSpace.exp (u • (lineWalk s - 1)) x z
  have hf : ∀ u : ℝ, 0 ≤ u →
      HasDerivWithinAt f ((lineWalk s - 1).mulVec (f u)) (Ici 0) u := fun u hu => by
    refine hasDerivWithinAt_pi.2 fun z => ?_
    have hb := reflLine_boundary hF s hu x
    rw [lineWalk_mulVec s (reflLine s u x) hb.1 hb.2]
    exact reflLine_deriv hF s hu x z
  have hg : ∀ u : ℝ, HasDerivAt g ((lineWalk s - 1).mulVec (g u)) u := fun u =>
    hasDerivAt_pi.2 fun z => exp_entry_deriv s x z u
  have h0 : f 0 = g 0 := by
    funext z
    simp only [f, g]
    rw [reflLine_zero hF, zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
  have heq := ODE_solution_unique (v := fun _ => (lineWalk s - 1).mulVecLin.toContinuousLinearMap)
    (a := 0) (b := t) (f := f) (g := g)
    (fun _ => (lineWalk s - 1).mulVecLin.toContinuousLinearMap.lipschitzWith)
    (fun u hu => (hf u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu => (hf u hu.1).mono (Ici_subset_Ici.2 hu.1))
    (fun u _ => (hg u).continuousAt.continuousWithinAt)
    (fun u _ => (hg u).hasDerivWithinAt) h0
  have e : ((y.toNat : ℕ) : ℤ) = y := by omega
  have := congrFun (heq ⟨ht, le_rfl⟩) ⟨y.toNat, h.2⟩
  simp only [f, g, e] at this
  unfold killedLine
  rw [dite_eq_left h, this]

end ArwPoint
