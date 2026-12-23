/-
Symmetry in final rotors: the centres that are thrown away have small area (`r2_rim`), and the slope
modulo the Gaussian integers has bounded density (`r2_density`).
-/
import FinalRotors.R12
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

namespace FinalRotors

open AlignedRotor MeasureTheory Filter Complex
open scoped ENNReal Topology

theorem r2_rim_holds : r2_rim := by
  intro ε hε
  have hc : Tendsto cutInv atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
  have h3 : 0 < ε / (3 * Real.pi) := div_pos hε (mul_pos three_pos Real.pi_pos)
  filter_upwards [hc.eventually_lt_const (lt_min one_pos h3), eventually_gt_atTop (0 : ℝ)] with r h hr
  have h0 : 0 < cutInv r := Real.rpow_pos_of_pos hr _
  have h1 : cutInv r < 1 := h.trans_le (min_le_left _ _)
  have h2 : cutInv r * (3 * Real.pi) < ε :=
    (lt_div_iff₀ (mul_pos three_pos Real.pi_pos)).1 (h.trans_le (min_le_right _ _))
  have hsub : {z : ℂ | ‖z‖ < 1 ∧ ¬ Ann r z}
      ⊆ Metric.ball 0 (cutInv r) ∪ (Metric.ball 0 1 \ Metric.closedBall 0 (1 - cutInv r)) := by
    rintro z ⟨hz, ha⟩
    by_cases hzc : ‖z‖ < cutInv r
    · exact Or.inl (by simpa using hzc)
    · exact Or.inr ⟨by simpa using hz, fun h' => ha ⟨not_lt.1 hzc, by simpa using h'⟩⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [measure_sdiff (Metric.closedBall_subset_ball (by linarith)) measurableSet_closedBall.nullMeasurableSet
    measure_closedBall_lt_top.ne, Complex.volume_ball, Complex.volume_ball, Complex.volume_closedBall]
  have hπ : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  have ha : 0 ≤ 1 - cutInv r := by linarith
  rw [hπ, ← ENNReal.ofReal_pow h0.le, ← ENNReal.ofReal_pow zero_le_one, ← ENNReal.ofReal_pow ha,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg _) Real.pi_pos.le)]
  have hb : 0 ≤ (1 : ℝ) ^ 2 * Real.pi - (1 - cutInv r) ^ 2 * Real.pi := by
    have : (1 - cutInv r) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ ha (by linarith) 2
    have := mul_le_mul_of_nonneg_right this Real.pi_pos.le
    linarith
  rw [← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) Real.pi_pos.le) hb]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_pos h0 Real.pi_pos
  nlinarith

namespace R2Rim

/-- `|2y + 1|⁻³` where `|2y + 1| > 1`. -/
noncomputable def wt (y : ℂ) : ℝ≥0∞ := if 1 < ‖2 * y + 1‖ then ENNReal.ofReal ((‖2 * y + 1‖ ^ 3)⁻¹) else 0

theorem measurable_wt : Measurable wt :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

theorem measurable_lamOf : Measurable lamOf := by
  have : Measurable fun z : ℂ => (starRingEnd ℂ) z := Complex.continuous_conj.measurable
  unfold lamOf
  fun_prop

theorem norm_two_lamOf (z : ℂ) : ‖2 * lamOf z + 1‖ = (‖z‖ ^ 2)⁻¹ := by
  have : 2 * lamOf z + 1 = ((starRingEnd ℂ) z)⁻¹ ^ 2 := by
    unfold lamOf
    ring
  rw [this, norm_pow, norm_inv, Complex.norm_conj, inv_pow]

/-- The real derivative of `lamOf` has area factor `|z|⁻⁶`. -/
theorem exists_deriv {z : ℂ} (hz : z ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt lamOf L z ∧ |L.det| = (‖z‖ ^ 6)⁻¹ := by
  set w := (starRingEnd ℂ) z with hw
  have hw0 : w ≠ 0 := by simpa [hw] using hz
  have hg : HasDerivAt (fun y : ℂ => (y⁻¹ ^ 2 - 1) / 2) (-(w⁻¹ ^ 3)) w := by
    refine ((((hasDerivAt_inv hw0).pow 2).sub_const 1).div_const 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  have hcomp : HasFDerivAt lamOf
      (((ContinuousLinearMap.toSpanSingleton ℂ (-(w⁻¹ ^ 3))).restrictScalars ℝ).comp
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := by
    have h1 := hg.hasFDerivAt.restrictScalars ℝ
    have h2 : HasFDerivAt (fun y : ℂ => (starRingEnd ℂ) y) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
      Complex.conjCLE.hasFDerivAt
    exact h1.comp z h2
  refine ⟨_, hcomp, ?_⟩
  have e : (((ContinuousLinearMap.toSpanSingleton ℂ (-(w⁻¹ ^ 3))).restrictScalars ℝ).comp
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)).det = Complex.normSq (-(w⁻¹ ^ 3)) * -1 := by
    have h1 : LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ (-(w⁻¹ ^ 3)) : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ)
        = Complex.normSq (-(w⁻¹ ^ 3)) := by
      rw [LinearMap.det_restrictScalars, LinearMap.det_ring, Algebra.norm_complex_apply]
      simp
    have h2 : LinearMap.det Complex.conjAe.toLinearMap = -1 := Complex.det_conjAe
    rw [← h1, ← h2, ← LinearMap.det_comp]
    rfl
  rw [e, mul_neg_one, abs_neg, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq, norm_neg,
    norm_pow, norm_inv, hw, Complex.norm_conj, inv_pow, inv_pow, ← pow_mul]

/-- On a set where `lamOf` is one to one, the area is at most the integral of `wt` over a set that holds the
image. -/
theorem volume_le {s : Set ℂ} {B : Set ℂ} (hs : MeasurableSet s) (h : ∀ z ∈ s, ‖z‖ < 1 ∧ z ≠ 0)
    (hinj : Set.InjOn lamOf s) (hB : ∀ z ∈ s, lamOf z ∈ B) : volume s ≤ ∫⁻ y in B, wt y := by
  have hd : ∀ z : ℂ, ∃ L : ℂ →L[ℝ] ℂ, z ≠ 0 → HasFDerivAt lamOf L z ∧ |L.det| = (‖z‖ ^ 6)⁻¹ := fun z => by
    by_cases hz : z = 0
    · exact ⟨0, fun h => absurd hz h⟩
    · obtain ⟨L, hL⟩ := exists_deriv hz
      exact ⟨L, fun _ => hL⟩
  choose f' hf' using hd
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun x hx => (hf' x (h x hx).2).1.hasFDerivWithinAt) hinj wt
  have hone : ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * wt (lamOf x) = volume s := by
    rw [← setLIntegral_one]
    refine setLIntegral_congr_fun hs fun x hx => ?_
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (h x hx).2
    have h1 : 1 < (‖x‖ ^ 2)⁻¹ :=
      (one_lt_inv₀ (pow_pos hx0 2)).2 (pow_lt_one₀ hx0.le (h x hx).1 two_ne_zero)
    have e : ((‖x‖ ^ 2)⁻¹ ^ 3)⁻¹ = ‖x‖ ^ 6 := by rw [inv_pow, inv_inv, ← pow_mul]
    simp only [wt, norm_two_lamOf, if_pos h1, e, (hf' x (h x hx).2).2]
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hx0.le 6)), inv_mul_cancel₀ (pow_ne_zero 6 hx0.ne'),
      ENNReal.ofReal_one]
  rw [← hone, ← key]
  exact lintegral_mono_set (Set.image_subset_iff.2 hB)

/-- The bound for the terms of the lattice sum. -/
noncomputable def bnd (g : Z2) : ℝ :=
  8 * ‖g‖ ^ (-(3 : ℝ)) + if g ∈ Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-1 : ℤ) 1) then 1 else 0

theorem bnd_nonneg (g : Z2) : 0 ≤ bnd g := by
  have := Real.rpow_nonneg (norm_nonneg g) (-(3 : ℝ))
  unfold bnd
  split <;> linarith

theorem summable_bnd : Summable bnd :=
  ((EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)).mul_left 8).add
    (summable_of_ne_finset_zero (s := Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-1 : ℤ) 1))
      fun _ hg => if_neg hg)

theorem coord_le {a t : ℝ} {n : ℤ} {x R : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : x = 2 * (a + n) + t) (hxR : |x| ≤ R) (hR : 1 < R) : |(n : ℝ)| ≤ 2 * R := by
  have h1 := abs_le.1 hxR
  rcases le_or_gt n (-2) with h | h
  · have : (n : ℝ) ≤ -2 := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith [h1.1]
  rcases le_or_gt 2 n with h' | h'
  · have : (2 : ℝ) ≤ n := by exact_mod_cast h'
    rw [abs_of_nonneg (by linarith)]
    linarith [h1.2]
  have l : (-1 : ℝ) ≤ n := by exact_mod_cast (show -1 ≤ n by omega)
  have u : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
  exact (abs_le.2 ⟨l, u⟩).trans (by linarith)

theorem wt_le {μ : ℂ} (hμ : μ ∈ unitSq) (g : Z2) : wt (μ + toC g) ≤ ENNReal.ofReal (bnd g) := by
  unfold wt
  split
  swap
  · exact zero_le
  rename_i h
  refine ENNReal.ofReal_le_ofReal ?_
  set v := 2 * (μ + toC g) + 1 with hv
  have hv0 : 0 < ‖v‖ := by linarith
  have hr := Real.rpow_nonneg (norm_nonneg g) (-(3 : ℝ))
  unfold bnd
  by_cases hg : g ∈ Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-1 : ℤ) 1)
  · rw [if_pos hg]
    have : (‖v‖ ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.le)
    linarith
  rw [if_neg hg, add_zero]
  have hle : ‖g‖ ≤ 2 * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Int.norm_eq_abs]
    fin_cases i
    · refine coord_le (x := v.re) (t := 1) hμ.1 hμ.2.1 zero_le_one le_rfl ?_ (Complex.abs_re_le_norm v) h
      simp [hv, toC]
    · refine coord_le (x := v.im) (t := 0) hμ.2.2.1 hμ.2.2.2 le_rfl zero_le_one ?_ (Complex.abs_im_le_norm v) h
      simp [hv, toC]
  have hg0 : 0 < ‖g‖ := by
    refine norm_pos_iff.2 fun h0 => hg ?_
    subst h0
    simp
  have h2 : (‖g‖ / 2) ^ 3 ≤ ‖v‖ ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  calc (‖v‖ ^ 3)⁻¹ ≤ ((‖g‖ / 2) ^ 3)⁻¹ := inv_anti₀ (by positivity) h2
    _ = 8 * ‖g‖ ^ (-(3 : ℝ)) := by
        rw [Real.rpow_neg (norm_nonneg g), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          div_pow, inv_div, div_eq_mul_inv]
        norm_num

end R2Rim

open R2Rim in
theorem r2_density_holds : r2_density := by
  refine ⟨2 * ∑' g, bnd g, fun E hE => ?_⟩
  set F : Set ℂ := toMeasurable volume E ∩ unitSq with hF
  have hsq : MeasurableSet unitSq :=
    (measurableSet_le measurable_const Complex.measurable_re).inter
      ((measurableSet_lt Complex.measurable_re measurable_const).inter
        ((measurableSet_le measurable_const Complex.measurable_im).inter
          (measurableSet_lt Complex.measurable_im measurable_const)))
  have hFm : MeasurableSet F := (measurableSet_toMeasurable _ _).inter hsq
  have hFE : volume F = volume E :=
    le_antisymm ((measure_mono Set.inter_subset_left).trans (measure_toMeasurable E).le)
      (measure_mono (Set.subset_inter (subset_toMeasurable _ _) hE))
  set pre : Z2 → Set ℂ := fun g => (fun y => y - toC g) ⁻¹' F with hpre
  have hprem : ∀ g, MeasurableSet (pre g) := fun g => hFm.preimage (measurable_id.sub_const _)
  set B : Set ℂ := ⋃ g, pre g with hB
  have hBm : MeasurableSet B := MeasurableSet.iUnion hprem
  -- the two halves of the disk
  set P : ℂ → Prop := fun z => 0 < z.re ∨ (z.re = 0 ∧ 0 < z.im) with hP
  have hPm : MeasurableSet {z | P z} :=
    (measurableSet_lt measurable_const Complex.measurable_re).union
      ((measurableSet_eq_fun Complex.measurable_re measurable_const).inter
        (measurableSet_lt measurable_const Complex.measurable_im))
  have hPneg : ∀ z : ℂ, z ≠ 0 → ¬ P z → P (-z) := by
    intro z hz h
    simp only [hP, not_or, not_and, not_lt] at h ⊢
    rcases h.1.lt_or_eq with h1 | h1
    · exact Or.inl (by simpa using h1)
    · refine Or.inr ⟨by simpa using h1, ?_⟩
      have h2 := h.2 h1
      have : z.im ≠ 0 := fun h0 => hz (Complex.ext h1 h0)
      simpa using lt_of_le_of_ne h2 this
  have hPnot : ∀ z : ℂ, P z → ¬ P (-z) := by
    intro z h h'
    simp only [hP, Complex.neg_re, Complex.neg_im] at h h'
    rcases h with h | ⟨h, hi⟩ <;> rcases h' with h' | ⟨h', hi'⟩ <;> linarith
  have hsq2 : ∀ x y : ℂ, lamOf x = lamOf y → x = y ∨ x = -y := by
    intro x y h
    have h1 : ((starRingEnd ℂ) x)⁻¹ ^ 2 = ((starRingEnd ℂ) y)⁻¹ ^ 2 := by
      unfold lamOf at h
      linear_combination 2 * h
    have h2 := congrArg (starRingEnd ℂ) h1
    simp only [map_pow, map_inv₀, Complex.conj_conj, inv_pow, inv_inj] at h2
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h2
  set D : Set ℂ := {z | ‖z‖ < 1 ∧ z ≠ 0 ∧ lamOf z ∈ B} with hD
  have hDm : MeasurableSet D :=
    (measurableSet_lt measurable_norm measurable_const).inter
      ((measurableSet_singleton (0 : ℂ)).compl.inter (hBm.preimage measurable_lamOf))
  have hsub : {z : ℂ | ‖z‖ < 1 ∧ z ≠ 0 ∧ ∃ g : Z2, lamOf z - toC g ∈ E}
      ⊆ (D ∩ {z | P z}) ∪ (D ∩ {z | P z}ᶜ) := by
    rintro z ⟨hz, h0, g, hg⟩
    rw [Set.inter_union_compl]
    refine ⟨hz, h0, Set.mem_iUnion.2 ⟨g, ?_⟩⟩
    exact ⟨subset_toMeasurable _ _ hg, hE hg⟩
  have h1 : volume (D ∩ {z | P z}) ≤ ∫⁻ y in B, wt y := by
    refine volume_le (hDm.inter hPm) (fun z hz => ⟨hz.1.1, hz.1.2.1⟩) (fun x hx y hy h => ?_)
      (fun z hz => hz.1.2.2)
    rcases hsq2 x y h with h | h
    · exact h
    · exact absurd (h ▸ hx.2 : P (-y)) (hPnot y hy.2)
  have h2 : volume (D ∩ {z | P z}ᶜ) ≤ ∫⁻ y in B, wt y := by
    refine volume_le (hDm.inter hPm.compl) (fun z hz => ⟨hz.1.1, hz.1.2.1⟩) (fun x hx y hy h => ?_)
      (fun z hz => hz.1.2.2)
    rcases hsq2 x y h with h | h
    · exact h
    · exact absurd (h ▸ hPneg y hy.1.2.1 hy.2 : P x) hx.2
  have hsum : ∫⁻ y in B, wt y ≤ ENNReal.ofReal (∑' g, bnd g) * volume E := by
    have hshift : ∀ g, ∫⁻ y in pre g, wt y = ∫⁻ y in F, wt (y + toC g) := by
      intro g
      rw [← lintegral_indicator (hprem g), ← lintegral_indicator hFm,
        ← lintegral_add_right_eq_self (fun y => (pre g).indicator wt y) (toC g)]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ F <;> simp [hpre, Set.indicator_apply, hy]
    refine (lintegral_iUnion_le _ _).trans ?_
    simp only [hshift]
    have hm : ∀ g : Z2, AEMeasurable (fun y => wt (y + toC g)) (volume.restrict F) := fun g =>
      (measurable_wt.comp (measurable_id.add_const (toC g))).aemeasurable
    rw [← lintegral_tsum hm, ← hFE, ← setLIntegral_const]
    refine setLIntegral_mono' hFm fun μ hμ => ?_
    rw [ENNReal.ofReal_tsum_of_nonneg bnd_nonneg summable_bnd]
    exact ENNReal.tsum_le_tsum fun g => wt_le hμ.2 g
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (h1.trans hsum) (h2.trans hsum)).trans ?_))
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc, two_mul]

end FinalRotors

#print axioms FinalRotors.r2_rim_holds
#print axioms FinalRotors.r2_density_holds
