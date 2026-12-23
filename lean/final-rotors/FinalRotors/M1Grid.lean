import FinalRotors.M1

/-!
# A periodic Lipschitz function summed over the lattice points of a square

The sum over the points of the image of a lattice square under a similarity is the number of points times
the integral over the unit square, up to the Lipschitz variation and a boundary term. The boundary term
comes from averaging over translations, so no tiling of the image is used.
-/

namespace FinalRotors

open AlignedRotor Complex MeasureTheory Set

namespace M1Grid

/-- A half open rectangle. -/
def rect (a b : ℝ) (n1 n2 : ℝ) : Set (ℝ × ℝ) := Ico a (a + n1) ×ˢ Ico b (b + n2)

theorem rect_meas (a b n1 n2 : ℝ) : MeasurableSet (rect a b n1 n2) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem rect_finite (a b n1 n2 : ℝ) : volume (rect a b n1 n2) < ⊤ := by
  unfold rect
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ico_lt_top measure_Ico_lt_top

theorem rect_real (a b : ℝ) {n1 n2 : ℝ} (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) :
    volume.real (rect a b n1 n2) = n1 * n2 := by
  unfold rect
  rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ico_of_le (by linarith),
    Real.volume_real_Ico_of_le (by linarith)]
  ring

theorem integrable_rect {F : ℝ × ℝ → ℝ} (hF : Continuous F) (a b n1 n2 : ℝ) :
    IntegrableOn F (rect a b n1 n2) := by
  refine (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc a (a + n1) ×ˢ Icc b (b + n2)))).mono_set ?_
  exact prod_mono Ico_subset_Icc_self Ico_subset_Icc_self

/-! ### The integral over a unit square does not see a shift -/

theorem unit_shift {g : ℝ → ℝ} (hg : Function.Periodic g 1) (w : ℝ) :
    ∫ x in Ico (0 : ℝ) 1, g (w + x) = ∫ x in Ico (0 : ℝ) 1, g x := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_left, add_zero]
  simpa using hg.intervalIntegral_add_eq w 0

theorem square_shift {P : ℝ × ℝ → ℝ} (hP : Continuous P) (h1 : ∀ x y, P (x + 1, y) = P (x, y))
    (h2 : ∀ x y, P (x, y + 1) = P (x, y)) (w : ℝ × ℝ) :
    ∫ s in rect 0 0 1 1, P (w + s) = ∫ s in rect 0 0 1 1, P s := by
  have e : rect 0 0 1 1 = Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
    unfold rect
    rw [zero_add]
  have hw : IntegrableOn (fun s => P (w + s)) (rect 0 0 1 1) :=
    integrable_rect (hP.comp (continuous_const.add continuous_id)) _ _ _ _
  have h0 : IntegrableOn P (rect 0 0 1 1) := integrable_rect hP _ _ _ _
  rw [e] at hw h0 ⊢
  rw [Measure.volume_eq_prod] at hw h0 ⊢
  rw [setIntegral_prod _ hw, setIntegral_prod _ h0]
  have inner : ∀ x, ∫ y in Ico (0 : ℝ) 1, P (w + (x, y)) = ∫ y in Ico (0 : ℝ) 1, P (w.1 + x, y) :=
    fun x => unit_shift (g := fun y => P (w.1 + x, y)) (fun y => h2 _ y) w.2
  simp only [inner]
  exact unit_shift (g := fun x => ∫ y in Ico (0 : ℝ) 1, P (x, y))
    (fun x => by simp only [h1]) w.1

/-! ### A rectangle and its translate -/

theorem line_diff (a n u : ℝ) :
    ∫ x : ℝ, |(Ico a (a + n)).indicator (1 : ℝ → ℝ) (x - u) - (Ico a (a + n)).indicator 1 x| ≤ 2 * |u| := by
  set T := uIcc a (a + u) with hT
  set U := uIcc (a + n) (a + n + u) with hU
  have hTi : Integrable (T.indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_uIcc).2 (integrableOn_const (by simp [hT]))
  have hUi : Integrable (U.indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_uIcc).2 (integrableOn_const (by simp [hU]))
  have h : ∫ x : ℝ, (T.indicator (1 : ℝ → ℝ) x + U.indicator 1 x) = 2 * |u| := by
    rw [integral_add hTi hUi, integral_indicator_one measurableSet_uIcc,
      integral_indicator_one measurableSet_uIcc, Real.volume_real_interval, Real.volume_real_interval]
    rw [add_sub_cancel_left, add_sub_cancel_left]
    ring
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (hTi.add hUi) (Filter.Eventually.of_forall fun x => ?_)) h.le
  have n0 : ∀ (V : Set ℝ) (y : ℝ), 0 ≤ V.indicator (1 : ℝ → ℝ) y := fun V y =>
    indicator_nonneg (fun _ _ => zero_le_one) y
  have le1 : ∀ (V : Set ℝ) (y : ℝ), V.indicator (1 : ℝ → ℝ) y ≤ 1 := fun V y =>
    indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) y
  have hsame : (x - u ∈ Ico a (a + n) ↔ x ∈ Ico a (a + n)) →
      |(Ico a (a + n)).indicator (1 : ℝ → ℝ) (x - u) - (Ico a (a + n)).indicator 1 x|
        ≤ T.indicator 1 x + U.indicator 1 x := by
    intro hi
    have : (Ico a (a + n)).indicator (1 : ℝ → ℝ) (x - u) = (Ico a (a + n)).indicator 1 x := by
      by_cases hx : x ∈ Ico a (a + n)
      · rw [indicator_of_mem hx, indicator_of_mem (hi.2 hx)]
        rfl
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (hi.1 h))]
    rw [this, sub_self, abs_zero]
    exact add_nonneg (n0 _ _) (n0 _ _)
  by_cases hm : x ∈ T ∨ x ∈ U
  · have h1 : 1 ≤ T.indicator (1 : ℝ → ℝ) x + U.indicator 1 x := by
      rcases hm with hm | hm
      · rw [indicator_of_mem hm, Pi.one_apply]
        linarith [n0 U x]
      · rw [indicator_of_mem hm (1 : ℝ → ℝ), Pi.one_apply]
        linarith [n0 T x]
    refine le_trans (abs_le.2 ⟨?_, ?_⟩) h1
    · linarith [n0 (Ico a (a + n)) (x - u), le1 (Ico a (a + n)) x]
    · linarith [le1 (Ico a (a + n)) (x - u), n0 (Ico a (a + n)) x]
  · refine hsame ?_
    rw [not_or] at hm
    obtain ⟨hTm, hUm⟩ := hm
    have key : ∀ c : ℝ, x ∉ uIcc c (c + u) → (c ≤ x - u ↔ c ≤ x) ∧ (x - u < c ↔ x < c) := by
      intro c hc
      rw [mem_uIcc, not_or, not_and_or, not_and_or] at hc
      obtain ⟨h1, h2⟩ := hc
      have hcase : (c ≤ x - u ∧ c ≤ x) ∨ (x - u < c ∧ x < c) := by
        rcases le_or_gt c x with h | h
        · left
          refine ⟨?_, h⟩
          rcases h1 with h1 | h1
          · exact absurd h h1
          · rcases h2 with h2 | h2 <;> linarith [not_le.1 h1]
        · right
          refine ⟨?_, h⟩
          rcases h2 with h2 | h2
          · rcases h1 with h1 | h1 <;> linarith [not_le.1 h2]
          · exact absurd h.le h2
      rcases hcase with ⟨p, q⟩ | ⟨p, q⟩
      · exact ⟨iff_of_true p q, iff_of_false (not_lt.2 p) (not_lt.2 q)⟩
      · exact ⟨iff_of_false (not_le.2 p) (not_le.2 q), iff_of_true p q⟩
    rw [mem_Ico, mem_Ico, (key a hTm).1, (key (a + n) hUm).2]

theorem rect_diff (a b u1 u2 : ℝ) {n1 n2 : ℝ} (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) :
    ∫ p : ℝ × ℝ, |(rect a b n1 n2).indicator (1 : ℝ × ℝ → ℝ) (p - (u1, u2))
        - (rect a b n1 n2).indicator 1 p| ≤ 2 * |u1| * n2 + 2 * |u2| * n1 := by
  set g1 : ℝ → ℝ := (Ico a (a + n1)).indicator 1 with hg1
  set g2 : ℝ → ℝ := (Ico b (b + n2)).indicator 1 with hg2
  have prodg : ∀ p : ℝ × ℝ, (rect a b n1 n2).indicator (1 : ℝ × ℝ → ℝ) p = g1 p.1 * g2 p.2 := by
    intro p
    simp only [hg1, hg2, rect, indicator, mem_prod, Pi.one_apply]
    by_cases ha : p.1 ∈ Ico a (a + n1) <;> by_cases hb : p.2 ∈ Ico b (b + n2) <;> simp [ha, hb]
  have gi : ∀ c d : ℝ, Integrable ((Ico c d).indicator (1 : ℝ → ℝ)) := fun c d =>
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const measure_Ico_lt_top.ne)
  have i1 : Integrable g1 := gi _ _
  have i2 : Integrable g2 := gi _ _
  have s1 : Integrable (fun x => g1 (x - u1)) := i1.comp_sub_right u1
  have s2 : Integrable (fun y => g2 (y - u2)) := i2.comp_sub_right u2
  have e1i : Integrable (fun x => |g1 (x - u1) - g1 x|) := (s1.sub i1).abs
  have e2i : Integrable (fun y => |g2 (y - u2) - g2 y|) := (s2.sub i2).abs
  have v1 : ∫ x, g1 x = n1 := by
    rw [hg1, integral_indicator_one measurableSet_Ico, Real.volume_real_Ico_of_le (by linarith)]
    ring
  have v2 : ∫ y, g2 (y - u2) = n2 := by
    rw [integral_sub_right_eq_self (f := g2) u2, hg2, integral_indicator_one measurableSet_Ico,
      Real.volume_real_Ico_of_le (by linarith)]
    ring
  have n1' : ∀ x, 0 ≤ g1 x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  have n2' : ∀ x, 0 ≤ g2 x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  have j1 : Integrable (fun p : ℝ × ℝ => |g1 (p.1 - u1) - g1 p.1| * g2 (p.2 - u2)) := by
    rw [Measure.volume_eq_prod]
    exact e1i.mul_prod s2
  have j2 : Integrable (fun p : ℝ × ℝ => g1 p.1 * |g2 (p.2 - u2) - g2 p.2|) := by
    rw [Measure.volume_eq_prod]
    exact i1.mul_prod e2i
  have h : ∫ p : ℝ × ℝ, (|g1 (p.1 - u1) - g1 p.1| * g2 (p.2 - u2) + g1 p.1 * |g2 (p.2 - u2) - g2 p.2|)
      ≤ 2 * |u1| * n2 + 2 * |u2| * n1 := by
    have p1 : ∫ p : ℝ × ℝ, |g1 (p.1 - u1) - g1 p.1| * g2 (p.2 - u2)
        = (∫ x, |g1 (x - u1) - g1 x|) * ∫ y, g2 (y - u2) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod_mul (fun x => |g1 (x - u1) - g1 x|) (fun y => g2 (y - u2))
    have p2 : ∫ p : ℝ × ℝ, g1 p.1 * |g2 (p.2 - u2) - g2 p.2|
        = (∫ x, g1 x) * ∫ y, |g2 (y - u2) - g2 y| := by
      rw [Measure.volume_eq_prod]
      exact integral_prod_mul g1 (fun y => |g2 (y - u2) - g2 y|)
    rw [integral_add j1 j2, p1, p2, v1, v2]
    have d1 := line_diff a n1 u1
    have d2 := line_diff b n2 u2
    rw [← hg1] at d1
    rw [← hg2] at d2
    have m1 := mul_le_mul_of_nonneg_right d1 h2
    have m2 := mul_le_mul_of_nonneg_left d2 h1
    linarith
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (j1.add j2) (Filter.Eventually.of_forall fun p => ?_)) h
  have e : p - (u1, u2) = (p.1 - u1, p.2 - u2) := rfl
  simp only [e, prodg, Pi.add_apply]
  have d : g1 (p.1 - u1) * g2 (p.2 - u2) - g1 p.1 * g2 p.2
      = (g1 (p.1 - u1) - g1 p.1) * g2 (p.2 - u2) + g1 p.1 * (g2 (p.2 - u2) - g2 p.2) := by
    ring
  rw [d]
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (n2' _), abs_of_nonneg (n1' _)]

theorem translate_diff {F : ℝ × ℝ → ℝ} (hF : Continuous F) {S : ℝ} (hS : ∀ p, |F p| ≤ S) (a b u1 u2 : ℝ)
    {n1 n2 : ℝ} (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) :
    |(∫ p in rect a b n1 n2, F (p + (u1, u2))) - ∫ p in rect a b n1 n2, F p|
      ≤ S * (2 * |u1| * n2 + 2 * |u2| * n1) := by
  set R := rect a b n1 n2 with hR
  set u : ℝ × ℝ := (u1, u2) with hu
  have S0 : 0 ≤ S := le_trans (abs_nonneg _) (hS 0)
  set χ : ℝ × ℝ → ℝ := R.indicator 1 with hχ
  have χi : Integrable χ :=
    (integrable_indicator_iff (rect_meas _ _ _ _)).2 (integrableOn_const (rect_finite _ _ _ _).ne)
  have χs : Integrable (fun p => χ (p - u)) := χi.comp_sub_right u
  have prodF : ∀ g : ℝ × ℝ → ℝ, Integrable g → Integrable (fun p => g p * F p) := fun g hg =>
    hg.mul_bdd hF.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]
      exact hS p)
  have ind : ∀ G : ℝ × ℝ → ℝ, ∫ p in R, G p = ∫ p, χ p * G p := by
    intro G
    rw [← integral_indicator (rect_meas _ _ _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ R
    · dsimp only
      rw [indicator_of_mem hp, hχ, indicator_of_mem hp, Pi.one_apply, one_mul]
    · dsimp only
      rw [indicator_of_notMem hp, hχ, indicator_of_notMem hp, zero_mul]
  have e1 : ∫ p in R, F (p + u) = ∫ p, χ (p - u) * F p := by
    rw [ind, ← integral_add_right_eq_self (fun p => χ (p - u) * F p) u]
    simp only [add_sub_cancel_right]
  rw [e1, ind, ← integral_sub (prodF _ χs) (prodF _ χi)]
  have h := norm_integral_le_of_norm_le (f := fun p => χ (p - u) * F p - χ p * F p)
    (g := fun p => S * |χ (p - u) - χ p|) ((χs.sub χi).abs.const_mul S)
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hS p) (abs_nonneg _))
  rw [Real.norm_eq_abs, integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (rect_diff a b u1 u2 h1 h2) S0)

/-! ### The lattice points of the square -/

/-- The number of integers in `[α, α + L)`. -/
theorem count_bounds (α L : ℝ) (hL : 1 / 2 ≤ L) (h : ⌈α⌉ < ⌈α + L⌉) :
    L / 2 ≤ ((⌈α + L⌉ - ⌈α⌉ : ℤ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ ((⌈α + L⌉ - ⌈α⌉ : ℤ) : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ ⌈α + L⌉ - ⌈α⌉ by omega)
  have h2 : ⌈α⌉ + ⌊L⌋ ≤ ⌈α + L⌉ := by
    rw [← Int.ceil_add_intCast]
    exact Int.ceil_mono (by linarith [Int.floor_le L])
  have h3 : ((⌊L⌋ : ℤ) : ℝ) ≤ ((⌈α + L⌉ - ⌈α⌉ : ℤ) : ℝ) := by
    exact_mod_cast (show ⌊L⌋ ≤ ⌈α + L⌉ - ⌈α⌉ by omega)
  have h4 := Int.lt_floor_add_one L
  linarith

end M1Grid

open M1Grid in
theorem gridSum_holds : gridSum := by
  refine ⟨16, fun Φ S K hper hS hK c μ x0 L hμ hL => ?_⟩
  have S0 : 0 ≤ S := le_trans (abs_nonneg _) (hS 0)
  have K0 : 0 ≤ K := by
    have h := hK 1 0
    rw [sub_zero, norm_one, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have μ0 : 0 < ‖μ‖ := by
    rcases (norm_nonneg μ).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hL
      linarith
  have L0 : 1 / 2 ≤ L := by
    have h1 : 0 < L := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) μ0.le
      linarith
    have := mul_le_mul_of_nonneg_left hμ h1.le
    linarith
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 μ0
  have Φc : Continuous Φ := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨K, K0⟩) fun z z' => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    exact hK z z'
  -- the box as a product of integer intervals
  set α := x0.re - L / 2 with hα
  set β := x0.im - L / 2 with hβ
  have eα : x0.re + L / 2 = α + L := by rw [hα]; ring
  have eβ : x0.im + L / 2 = β + L := by rw [hβ]; ring
  set I1 := Finset.Ico ⌈α⌉ ⌈α + L⌉ with hI1
  set I2 := Finset.Ico ⌈β⌉ ⌈β + L⌉ with hI2
  set pt : ℤ × ℤ → (Fin 2 → ℤ) := fun p => ![p.1, p.2] with hpt
  have pt_inj : Function.Injective pt := by
    intro p q h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [hpt] at h0 h1
    exact Prod.ext h0 h1
  have hbox : boxAt x0 L = pt '' ((I1 ×ˢ I2 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext x
    have mem : x ∈ boxAt x0 L ↔ x 0 ∈ I1 ∧ x 1 ∈ I2 := by
      unfold boxAt
      rw [mem_setOf_eq, hI1, hI2, Finset.mem_Ico, Finset.mem_Ico, Int.ceil_le, Int.ceil_le, Int.lt_ceil,
        Int.lt_ceil, ← hα, ← hβ, eα, eβ]
      tauto
    rw [mem]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨(x 0, x 1), Finset.mem_coe.2 (Finset.mem_product.2 ⟨h0, h1⟩), ?_⟩
      funext i
      fin_cases i <;> rfl
    · rintro ⟨p, hp, rfl⟩
      exact Finset.mem_product.1 (Finset.mem_coe.1 hp)
  have hcard : (boxAt x0 L).ncard = I1.card * I2.card := by
    rw [hbox, ncard_image_of_injective _ pt_inj, ncard_coe_finset, Finset.card_product]
  have hsum : ∀ g : (Fin 2 → ℤ) → ℝ, ∑ᶠ x ∈ boxAt x0 L, g x = ∑ p ∈ I1 ×ˢ I2, g (pt p) := by
    intro g
    rw [hbox, finsum_mem_image pt_inj.injOn, finsum_mem_coe_finset]
  set m := ∫ z in {z : ℂ | z.re ∈ Set.Ico (0 : ℝ) 1 ∧ z.im ∈ Set.Ico (0 : ℝ) 1}, Φ z with hm
  rcases (I1 ×ˢ I2).eq_empty_or_nonempty with hem | hne
  · rw [hsum, hcard, ← Finset.card_product, hem]
    simp
  obtain ⟨hne1, hne2⟩ := Finset.nonempty_product.1 hne
  have c1 : ⌈α⌉ < ⌈α + L⌉ := Finset.nonempty_Ico.1 hne1
  have c2 : ⌈β⌉ < ⌈β + L⌉ := Finset.nonempty_Ico.1 hne2
  set n1 : ℝ := ((⌈α + L⌉ - ⌈α⌉ : ℤ) : ℝ) with hn1
  set n2 : ℝ := ((⌈β + L⌉ - ⌈β⌉ : ℤ) : ℝ) with hn2
  have b1 : L / 2 ≤ n1 := count_bounds α L L0 c1
  have b2 : L / 2 ≤ n2 := count_bounds β L L0 c2
  have p1 : 0 < n1 := by linarith
  have p2 : 0 < n2 := by linarith
  have k1 : (I1.card : ℝ) = n1 := by
    rw [hn1, hI1, Int.card_Ico]
    exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ ⌈α + L⌉ - ⌈α⌉)
  have k2 : (I2.card : ℝ) = n2 := by
    rw [hn2, hI2, Int.card_Ico]
    exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ ⌈β + L⌉ - ⌈β⌉)
  have hN : ((boxAt x0 L).ncard : ℝ) = n1 * n2 := by
    rw [hcard, Nat.cast_mul, k1, k2]
  -- the function on the plane
  set F : ℝ × ℝ → ℝ := fun p => Φ (c + μ * (starRingEnd ℂ) ⟨p.1, p.2⟩) with hF
  have mk_eq : ∀ p : ℝ × ℝ, (⟨p.1, p.2⟩ : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) * I := fun p => by
    apply Complex.ext <;> simp
  have mkc : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
    simp only [mk_eq]
    fun_prop
  have Fc : Continuous F := by
    have : Continuous (fun p : ℝ × ℝ => c + μ * (starRingEnd ℂ) ⟨p.1, p.2⟩) :=
      continuous_const.add (continuous_const.mul (continuous_conj.comp mkc))
    exact Φc.comp this
  have FS : ∀ p, |F p| ≤ S := fun p => hS _
  set R := rect (⌈α⌉ : ℝ) (⌈β⌉ : ℝ) n1 n2 with hR
  -- unit squares
  set sq : ℤ × ℤ → Set (ℝ × ℝ) := fun p => rect (p.1 : ℝ) (p.2 : ℝ) 1 1 with hsq
  have sq_mem : ∀ (p : ℤ × ℤ) (t : ℝ × ℝ), t ∈ sq p ↔ ⌊t.1⌋ = p.1 ∧ ⌊t.2⌋ = p.2 := by
    intro p t
    simp only [hsq, rect, mem_prod, mem_Ico, Int.floor_eq_iff]
  have Ru : R = ⋃ p ∈ I1 ×ˢ I2, sq p := by
    ext t
    simp only [mem_iUnion, exists_prop, sq_mem]
    have h1 : ∀ (γ : ℝ) (y : ℝ), y ∈ Ico (⌈γ⌉ : ℝ) ((⌈γ⌉ : ℝ) + ((⌈γ + L⌉ - ⌈γ⌉ : ℤ) : ℝ)) ↔
        ⌊y⌋ ∈ Finset.Ico ⌈γ⌉ ⌈γ + L⌉ := by
      intro γ y
      have e : (⌈γ⌉ : ℝ) + ((⌈γ + L⌉ - ⌈γ⌉ : ℤ) : ℝ) = (⌈γ + L⌉ : ℝ) := by
        push_cast
        ring
      rw [e, mem_Ico, Finset.mem_Ico, Int.le_floor, Int.floor_lt]
    constructor
    · intro ht
      exact ⟨(⌊t.1⌋, ⌊t.2⌋), Finset.mem_product.2 ⟨(h1 α t.1).1 ht.1, (h1 β t.2).1 ht.2⟩, rfl, rfl⟩
    · rintro ⟨p, hp, e1, e2⟩
      obtain ⟨q1, q2⟩ := Finset.mem_product.1 hp
      rw [← e1] at q1
      rw [← e2] at q2
      exact ⟨(h1 α t.1).2 q1, (h1 β t.2).2 q2⟩
  have split : ∫ t in R, F t = ∑ p ∈ I1 ×ˢ I2, ∫ t in sq p, F t := by
    rw [Ru]
    refine integral_biUnion_finset _ (fun p _ => rect_meas _ _ _ _) ?_
      (fun p _ => integrable_rect Fc _ _ _ _)
    intro p _ q _ hpq
    refine disjoint_left.2 fun t hp hq => hpq ?_
    rw [sq_mem] at hp hq
    exact Prod.ext (hp.1.symm.trans hq.1) (hp.2.symm.trans hq.2)
  -- each square against its corner
  set G : (Fin 2 → ℤ) → ℝ := fun x => Φ (c + μ * (starRingEnd ℂ) (toC x)) with hG
  have corner : ∀ p : ℤ × ℤ, |G (pt p) - ∫ t in sq p, F t| ≤ 2 * (K * ‖μ‖) := by
    intro p
    have v : volume.real (sq p) = 1 := by
      rw [hsq]
      simp only
      rw [rect_real _ _ zero_le_one zero_le_one, one_mul]
    have i1 : IntegrableOn (fun _ : ℝ × ℝ => G (pt p)) (sq p) := integrableOn_const (rect_finite _ _ _ _).ne
    have i2 : IntegrableOn F (sq p) := integrable_rect Fc _ _ _ _
    have e : G (pt p) - ∫ t in sq p, F t = ∫ t in sq p, (G (pt p) - F t) := by
      rw [integral_sub i1 i2, setIntegral_const, v, one_smul]
    have h := norm_setIntegral_le_of_norm_le_const (s := sq p) (f := fun t => G (pt p) - F t)
      (C := 2 * (K * ‖μ‖)) (rect_finite _ _ _ _) (fun t ht => by
        rw [Real.norm_eq_abs]
        have ht' : t ∈ sq p := ht
        simp only [hsq, rect, mem_prod, mem_Ico] at ht'
        have d : ‖toC (pt p) - ⟨t.1, t.2⟩‖ ≤ 2 := by
          refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
          have r : |(toC (pt p) - (⟨t.1, t.2⟩ : ℂ)).re| ≤ 1 := by
            simp [toC, hpt]
            rw [abs_le]
            constructor <;> linarith [ht'.1.1, ht'.1.2]
          have i : |(toC (pt p) - (⟨t.1, t.2⟩ : ℂ)).im| ≤ 1 := by
            simp [toC, hpt]
            rw [abs_le]
            constructor <;> linarith [ht'.2.1, ht'.2.2]
          linarith
        refine (hK _ _).trans ?_
        have e : c + μ * (starRingEnd ℂ) (toC (pt p)) - (c + μ * (starRingEnd ℂ) ⟨t.1, t.2⟩)
            = μ * (starRingEnd ℂ) (toC (pt p) - ⟨t.1, t.2⟩) := by
          rw [map_sub]
          ring
        rw [e, norm_mul, Complex.norm_conj]
        have := mul_le_mul_of_nonneg_left d (mul_nonneg K0 μ0.le)
        linarith)
    rw [v, mul_one, Real.norm_eq_abs, ← e] at h
    exact h
  have first : |(∑ p ∈ I1 ×ˢ I2, G (pt p)) - ∫ t in R, F t| ≤ n1 * n2 * (2 * (K * ‖μ‖)) := by
    rw [split, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => corner p).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, k1, k2]
  -- the average over translations
  set P : ℝ × ℝ → ℝ := fun p => Φ ⟨p.1, p.2⟩ with hP
  have Pc : Continuous P := Φc.comp mkc
  have Pm : ∫ s in rect 0 0 1 1, P s = m := by
    have e : rect 0 0 1 1 = Complex.measurableEquivRealProd.symm ⁻¹'
        {z : ℂ | z.re ∈ Set.Ico (0 : ℝ) 1 ∧ z.im ∈ Set.Ico (0 : ℝ) 1} := by
      ext p
      simp [rect, Complex.measurableEquivRealProd]
    rw [hm, e]
    exact (Complex.volume_preserving_equiv_real_prod.symm _).setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _) Φ _
  set u : ℝ × ℝ → ℝ × ℝ := fun s =>
    (((starRingEnd ℂ) (⟨s.1, s.2⟩ / μ)).re, ((starRingEnd ℂ) (⟨s.1, s.2⟩ / μ)).im) with hu
  have uc : Continuous u := by
    have : Continuous (fun s : ℝ × ℝ => (starRingEnd ℂ) ((⟨s.1, s.2⟩ : ℂ) / μ)) :=
      continuous_conj.comp (mkc.div_const μ)
    exact (Complex.continuous_re.comp this).prodMk (Complex.continuous_im.comp this)
  have shiftF : ∀ p s : ℝ × ℝ, F (p + u s) = P (((c + μ * (starRingEnd ℂ) ⟨p.1, p.2⟩).re,
      (c + μ * (starRingEnd ℂ) ⟨p.1, p.2⟩).im) + s) := by
    intro p s
    have e : (⟨(p + u s).1, (p + u s).2⟩ : ℂ) = ⟨p.1, p.2⟩ + (starRingEnd ℂ) (⟨s.1, s.2⟩ / μ) := by
      apply Complex.ext <;> simp [hu]
    have e2 : c + μ * (starRingEnd ℂ) (⟨p.1, p.2⟩ + (starRingEnd ℂ) (⟨s.1, s.2⟩ / μ))
        = c + μ * (starRingEnd ℂ) ⟨p.1, p.2⟩ + ⟨s.1, s.2⟩ := by
      rw [map_add, Complex.conj_conj, mul_add, mul_div_cancel₀ _ hμ0, add_assoc]
    simp only [hF, hP]
    rw [e, e2]
    congr 1
  have per1 : ∀ x y, P (x + 1, y) = P (x, y) := by
    intro x y
    have e : (⟨x + 1, y⟩ : ℂ) = ⟨x, y⟩ + 1 := by apply Complex.ext <;> simp
    simp only [hP]
    rw [e]
    exact (hper _).1
  have per2 : ∀ x y, P (x, y + 1) = P (x, y) := by
    intro x y
    have e : (⟨x, y + 1⟩ : ℂ) = ⟨x, y⟩ + I := by apply Complex.ext <;> simp
    simp only [hP]
    rw [e]
    exact (hper _).2
  have inner : ∀ p, ∫ s in rect 0 0 1 1, F (p + u s) = m := by
    intro p
    simp only [shiftF]
    rw [square_shift Pc per1 per2, Pm]
  have vQ : volume.real (rect 0 0 1 1) = 1 := by rw [rect_real _ _ zero_le_one zero_le_one, one_mul]
  have vR : volume.real R = n1 * n2 := rect_real _ _ p1.le p2.le
  have finR : IsFiniteMeasure (volume.restrict R) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact rect_finite _ _ _ _⟩
  have finQ : IsFiniteMeasure (volume.restrict (rect 0 0 1 1)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact rect_finite _ _ _ _⟩
  have joint : Integrable (Function.uncurry fun p s => F (p + u s))
      ((volume.restrict R).prod (volume.restrict (rect 0 0 1 1))) := by
    refine Integrable.of_bound ?_ S (Filter.Eventually.of_forall fun q => ?_)
    · exact (Fc.comp (continuous_fst.add (uc.comp continuous_snd))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact FS _
  have swap : n1 * n2 * m = ∫ s in rect 0 0 1 1, ∫ p in R, F (p + u s) := by
    rw [← integral_integral_swap joint]
    simp only [inner]
    rw [setIntegral_const, vR, smul_eq_mul]
  have second : |(∫ t in R, F t) - n1 * n2 * m| ≤ S * (4 / ‖μ‖ * (n1 + n2)) := by
    have hi : IntegrableOn (fun s => ∫ p in R, F (p + u s)) (rect 0 0 1 1) := joint.integral_prod_right
    have c0 : IntegrableOn (fun _ : ℝ × ℝ => ∫ t in R, F t) (rect 0 0 1 1) :=
      integrableOn_const (rect_finite _ _ _ _).ne
    have e : (∫ t in R, F t) - n1 * n2 * m
        = ∫ s in rect 0 0 1 1, ((∫ t in R, F t) - ∫ p in R, F (p + u s)) := by
      rw [integral_sub c0 hi, setIntegral_const, vQ, one_smul, swap]
    have h := norm_setIntegral_le_of_norm_le_const (s := rect 0 0 1 1)
      (f := fun s => (∫ t in R, F t) - ∫ p in R, F (p + u s))
      (C := S * (4 / ‖μ‖ * (n1 + n2))) (rect_finite _ _ _ _) (fun s hs => by
        rw [Real.norm_eq_abs, abs_sub_comm]
        refine (translate_diff Fc FS _ _ (u s).1 (u s).2 p1.le p2.le).trans
          (mul_le_mul_of_nonneg_left ?_ S0)
        simp only [rect, mem_prod, mem_Ico, zero_add] at hs
        have ns : ‖(⟨s.1, s.2⟩ : ℂ)‖ ≤ 2 := by
          refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
          have r : |s.1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1.1], hs.1.2.le⟩
          have i : |s.2| ≤ 1 := abs_le.2 ⟨by linarith [hs.2.1], hs.2.2.le⟩
          simp only
          linarith
        have nu : ‖(starRingEnd ℂ) ((⟨s.1, s.2⟩ : ℂ) / μ)‖ ≤ 2 / ‖μ‖ := by
          rw [Complex.norm_conj, norm_div]
          exact div_le_div_of_nonneg_right ns μ0.le
        have r : |(u s).1| ≤ 2 / ‖μ‖ :=
          (Complex.abs_re_le_norm ((starRingEnd ℂ) ((⟨s.1, s.2⟩ : ℂ) / μ))).trans nu
        have i : |(u s).2| ≤ 2 / ‖μ‖ :=
          (Complex.abs_im_le_norm ((starRingEnd ℂ) ((⟨s.1, s.2⟩ : ℂ) / μ))).trans nu
        have m1 := mul_le_mul_of_nonneg_right r p2.le
        have m2 := mul_le_mul_of_nonneg_right i p1.le
        have e : 4 / ‖μ‖ * (n1 + n2) = 2 * (2 / ‖μ‖ * n2) + 2 * (2 / ‖μ‖ * n1) := by ring
        rw [e]
        linarith)
    rw [vQ, mul_one, Real.norm_eq_abs, ← e] at h
    exact h
  -- the two together
  have area : n1 + n2 ≤ 4 / L * (n1 * n2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < L)]
    nlinarith [mul_le_mul_of_nonneg_left b2 p1.le, mul_le_mul_of_nonneg_right b1 p2.le]
  have bdry : S * (4 / ‖μ‖ * (n1 + n2)) ≤ 16 * (n1 * n2) * (S / (L * ‖μ‖)) := by
    have h := mul_le_mul_of_nonneg_left area (mul_nonneg S0 (by positivity : (0 : ℝ) ≤ 4 / ‖μ‖))
    refine le_trans (le_of_eq (by ring)) (h.trans (le_of_eq ?_))
    field_simp
    ring
  rw [hsum, hN]
  have tri := abs_sub_le (∑ p ∈ I1 ×ˢ I2, G (pt p)) (∫ t in R, F t) (n1 * n2 * m)
  have lip : n1 * n2 * (2 * (K * ‖μ‖)) ≤ 16 * (n1 * n2) * (K * ‖μ‖) := by
    have h : 0 ≤ n1 * n2 * (K * ‖μ‖) := mul_nonneg (mul_nonneg p1.le p2.le) (mul_nonneg K0 μ0.le)
    linarith
  calc |(∑ p ∈ I1 ×ˢ I2, G (pt p)) - n1 * n2 * m|
      ≤ 16 * (n1 * n2) * (K * ‖μ‖) + 16 * (n1 * n2) * (S / (L * ‖μ‖)) := by
        linarith
    _ = 16 * (n1 * n2) * (K * ‖μ‖ + S / (L * ‖μ‖)) := by ring

end FinalRotors

#print axioms FinalRotors.gridSum_holds
