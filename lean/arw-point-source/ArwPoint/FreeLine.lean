/-
The free one-dimensional kernel of the walk of rate one: it is a probability on the integers, it
decreases away from the origin, its value at the origin is of order `(1 + t)^{-1/2}`, and so is the
`ℓ¹` norm of its first differences.
-/
import ArwPoint.KilledImages
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Filter Set
open scoped Topology Nat

namespace ArwPoint

/-! ## The moments of the cosine -/

private noncomputable def cosCoef (n : ℕ) (k : ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ n * Real.cos (k * θ)

private lemma cosCoef_zero (k : ℤ) : cosCoef 0 k = if k = 0 then 1 else 0 := by
  unfold cosCoef
  split_ifs with h
  · subst h
    simp
    field_simp
    ring
  · have hk : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 h
    simp only [pow_zero, one_mul]
    rw [intervalIntegral.integral_comp_mul_left Real.cos hk, integral_cos, mul_neg, Real.sin_neg,
      Real.sin_int_mul_pi]
    simp

private lemma cosCoef_succ (n : ℕ) (k : ℤ) :
    cosCoef (n + 1) k = (cosCoef n (k - 1) + cosCoef n (k + 1)) / 2 := by
  have hi : ∀ j : ℤ, IntervalIntegrable (fun θ => Real.cos θ ^ n * Real.cos (j * θ)) volume
      (-Real.pi) Real.pi := fun j => by
    exact (by fun_prop : Continuous fun θ => Real.cos θ ^ n * Real.cos (j * θ)).intervalIntegrable
      _ _
  have e : ∀ θ : ℝ, Real.cos θ ^ (n + 1) * Real.cos (k * θ)
      = (Real.cos θ ^ n * Real.cos (((k - 1 : ℤ) : ℝ) * θ)
        + Real.cos θ ^ n * Real.cos (((k + 1 : ℤ) : ℝ) * θ)) / 2 := fun θ => by
    simp only [Int.cast_sub, Int.cast_add, Int.cast_one, sub_mul, add_mul, one_mul,
      Real.cos_sub, Real.cos_add, pow_succ]
    ring
  unfold cosCoef
  rw [intervalIntegral.integral_congr fun θ _ => e θ, intervalIntegral.integral_div,
    intervalIntegral.integral_add (hi _) (hi _)]
  ring

private lemma cosCoef_nonneg (n : ℕ) (k : ℤ) : 0 ≤ cosCoef n k := by
  induction n generalizing k with
  | zero =>
    rw [cosCoef_zero]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [cosCoef_succ]
    linarith [ih (k - 1), ih (k + 1)]

private lemma cosCoef_eq_zero (n : ℕ) (k : ℤ) (h : n < k.natAbs) : cosCoef n k = 0 := by
  induction n generalizing k with
  | zero => rw [cosCoef_zero, ite_eq_right (by omega)]
  | succ n ih => rw [cosCoef_succ, ih (k - 1) (by omega), ih (k + 1) (by omega)]; ring

private lemma hasSum_cosCoef (n : ℕ) : HasSum (cosCoef n) 1 := by
  induction n with
  | zero =>
    have h := hasSum_ite_eq (0 : ℤ) (1 : ℝ)
    exact h.congr_fun fun k => cosCoef_zero k
  | succ n ih =>
    have h1 := (Equiv.subRight (1 : ℤ)).hasSum_iff.2 ih
    have h2 := (Equiv.addRight (1 : ℤ)).hasSum_iff.2 ih
    have h := (h1.add h2).div_const 2
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at h
    exact h.congr_fun fun k => cosCoef_succ n k

/-! ## The series of the kernel -/

private lemma hasSum_freeLine_series (t : ℝ) (ht : 0 ≤ t) (k : ℤ) :
    HasSum (fun n : ℕ => Real.exp (-t) * (t ^ n / n ! * cosCoef n k)) (freeLine t k) := by
  have hS : ∀ y : ℝ, HasSum (fun n : ℕ => y ^ n / n !) (Real.exp y) := fun y => by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := -Real.pi) (b := Real.pi)
    (F := fun (n : ℕ) θ => (t * Real.cos θ) ^ n / n ! * Real.cos (k * θ))
    (f := fun θ => Real.exp (t * Real.cos θ) * Real.cos (k * θ))
    (fun n _ => t ^ n / n !)
    (fun n => (by fun_prop : Continuous fun θ =>
      (t * Real.cos θ) ^ n / n ! * Real.cos (k * θ)).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun θ _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul, abs_of_nonneg ht, Nat.abs_cast]
      refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
      gcongr
      exact mul_le_of_le_one_right ht (Real.abs_cos_le_one _))
    (Eventually.of_forall fun _ _ => (hS t).summable)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ => (hS _).mul_right _)
  have h' := (h.mul_left (2 * Real.pi)⁻¹).mul_left (Real.exp (-t))
  have e : Real.exp (-t) * ((2 * Real.pi)⁻¹
      * ∫ θ in (-Real.pi)..Real.pi, Real.exp (t * Real.cos θ) * Real.cos (k * θ))
      = freeLine t k := by
    unfold freeLine
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  rw [e] at h'
  refine h'.congr_fun fun n => ?_
  unfold cosCoef
  have : ∫ θ in (-Real.pi)..Real.pi, (t * Real.cos θ) ^ n / n ! * Real.cos (k * θ)
      = t ^ n / n ! * ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ n * Real.cos (k * θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [mul_pow]
    ring
  rw [this]
  ring

private lemma freeLine_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℤ) : 0 ≤ freeLine t k :=
  (hasSum_freeLine_series t ht k).nonneg fun n =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (cosCoef_nonneg n k))

private lemma hasSum_freeLine {t : ℝ} (ht : 0 ≤ t) : HasSum (freeLine t) 1 := by
  set g : ℕ × ℤ → ℝ := fun p => Real.exp (-t) * (t ^ p.1 / p.1 ! * cosCoef p.1 p.2) with hg
  have hg0 : 0 ≤ g := fun p =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (cosCoef_nonneg _ _))
  have hrow : ∀ n : ℕ, HasSum (fun k => g (n, k)) (Real.exp (-t) * (t ^ n / n !)) := fun n => by
    have h := ((hasSum_cosCoef n).mul_left (t ^ n / n !)).mul_left (Real.exp (-t))
    rwa [mul_one] at h
  have htot : HasSum (fun n : ℕ => Real.exp (-t) * (t ^ n / n !)) 1 := by
    have h := (NormedSpace.expSeries_div_hasSum_exp t).mul_left (Real.exp (-t))
    rwa [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have hsum : Summable g := (summable_prod_of_nonneg hg0).2
    ⟨fun n => (hrow n).summable, htot.summable.congr fun n => (hrow n).tsum_eq.symm⟩
  have h1 : HasSum g 1 := by
    have h := hsum.hasSum.prod_fiberwise hrow
    rw [htot.unique h]
    exact hsum.hasSum
  have h2 : HasSum (g ∘ Prod.swap) 1 := (Equiv.prodComm ℤ ℕ).hasSum_iff.2 h1
  exact h2.prod_fiberwise fun k => hasSum_freeLine_series t ht k

/-! ## The kernel decreases away from the origin -/

private lemma freeLine_succ_le {t : ℝ} (ht : 0 ≤ t) {k : ℤ} (hk : 0 ≤ k) :
    freeLine t (k + 1) ≤ freeLine t k := by
  by_contra hcon
  rw [not_le] at hcon
  set u : ℝ → ℤ → ℝ := fun s j => freeLine s j - freeLine s (j + 1) with hu
  set ε : ℝ := -u t k / (2 * (t + 1)) with hε
  have hut : u t k < 0 := by simp only [hu]; linarith
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have hcont : ∀ j, Continuous fun s => u s j + ε * s := fun j => by
    have h : ∀ i, Continuous fun s => freeLine s i := fun i =>
      continuous_iff_continuousAt.2 fun x => (freeLine_deriv x i).continuousAt
    exact ((h j).sub (h (j + 1))).add (continuous_const.mul continuous_id)
  have hneg : u t k + ε * t < 0 := by
    have : ε * t < -u t k := by
      have h1 : ε * (2 * (t + 1)) = -u t k := div_mul_cancel₀ _ (by positivity)
      nlinarith
    linarith
  set v : ℝ := -(u t k + ε * t) with hv
  have hsm : Summable fun j : ℤ => Real.exp t * freeLine t (j + 1) :=
    (((Equiv.addRight (1 : ℤ)).summable_iff.2 (hasSum_freeLine ht).summable)).mul_left _
  have hfin : {j : ℤ | v ≤ Real.exp t * freeLine t (j + 1)}.Finite := by
    have h := hsm.tendsto_cofinite_zero.eventually_lt_const (show (0 : ℝ) < v by linarith)
    simpa only [eventually_cofinite, not_lt] using h
  set F : Finset ℤ := insert k (hfin.toFinset.filter (0 ≤ ·)) with hF
  have hmin : ∀ j ∈ F, ∃ s ∈ Icc 0 t, ∀ r ∈ Icc 0 t, u s j + ε * s ≤ u r j + ε * r :=
    fun j _ => by
      obtain ⟨s, hs, h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht) (hcont j).continuousOn
      exact ⟨s, hs, fun r hr => h hr⟩
  choose! s hs hsmin using hmin
  obtain ⟨j, hjF, hj⟩ := F.exists_min_image (fun j => u (s j) j + ε * s j)
    ⟨k, Finset.mem_insert_self _ _⟩
  have hkF : k ∈ F := Finset.mem_insert_self _ _
  have hj0 : 0 ≤ j := by
    rcases Finset.mem_insert.1 hjF with rfl | h
    exacts [hk, (Finset.mem_filter.1 h).2]
  have hmk : u (s j) j + ε * s j ≤ u t k + ε * t :=
    (hj k hkF).trans (hsmin k hkF t ⟨ht, le_rfl⟩)
  -- the minimum over all `j ≥ 0` and all times
  have hall : ∀ i : ℤ, 0 ≤ i → u (s j) j + ε * s j ≤ u (s j) i + ε * s j := by
    intro i hi
    by_cases hiF : i ∈ F
    · exact (hj i hiF).trans (hsmin i hiF _ (hs j hjF))
    · have hlt : Real.exp t * freeLine t (i + 1) < v := by
        by_contra h
        exact hiF (Finset.mem_insert_of_mem (Finset.mem_filter.2
          ⟨hfin.mem_toFinset.2 (not_lt.1 h), hi⟩))
      have h1 := freeLine_le (fun x hx i => freeLine_nonneg hx i) (hs j hjF).1 (hs j hjF).2 (i + 1)
      have h2 := freeLine_nonneg (hs j hjF).1 i
      have h3 := mul_nonneg hε0.le (hs j hjF).1
      simp only [hu] at hmk hv ⊢
      linarith
  have hsj0 : 0 < s j := by
    rcases (hs j hjF).1.eq_or_lt with h | h
    swap
    · exact h
    exfalso
    have h0 : 0 ≤ u 0 j := by
      simp only [hu]
      have h1 : freeLine 0 (j + 1) = 0 := by
        have := hasSum_freeLine_series 0 le_rfl (j + 1)
        refine this.unique (hasSum_zero.congr_fun fun n => ?_)
        rcases n with _ | n
        · rw [cosCoef_zero, ite_eq_right (by omega)]
          simp
        · simp
      rw [h1, sub_zero]
      exact freeLine_nonneg le_rfl j
    rw [← h, mul_zero, add_zero] at hmk
    linarith
  have huneg : u (s j) j < 0 := by
    have := mul_nonneg hε0.le (hs j hjF).1
    linarith
  have hD : HasDerivAt (fun r => u r j + ε * r)
      ((u (s j) (j - 1) + u (s j) (j + 1)) / 2 - u (s j) j + ε) (s j) := by
    refine (((freeLine_deriv (s j) j).sub (freeLine_deriv (s j) (j + 1))).add
      ((hasDerivAt_id (s j)).const_mul ε)).congr_deriv ?_
    simp only [hu, sub_add_cancel, add_sub_cancel_right]
    ring
  have hle : (u (s j) (j - 1) + u (s j) (j + 1)) / 2 - u (s j) j + ε ≤ 0 := by
    have hwithin : IsMinOn (fun r => u r j + ε * r) (Icc 0 (s j)) (s j) := fun r hr =>
      hsmin j hjF r ⟨hr.1, hr.2.trans (hs j hjF).2⟩
    have hseg : segment ℝ (s j) 0 ⊆ Icc 0 (s j) := by
      rw [segment_symm, segment_eq_Icc hsj0.le]
    have h := hwithin.isLocalMinOn.hasFDerivWithinAt_nonneg hD.hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset hseg)
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, zero_sub] at h
    nlinarith
  have hright := hall (j + 1) (by omega)
  have hleft : u (s j) j ≤ u (s j) (j - 1) := by
    rcases hj0.eq_or_lt with h | h
    · have e : u (s j) (j - 1) = -u (s j) j := by
        simp only [hu, ← h, zero_sub, neg_add_cancel, zero_add]
        rw [freeLine_neg]
        ring
      rw [e]
      linarith
    · have := hall (j - 1) (by omega)
      linarith
  linarith

/-! ## The size at the origin and the differences -/

private lemma freeLine_zero_le {t : ℝ} (ht : 0 ≤ t) : freeLine t 0 ≤ 2 / Real.sqrt (1 + t) := by
  have hs : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 (by linarith)
  have h1 : freeLine t 0 ≤ 1 :=
    le_hasSum (hasSum_freeLine ht) 0 fun k _ => freeLine_nonneg ht k
  rw [le_div_iff₀ hs]
  rcases le_or_gt t 3 with h3 | h3
  · have : Real.sqrt (1 + t) ≤ 2 := by
      rw [Real.sqrt_le_left zero_le_two]
      linarith
    exact (mul_le_of_le_one_left hs.le h1).trans this
  have ht0 : 0 < t := by linarith
  have hπ := Real.pi_pos
  set b : ℝ := t * (2 / Real.pi ^ 2) with hb
  have hb0 : 0 < b := mul_pos ht0 (by positivity)
  have hI : freeLine t 0 ≤ (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / b) := by
    unfold freeLine
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← integral_gaussian b, intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_mono_on ?_ (integrable_exp_neg_mul_sq hb0).integrableOn
      measurableSet_Ioc fun θ hθ => ?_).trans (setIntegral_le_integral
      (integrable_exp_neg_mul_sq hb0) (Eventually.of_forall fun _ => (Real.exp_pos _).le))
    · exact (by fun_prop : Continuous fun θ : ℝ =>
        Real.exp (-t * (1 - Real.cos θ)) * Real.cos (((0 : ℤ) : ℝ) * θ)).integrableOn_Ioc
    · have h := Real.cos_le_one_sub_mul_cos_sq (abs_le.2 ⟨hθ.1.le, hθ.2⟩)
      rw [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (show 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ by linarith)
        ht0.le
      rw [hb]
      linarith
  have hsq : Real.sqrt (Real.pi / b) * Real.sqrt (1 + t) ≤ 4 * Real.pi := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_left (by positivity)]
    have e : Real.pi / b * (1 + t) = Real.pi ^ 3 * (1 + t) / (2 * t) := by
      rw [hb]
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h4 := Real.pi_le_four
    have h5 : Real.pi * (1 + t) ≤ 32 * t := by nlinarith
    have := mul_le_mul_of_nonneg_left h5 (sq_nonneg Real.pi)
    nlinarith
  calc freeLine t 0 * Real.sqrt (1 + t)
      ≤ (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / b) * Real.sqrt (1 + t) :=
        mul_le_mul_of_nonneg_right hI hs.le
    _ ≤ (2 * Real.pi)⁻¹ * (4 * Real.pi) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2 := by field_simp; ring

private lemma hasSum_abs_diff {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k => |freeLine t (k + 1) - freeLine t k|) (2 * freeLine t 0) := by
  have hf := (hasSum_freeLine ht).summable
  have hnat : HasSum (fun n : ℕ => freeLine t n - freeLine t (n + 1 : ℕ)) (freeLine t 0) := by
    have hs : Summable fun n : ℕ => freeLine t n := hf.comp_injective Nat.cast_injective
    have h := hs.hasSum.sub ((hasSum_nat_add_iff' 1).2 hs.hasSum)
    simpa using h
  have h1 : HasSum (fun n : ℕ => |freeLine t ((n : ℤ) + 1) - freeLine t n|) (freeLine t 0) := by
    refine hnat.congr_fun fun n => ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (freeLine_succ_le ht (by omega)))]
    push_cast
    rfl
  have h2 : HasSum (fun n : ℕ => |freeLine t (-((n : ℤ) + 1) + 1) - freeLine t (-((n : ℤ) + 1))|)
      (freeLine t 0) := by
    refine h1.congr_fun fun n => ?_
    rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring, freeLine_neg, freeLine_neg, abs_sub_comm]
  rw [two_mul]
  exact HasSum.of_nat_of_neg_add_one (f := fun k => |freeLine t (k + 1) - freeLine t k|) h1 h2

theorem FreeLine_holds : FreeLine := by
  refine ⟨4, fun t ht => ⟨freeLine_nonneg ht, hasSum_freeLine ht, ?_,
    (hasSum_abs_diff ht).summable, ?_⟩⟩
  · exact (freeLine_zero_le ht).trans (by gcongr; norm_num)
  · rw [(hasSum_abs_diff ht).tsum_eq]
    have e : (4 : ℝ) / Real.sqrt (1 + t) = 2 * (2 / Real.sqrt (1 + t)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (freeLine_zero_le ht) zero_le_two

end ArwPoint
