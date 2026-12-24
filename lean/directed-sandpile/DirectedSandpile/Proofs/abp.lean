/-
Lemma abp, the maximum principle (first line of eq. abp): slide in time and in space, then
integrate over the small space slopes.

-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.volume_slopes_eq_sum

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

private theorem abp_toRd_sub (x y : Site d) : toRd (x - y) = toRd x - toRd y := by
  ext i
  simp [toRd]

/-- A nonempty closure has a nonempty parabolic boundary: its earliest point. -/
private theorem abp_pbdry_nonempty (A : Finset (Pt d)) (h : (clos A).Nonempty) :
    (pbdry A).Nonempty := by
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image (clos A) (fun z => z.1) h
  refine ⟨z, Finset.mem_sdiff.2 ⟨hz, fun hzA => ?_⟩⟩
  have hp : (z.1 - 1, z.2) ∈ clos A :=
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, hzA, Finset.mem_insert_self _ _⟩)
  have h1 : z.1 ≤ z.1 - 1 := hmin _ hp
  omega

/-- Step 1: a slope between the two maxima is a slope of `u` in `A`. -/
private theorem abp_slide (A : Finset (Pt d)) (u : Pt d → ℝ) (p : Rd d) (lam : ℝ)
    (hb : ∀ z' ∈ pbdry A, u z' - inner ℝ p (toRd z'.2) < lam)
    (hm : ∃ z' ∈ clos A, lam ≤ u z' - inner ℝ p (toRd z'.2)) :
    (p, lam) ∈ slopes u A := by
  classical
  set S := (clos A).filter (fun z => lam ≤ u z - inner ℝ p (toRd z.2)) with hS
  have hSne : S.Nonempty := by
    obtain ⟨z', hz', h⟩ := hm
    exact ⟨z', Finset.mem_filter.2 ⟨hz', h⟩⟩
  obtain ⟨z1, hz1, hmin⟩ := Finset.exists_min_image S (fun z => z.1) hSne
  have hz1' := Finset.mem_filter.1 hz1
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image ((clos A).filter (fun z => z.1 = z1.1))
    (fun z => u z - inner ℝ p (toRd z.2)) ⟨z1, Finset.mem_filter.2 ⟨hz1'.1, rfl⟩⟩
  obtain ⟨hzc, hzt⟩ := Finset.mem_filter.1 hz
  have hzl : lam ≤ u z - inner ℝ p (toRd z.2) :=
    hz1'.2.trans (hmax z1 (Finset.mem_filter.2 ⟨hz1'.1, rfl⟩))
  have hzA : z ∈ A := by
    by_contra h
    have := hb z (Finset.mem_sdiff.2 ⟨hzc, h⟩)
    linarith
  refine Set.mem_iUnion₂.2 ⟨z, hzA, ?_, ?_, ?_⟩
  · intro z' hz' ht
    by_contra h
    have hz'S : z' ∈ S := Finset.mem_filter.2 ⟨hz', by
      have h' : inner ℝ p (toRd z'.2) + lam < u z' := not_le.1 h
      linarith⟩
    have := hmin z' hz'S
    omega
  · show inner ℝ p (toRd z.2) + lam ≤ u z
    linarith
  · intro z' hz' ht
    exact hmax z' (Finset.mem_filter.2 ⟨hz', ht.trans hzt⟩)

theorem abp (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset (Pt d)) (R : ℝ), 0 < R →
      (∀ z ∈ clos A, ∀ z' ∈ clos A, ‖toRd (z.2 - z'.2)‖ ≤ R) →
      ∀ u : Pt d → ℝ, ∀ z ∈ clos A, ∃ z' ∈ pbdry A,
        u z ≤ u z' + C * (R ^ d * (volume (slopes u A)).toReal) ^ ((1 : ℝ) / (d + 1)) := by
  set ω : ℝ := (volume (Metric.ball (0 : Rd d) 1)).toReal with hω
  have hω0 : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Rd d) one_pos).ne'
      measure_ball_lt_top.ne
  refine ⟨2 * (1 / ω) ^ ((1 : ℝ) / (d + 1)),
    mul_pos two_pos (Real.rpow_pos_of_pos (one_div_pos.2 hω0) _), ?_⟩
  intro A R hR hdiam u z hz
  have hne : (clos A).Nonempty := ⟨z, hz⟩
  have hpne := abp_pbdry_nonempty A hne
  obtain ⟨z0, hz0, hmax⟩ := Finset.exists_max_image (clos A) u hne
  obtain ⟨zb, hzb, hbmax⟩ := Finset.exists_max_image (pbdry A) u hpne
  set V : ℝ := (volume (slopes u A)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨zb, hzb, (hmax z hz).trans ?_⟩
  set a := u z0 - u zb with ha
  suffices hmain : a ≤ 2 * (1 / ω) ^ ((1 : ℝ) / (d + 1)) * (R ^ d * V) ^ ((1 : ℝ) / (d + 1)) by
    linarith
  rcases le_or_gt a 0 with ha0 | ha0
  · exact ha0.trans (mul_nonneg (mul_nonneg two_pos.le
      (Real.rpow_nonneg (one_div_pos.2 hω0).le _)) (Real.rpow_nonneg (by positivity) _))
  -- the two maxima
  set m : Rd d → ℝ := fun p => (clos A).sup' hne (fun z' => u z' - inner ℝ p (toRd z'.2)) with hm
  set b : Rd d → ℝ := fun p => (pbdry A).sup' hpne (fun z' => u z' - inner ℝ p (toRd z'.2)) with hb
  have hcm : Continuous m :=
    Continuous.finset_sup'_apply hne (fun z' _ => by fun_prop)
  have hcb : Continuous b :=
    Continuous.finset_sup'_apply hpne (fun z' _ => by fun_prop)
  set r : ℝ := a / (2 * R) with hr
  have hr0 : 0 < r := div_pos ha0 (by positivity)
  -- Step 2
  have hgap : ∀ p : Rd d, ‖p‖ ≤ r → a / 2 ≤ m p - b p := by
    intro p hp
    have h1 : u z0 - inner ℝ p (toRd z0.2) ≤ m p :=
      Finset.le_sup' (fun z' => u z' - inner ℝ p (toRd z'.2)) hz0
    have h2 : b p ≤ u z0 - inner ℝ p (toRd z0.2) - a / 2 := by
      refine Finset.sup'_le _ _ (fun z' hz' => ?_)
      have h3 : u z' ≤ u zb := hbmax z' hz'
      have h4 : ‖toRd z0.2 - toRd z'.2‖ ≤ R := by
        rw [← abp_toRd_sub]
        exact hdiam z0 hz0 z' (Finset.mem_sdiff.1 hz').1
      have h5 : inner ℝ p (toRd z0.2 - toRd z'.2) ≤ a / 2 := by
        refine (real_inner_le_norm _ _).trans ?_
        refine (mul_le_mul hp h4 (norm_nonneg _) hr0.le).trans (le_of_eq ?_)
        rw [hr]; field_simp
      rw [inner_sub_right] at h5
      linarith
    linarith
  -- Step 3
  set S : Set (Rd d × ℝ) := {q | ‖q.1‖ ≤ r ∧ b q.1 < q.2 ∧ q.2 ≤ m q.1} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_le (continuous_norm.comp continuous_fst).measurable measurable_const).inter
      ((measurableSet_lt (hcb.comp continuous_fst).measurable measurable_snd).inter
        (measurableSet_le measurable_snd (hcm.comp continuous_fst).measurable))
  have hSsub : S ⊆ slopes u A := by
    rintro ⟨p, lam⟩ ⟨-, h1, h2⟩
    refine abp_slide A u p lam (fun z' hz' => ?_) ?_
    · exact lt_of_le_of_lt (Finset.le_sup' (fun z' => u z' - inner ℝ p (toRd z'.2)) hz') h1
    · obtain ⟨z', hz', h⟩ := Finset.exists_mem_eq_sup' hne (fun z' => u z' - inner ℝ p (toRd z'.2))
      exact ⟨z', hz', h2.trans (le_of_eq h)⟩
  have hlow : ENNReal.ofReal (a / 2) * volume (Metric.closedBall (0 : Rd d) r) ≤ volume S := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hSm, ← setLIntegral_const]
    refine le_trans (setLIntegral_mono' measurableSet_closedBall (fun p hp => ?_))
      (setLIntegral_le_lintegral _ _)
    rw [mem_closedBall_zero_iff] at hp
    have hsec : Prod.mk p ⁻¹' S = Set.Ioc (b p) (m p) := by
      ext lam
      simp [hS, hp]
    rw [hsec, Real.volume_Ioc]
    exact ENNReal.ofReal_le_ofReal (hgap p hp)
  have hfin : volume (slopes u A) ≠ ⊤ := (DirectedSandpile.volume_slopes_ne_top u A).2
  have hreal : a / 2 * (r ^ d * ω) ≤ V := by
    have h := ENNReal.toReal_mono hfin (hlow.trans (measure_mono hSsub))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      Measure.addHaar_closedBall volume (0 : Rd d) hr0.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, ← hω] at h
  have hpow : a ^ (d + 1) ≤ 2 ^ (d + 1) * ((1 / ω) * (R ^ d * V)) := by
    have e : a / 2 * (r ^ d * ω) = a ^ (d + 1) * ω / (2 ^ (d + 1) * R ^ d) := by
      rw [hr, div_pow, mul_pow, pow_succ, pow_succ]
      field_simp
    rw [e, div_le_iff₀ (by positivity)] at hreal
    have e2 : 2 ^ (d + 1) * ((1 / ω) * (R ^ d * V)) = V * (2 ^ (d + 1) * R ^ d) / ω := by
      field_simp
    rw [e2, le_div_iff₀ hω0]
    exact hreal
  have hq : (0 : ℝ) ≤ (1 : ℝ) / (d + 1) := by positivity
  have h := Real.rpow_le_rpow (pow_nonneg ha0.le _) hpow hq
  have hroot : ∀ x : ℝ, 0 ≤ x → (x ^ (d + 1)) ^ ((1 : ℝ) / (d + 1)) = x := by
    intro x hx
    have := Real.pow_rpow_inv_natCast hx (Nat.succ_ne_zero d)
    rwa [Nat.cast_succ, ← one_div] at this
  rw [hroot a ha0.le, Real.mul_rpow (by positivity) (by positivity), hroot 2 two_pos.le,
    Real.mul_rpow (one_div_pos.2 hω0).le (by positivity), ← mul_assoc] at h
  exact h

end DirectedSandpile
