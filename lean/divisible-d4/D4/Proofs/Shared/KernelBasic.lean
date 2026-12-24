/-
Basic facts on the lattice kernel `K_t` used by S03 and S04: decay of `χ`, the sum over
the shifts, positivity of the moments.
-/
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- `χ` decays at least quadratically. -/
lemma kb_decay (χ : 𝓢(ℝ, ℝ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, χ u ≤ M * (1 + u ^ 2)⁻¹ := by
  obtain ⟨M0, h0p, h0⟩ := χ.decay 0 0
  obtain ⟨M2, h2p, h2⟩ := χ.decay 2 0
  refine ⟨M0 + M2, by positivity, fun u => ?_⟩
  have a := h0 u
  have b := h2 u
  rw [norm_iteratedFDeriv_zero, pow_zero, one_mul] at a
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs u, sq_abs] at b
  have hu : (0 : ℝ) < 1 + u ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hu]
  have h1 : χ u ≤ ‖χ u‖ := Real.le_norm_self _
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
  nlinarith

/-- `Σ_j (1 + (t j)²)⁻¹ ≤ 1 + π/t`. -/
lemma kb_sum (t : ℝ) (ht : 0 < t) :
    Summable (fun j : ℤ => (1 + (t * j) ^ 2)⁻¹) ∧
      ∑' j : ℤ, (1 + (t * j) ^ 2)⁻¹ ≤ 1 + Real.pi / t := by
  set g : ℝ → ℝ := fun x => (1 + (t * x) ^ 2)⁻¹ with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => by rw [hg]; positivity
  have hpart : ∀ n : ℕ, ∑ i ∈ Finset.range n, g ((i : ℝ) + 1) ≤ Real.pi / 2 / t := by
    intro n
    have hanti : AntitoneOn g (Set.Icc (0 : ℝ) (0 + n)) := by
      intro a ha b _ hab
      have h1 : t * a ≤ t * b := mul_le_mul_of_nonneg_left hab ht.le
      have h2 : 0 ≤ t * a := mul_nonneg ht.le ha.1
      exact inv_anti₀ (by positivity) (by nlinarith)
    have h := hanti.sum_le_integral
    simp only [zero_add, Nat.cast_add, Nat.cast_one] at h
    refine h.trans ?_
    have h2 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (n : ℝ))
      (fun x : ℝ => (1 + x ^ 2)⁻¹) ht.ne'
    rw [hg]
    simp only
    rw [h2, integral_inv_one_add_sq, mul_zero, Real.arctan_zero, sub_zero, smul_eq_mul,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (Real.arctan_lt_pi_div_two _).le ht.le
  have hs : Summable fun n : ℕ => g ((n : ℝ) + 1) :=
    summable_of_sum_range_le (fun n => hg0 _) hpart
  have hle : ∑' n : ℕ, g ((n : ℝ) + 1) ≤ Real.pi / 2 / t :=
    Real.tsum_le_of_sum_range_le (fun n => hg0 _) hpart
  have hnat : Summable fun n : ℕ => g (n : ℝ) := by
    refine (summable_nat_add_iff 1).1 ?_
    simpa using hs
  have hneg : (fun n : ℕ => g (((-((n : ℤ) + 1)) : ℤ) : ℝ)) = fun n : ℕ => g ((n : ℝ) + 1) := by
    funext n
    simp only [hg]
    push_cast
    ring_nf
  have hsum : HasSum (fun j : ℤ => g (j : ℝ))
      (∑' n : ℕ, g (n : ℝ) + ∑' n : ℕ, g ((n : ℝ) + 1)) := by
    refine HasSum.of_nat_of_neg_add_one (f := fun j : ℤ => g (j : ℝ)) ?_ ?_
    · simpa using hnat.hasSum
    · rw [hneg]; exact hs.hasSum
  refine ⟨hsum.summable, ?_⟩
  show ∑' j : ℤ, g (j : ℝ) ≤ 1 + Real.pi / t
  rw [hsum.tsum_eq, hnat.tsum_eq_zero_add]
  have h0 : g ((0 : ℕ) : ℝ) = 1 := by simp [hg]
  have h1 : (fun b : ℕ => g (((b + 1 : ℕ)) : ℝ)) = fun n : ℕ => g ((n : ℝ) + 1) := by
    funext n; push_cast; rfl
  rw [h0, h1]
  have : Real.pi / t = Real.pi / 2 / t + Real.pi / 2 / t := by ring
  linarith

/-- The shifted angles are far from zero. -/
lemma kb_shift (ξ : E4) (j : ℤ) : Real.pi * |(j : ℝ)| ≤ |theta ξ + 2 * Real.pi * j| := by
  have h0 : 0 ≤ theta ξ := Real.arccos_nonneg _
  have h1 : theta ξ ≤ Real.pi := Real.arccos_le_pi _
  have hp := Real.pi_pos
  rcases lt_trichotomy j 0 with h | h | h
  · have hj : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
    rw [abs_of_neg (by linarith : (j : ℝ) < 0)]
    have h2 : Real.pi * (j : ℝ) ≤ -Real.pi := by nlinarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  · subst h; simp
  · have hj : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : (1 : ℤ) ≤ j)
    rw [abs_of_pos (by linarith : (0 : ℝ) < j)]
    have h2 : 0 ≤ Real.pi * (j : ℝ) := by positivity
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith

/-- One term of the sum over the shifts. -/
lemma kb_term (χ : 𝓢(ℝ, ℝ)) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ u : ℝ, χ u ≤ M * (1 + u ^ 2)⁻¹)
    (c t : ℝ) (hc : 0 < c) (hct : c ≤ t) (ξ : E4) (j : ℤ) :
    χ (t * (theta ξ + 2 * Real.pi * j)) ≤ M * (1 + (c * Real.pi * j) ^ 2)⁻¹ := by
  refine (hM _).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hM0)
  have h1 : c * (Real.pi * |(j : ℝ)|) ≤ t * |theta ξ + 2 * Real.pi * j| :=
    mul_le_mul hct (kb_shift ξ j) (by positivity) (hc.le.trans hct)
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, mul_pow, sq_abs] at h2
  rw [mul_pow t, sq_abs] at h2
  have h3 : (c * Real.pi * j) ^ 2 = c ^ 2 * (Real.pi ^ 2 * (j : ℝ) ^ 2) := by ring
  rw [h3, mul_pow t]
  linarith

/-- The sum over the shifts. -/
noncomputable def kbS (χ : ℝ → ℝ) (t : ℝ) (ξ : E4) : ℝ :=
  ∑' j : ℤ, χ (t * (theta ξ + 2 * Real.pi * j))

lemma kb_theta_continuous : Continuous theta := by
  unfold theta lam
  exact Real.continuous_arccos.comp ((continuous_finsetSum _ fun i _ =>
    Real.continuous_cos.comp (PiLp.continuous_apply 2 _ i)).div_const _)

lemma kb_S_summable (χ : 𝓢(ℝ, ℝ)) (h0 : ∀ u, 0 ≤ χ u) (t : ℝ) (ht : 0 < t) (ξ : E4) :
    Summable fun j : ℤ => χ (t * (theta ξ + 2 * Real.pi * j)) := by
  obtain ⟨M, hM0, hM⟩ := kb_decay χ
  exact Summable.of_nonneg_of_le (fun j => h0 _)
    (fun j => kb_term χ M hM0 hM t t ht le_rfl ξ j)
    ((kb_sum (t * Real.pi) (by positivity)).1.mul_left M)

/-- `Σ_j χ(t(θ + 2πj)) ≤ M(1 + 1/t)`. -/
lemma kb_S_le (χ : 𝓢(ℝ, ℝ)) (h0 : ∀ u, 0 ≤ χ u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → ∀ ξ : E4, kbS χ t ξ ≤ M * (1 + 1 / t) := by
  obtain ⟨M, hM0, hM⟩ := kb_decay χ
  refine ⟨M, hM0, fun t ht ξ => ?_⟩
  have htp : 0 < t * Real.pi := by positivity
  have h1 : kbS χ t ξ ≤ ∑' j : ℤ, M * (1 + (t * Real.pi * j) ^ 2)⁻¹ :=
    (kb_S_summable χ h0 t ht ξ).tsum_le_tsum (fun j => kb_term χ M hM0 hM t t ht le_rfl ξ j)
      ((kb_sum _ htp).1.mul_left M)
  rw [tsum_mul_left] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ((kb_sum _ htp).2.trans (le_of_eq ?_)) hM0)
  have := Real.pi_pos.ne'
  field_simp

/-- Continuity of the sum in `(t, ξ)` for `t ≥ 1`. -/
lemma kb_S_continuous (χ : 𝓢(ℝ, ℝ)) (h0 : ∀ u, 0 ≤ χ u) :
    Continuous fun p : ℝ × E4 => kbS χ (max p.1 1) p.2 := by
  obtain ⟨M, hM0, hM⟩ := kb_decay χ
  unfold kbS
  refine continuous_tsum (u := fun j : ℤ => M * (1 + (1 * Real.pi * j) ^ 2)⁻¹) (fun j => ?_)
    ((kb_sum (1 * Real.pi) (by positivity)).1.mul_left M) (fun j p => ?_)
  · have := kb_theta_continuous
    exact χ.continuous.comp (by fun_prop)
  · rw [Real.norm_of_nonneg (h0 _)]
    exact kb_term χ M hM0 hM 1 _ one_pos (le_max_right _ _) p.2 j

lemma kb_point (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) : ∃ u : ℝ, 0 < u ∧ 0 < χ u := by
  obtain ⟨x, hx⟩ : ∃ x, χ x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h.ne_zero (by ext x; simpa using hc x)
  have hpos : 0 < χ |x| := by
    have h1 : 0 < χ x := lt_of_le_of_ne (h.nonneg x) (Ne.symm hx)
    rcases abs_choice x with e | e
    · rwa [e]
    · rw [e, h.even]; exact h1
  have hopen : IsOpen {u : ℝ | 0 < χ u} := isOpen_lt continuous_const χ.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen |x| hpos
  refine ⟨|x| + ε / 2, by positivity, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

lemma kb_moment (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (j : ℕ) : 0 < moment χ j := by
  unfold moment
  have hint : IntegrableOn (fun t : ℝ => t ^ (j - 1) * χ t) (Set.Ioi 0) := by
    refine ((χ.integrable_pow_mul volume (j - 1)).integrableOn (s := Set.Ioi 0)).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.norm_of_nonneg (le_of_lt ht), Real.norm_of_nonneg (h.nonneg t)]
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · obtain ⟨u, hu, hχu⟩ := kb_point χ h
    have hopen : IsOpen ({v : ℝ | 0 < χ v} ∩ Set.Ioi 0) :=
      (isOpen_lt continuous_const χ.continuous).inter isOpen_Ioi
    refine (hopen.measure_pos volume ⟨u, hχu, hu⟩).trans_le (measure_mono fun v hv => ?_)
    exact ⟨(mul_pos (pow_pos hv.2 _) hv.1).ne', hv.2⟩
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    exact mul_nonneg (pow_nonneg (le_of_lt ht) _) (h.nonneg t)

lemma kb_factor_pos (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (t : ℝ) (ht : 0 < t) :
    0 < 4 * nuStar ^ 2 * (t ^ 4 / moment χ 4 + t ^ 2 / (6 * moment χ 2)) := by
  have h4 := kb_moment χ h 4
  have h2 := kb_moment χ h 2
  have hν : 0 < nuStar := by unfold nuStar; positivity
  positivity

lemma kb_Khat (χ : ℝ → ℝ) (t : ℝ) (ξ : E4) : Khat χ t ξ =
    4 * nuStar ^ 2 * (t ^ 4 / moment χ 4 + t ^ 2 / (6 * moment χ 2)) * kbS χ t ξ := rfl

lemma kb_Khat_nonneg (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (t : ℝ) (ht : 0 < t) (ξ : E4) :
    0 ≤ Khat χ t ξ := by
  rw [kb_Khat]
  exact mul_nonneg (kb_factor_pos χ h t ht).le (tsum_nonneg fun j => h.nonneg _)

lemma kb_Khat_continuous_max (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) :
    Continuous fun p : ℝ × E4 => Khat χ (max p.1 1) p.2 := by
  simp only [kb_Khat]
  refine Continuous.mul ?_ (kb_S_continuous χ h.nonneg)
  fun_prop

lemma kb_Khat_continuous (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (t : ℝ) (ht : 0 < t) :
    Continuous fun ξ : E4 => Khat χ t ξ := by
  obtain ⟨M, hM0, hM⟩ := kb_decay χ
  simp only [kb_Khat]
  refine continuous_const.mul ?_
  unfold kbS
  refine continuous_tsum (u := fun j : ℤ => M * (1 + (t * Real.pi * j) ^ 2)⁻¹) (fun j => ?_)
    ((kb_sum (t * Real.pi) (by positivity)).1.mul_left M) (fun j ξ => ?_)
  · have := kb_theta_continuous
    exact χ.continuous.comp (by fun_prop)
  · rw [Real.norm_of_nonneg (h.nonneg _)]
    exact kb_term χ M hM0 hM t t ht le_rfl ξ j

lemma kb_torus_compact : IsCompact torusBox := by
  refine (isCompact_closedBall (0 : E4) (4 * Real.pi)).of_isClosed_subset ?_ ?_
  · have : torusBox = ⋂ i : Fin 4, (fun ξ : E4 => ξ i) ⁻¹' Set.Icc (-Real.pi) Real.pi := by
      ext ξ; simp [torusBox]
    rw [this]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  · intro ξ hξ
    rw [mem_closedBall_zero_iff]
    have hp := Real.pi_pos
    have h1 : ‖ξ‖ ^ 2 ≤ (4 * Real.pi) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have h2 : ∀ i : Fin 4, (ξ i) ^ 2 ≤ Real.pi ^ 2 := fun i =>
        sq_le_sq' (hξ i).1 (hξ i).2
      refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      nlinarith [sq_nonneg Real.pi]
    exact (abs_le_of_sq_le_sq' h1 (by positivity)).2

lemma kb_Klat_zero (χ : ℝ → ℝ) (t : ℝ) :
    Klat χ t 0 = ((2 * Real.pi) ^ 4)⁻¹ * ∫ ξ in torusBox, Khat χ t ξ := by
  have h0 : toE (0 : Z4) = 0 := by
    unfold toE
    ext i
    simp
  unfold Klat
  rw [h0]
  simp

/-- `K_t` is even. -/
lemma kb_Klat_neg (χ : ℝ → ℝ) (t : ℝ) (x : Z4) : Klat χ t (-x) = Klat χ t x := by
  have h : toE (-x) = -toE x := by
    ext i
    simp [toE]
  unfold Klat
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [h, inner_neg_left, Real.cos_neg]

lemma kb_Klat_measurable_time (χ : 𝓢(ℝ, ℝ)) (x : Z4) :
    Measurable fun t : ℝ => Klat χ t x := by
  have h : Measurable fun p : ℝ × E4 => Real.cos (inner ℝ (toE x) p.2) * Khat χ p.1 p.2 := by
    have hθ : Measurable fun p : ℝ × E4 => theta p.2 := by
      unfold theta lam
      exact Real.continuous_arccos.measurable.comp
        (Continuous.measurable (by fun_prop))
    have hsum : Measurable fun p : ℝ × E4 => ∑' j : ℤ, χ (p.1 * (theta p.2 + 2 * Real.pi * j)) :=
      Measurable.tsum fun j => χ.continuous.measurable.comp
        (measurable_fst.mul (hθ.add_const _))
    have hc : Measurable fun p : ℝ × E4 => Real.cos (inner ℝ (toE x) p.2) :=
      Continuous.measurable (by fun_prop)
    unfold Khat
    exact hc.mul (((measurable_const.mul (((measurable_fst.pow_const 4).div_const _).add
      ((measurable_fst.pow_const 2).div_const _)))).mul hsum)
  unfold Klat
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict torusBox)).measurable.const_mul _

end D4
