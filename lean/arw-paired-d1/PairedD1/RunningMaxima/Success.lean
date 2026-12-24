import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Statements
import PairedD1.Maps.Measurability
import PairedD1.Maps.Determinacy

/-!
The second event of `records:le:trial` (lines 1490 to 1509): the second and third pieces succeed
together with probability at least `p₀ ^ k / 3`. The bounds at all inputs come from the tail bound,
the bound at one point from the pulses of length `l`, the two are obtained together by coupling the
middle map with two independent copies, and the third piece is independent of the second.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths ArwHyper.Variance

/-- Both residuals of a map of length `l`, read from its rational values. -/
noncomputable def SuccessPiece_res (l : ℝ) (d : MapData) (a c : ℚ) : ℝ × ℝ :=
  ((d (a, c)).1 - ((a : ℝ) - c) / l, (d (a, c)).2 - ((c : ℝ) - a) / l)

/-- The data whose residuals obey a bound at all the rational inputs selected by `p`. -/
def SuccessPiece_box (l : ℝ) (B : ℚ → ℚ → ℝ) (p : ℚ → ℚ → Prop) : Set MapData :=
  {d | ∀ a c : ℚ, p a c →
    |(SuccessPiece_res l d a c).1| + |(SuccessPiece_res l d a c).2| ≤ B a c}

/-- The data whose residuals at one input pair are both at least `v`. -/
def SuccessPiece_large (r : ℚ) (a c v : ℝ) : Set MapData :=
  {d | v ≤ (residD r d a c).1 ∧ v ≤ (residD r d a c).2}

theorem SuccessPiece_box_meas (l : ℝ) (B : ℚ → ℚ → ℝ) (p : ℚ → ℚ → Prop) :
    MeasurableSet (SuccessPiece_box l B p) := by
  have e : SuccessPiece_box l B p = ⋂ a : ℚ, ⋂ c : ℚ, ⋂ (_ : p a c),
        {d : MapData | |(SuccessPiece_res l d a c).1| + |(SuccessPiece_res l d a c).2| ≤ B a c} := by
    ext d
    simp only [SuccessPiece_box, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun c =>
    MeasurableSet.iInter fun _ => measurableSet_le ?_ measurable_const
  have h : Measurable fun d : MapData => d (a, c) := measurable_pi_apply (a, c)
  exact ((measurable_fst.comp h).sub_const _).norm.add ((measurable_snd.comp h).sub_const _).norm

attribute [local irreducible] MapData.ev in
theorem SuccessPiece_ev_meas (a c : ℝ) : Measurable fun d : MapData => d.ev a c := by
  have hEv : Measurable fun p : MapData × (ℝ × ℝ) => p.1.ev p.2.1 p.2.2 := Maps.A1_holds.2.1
  have h := hEv.comp (measurable_prodMk_right (α := MapData) (y := ((a, c) : ℝ × ℝ)))
  exact h

theorem SuccessPiece_large_meas (r : ℚ) (a c v : ℝ) :
    MeasurableSet (SuccessPiece_large r a c v) :=
  (measurableSet_le measurable_const
    ((measurable_fst.comp (SuccessPiece_ev_meas a c)).sub_const _)).inter
  (measurableSet_le measurable_const
    ((measurable_snd.comp (SuccessPiece_ev_meas a c)).sub_const _))

/-- The data whose values at rational inputs are their limits from below. -/
def SuccessPiece_version : Set MapData := {d | ∀ a c : ℚ, d.ev a c = d (a, c)}

theorem SuccessPiece_version_meas : MeasurableSet SuccessPiece_version := by
  have e : SuccessPiece_version = ⋂ a : ℚ, ⋂ c : ℚ, {d : MapData | d.ev a c = d (a, c)} := by
    ext d
    simp only [SuccessPiece_version, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun c =>
    measurableSet_eq_fun (SuccessPiece_ev_meas _ _) (measurable_pi_apply (a, c))

/-! ### Passing between rational and real inputs -/

/-- A bound with a continuous right side passes from the rational inputs to all inputs. -/
theorem SuccessPiece_below {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} (hM : MapFamily P F G) (x y : ℚ) (hxy : x < y) :
    ∀ᵐ ω ∂P, ∀ B : ℝ → ℝ → ℝ, (Continuous fun w : ℝ × ℝ => B w.1 w.2) → ∀ a c : ℝ,
      (∀ᶠ n in atTop,
        |(resid F G x y (below a n) (below c n) ω).1|
          + |(resid F G x y (below a n) (below c n) ω).2| ≤ B (below a n) (below c n)) →
      |(resid F G x y a c ω).1| + |(resid F G x y a c ω).2| ≤ B a c := by
  filter_upwards [hM.fromBelow x y hxy] with ω h B hB a c hev
  have ha := Maps.A1_below a
  have hc := Maps.A1_below c
  have hp : Tendsto (fun n => ((below a n : ℝ), (below c n : ℝ))) atTop (𝓝 (a, c)) :=
    ha.2.2.prodMk_nhds hc.2.2
  have hw : Tendsto (fun n => ((below a n : ℝ), (below c n : ℝ))) atTop
      (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp
      (Eventually.of_forall fun n => ⟨ha.1 n, hc.1 n⟩)
  have hFG := (h a c).comp hw
  have h1 := (hFG.fst_nhds.sub ((ha.2.2.sub hc.2.2).div_const ((y : ℝ) - x))).abs
  have h2 := (hFG.snd_nhds.sub ((hc.2.2.sub ha.2.2).div_const ((y : ℝ) - x))).abs
  exact le_of_tendsto_of_tendsto (h1.add h2) ((hB.tendsto (a, c)).comp hp) hev

theorem SuccessPiece_norm {Q B e f : ℝ} (hQ : 0 < Q) (h : |e| + |f| ≤ Q * B) :
    |e / Q| + |f / Q| ≤ B := by
  rw [abs_div, abs_div, abs_of_pos hQ, ← add_div, div_le_iff₀ hQ, mul_comm]
  exact h

theorem SuccessPiece_coord {D : ℝ} (hD : 0 < D) (α e : ℝ) : |α + e * D - α| / D = |e| := by
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hD, mul_div_assoc, div_self hD.ne', mul_one]

/-- A bound in the normalized inputs, from the bound at the rational inputs. -/
theorem SuccessPiece_all {Ω : Type} {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {x y : ℚ} {ω : Ω}
    (hb : ∀ B : ℝ → ℝ → ℝ, (Continuous fun w : ℝ × ℝ => B w.1 w.2) → ∀ a c : ℝ,
      (∀ᶠ n in atTop,
        |(resid F G x y (below a n) (below c n) ω).1|
          + |(resid F G x y (below a n) (below c n) ω).2| ≤ B (below a n) (below c n)) →
      |(resid F G x y a c ω).1| + |(resid F G x y a c ω).2| ≤ B a c)
    (α γ : ℝ) {D Q : ℝ} (hD : 0 < D) (hQ : 0 < Q) (β : ℝ → ℝ)
    (hβ : Continuous fun w : ℝ × ℝ => β ((|w.1 - α| + |w.2 - γ|) / D))
    (h : ∀ a c : ℚ, |(resid F G x y a c ω).1| + |(resid F G x y a c ω).2|
      ≤ Q * β ((|(a : ℝ) - α| + |(c : ℝ) - γ|) / D)) (u v : ℝ) :
    |(resid F G x y (α + u * D) (γ + v * D) ω).1 / Q|
      + |(resid F G x y (α + u * D) (γ + v * D) ω).2 / Q| ≤ β (|u| + |v|) := by
  refine SuccessPiece_norm hQ ?_
  have h1 := hb (fun a c => Q * β ((|a - α| + |c - γ|) / D)) (continuous_const.mul hβ)
    (α + u * D) (γ + v * D) (Eventually.of_forall fun n => h _ _)
  rwa [add_div, SuccessPiece_coord hD, SuccessPiece_coord hD] at h1

/-- The same on the box of radius one. -/
theorem SuccessPiece_unit {Ω : Type} {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {x y : ℚ} {ω : Ω}
    (hb : ∀ B : ℝ → ℝ → ℝ, (Continuous fun w : ℝ × ℝ => B w.1 w.2) → ∀ a c : ℝ,
      (∀ᶠ n in atTop,
        |(resid F G x y (below a n) (below c n) ω).1|
          + |(resid F G x y (below a n) (below c n) ω).2| ≤ B (below a n) (below c n)) →
      |(resid F G x y a c ω).1| + |(resid F G x y a c ω).2| ≤ B a c)
    (α γ : ℝ) {D Q C : ℝ} (hD : 0 < D) (hQ : 0 < Q)
    (h : ∀ a c : ℚ, |(a : ℝ) - α| ≤ 2 * D ∧ |(c : ℝ) - γ| ≤ 2 * D →
      |(resid F G x y a c ω).1| + |(resid F G x y a c ω).2| ≤ C * Q)
    (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |(resid F G x y (α + u * D) (γ + v * D) ω).1 / Q|
      + |(resid F G x y (α + u * D) (γ + v * D) ω).2 / Q| ≤ C := by
  refine SuccessPiece_norm hQ ?_
  have hbox : ∀ (e β : ℝ), |e| ≤ 1 →
      ∀ᶠ n in atTop, |(below (β + e * D) n : ℝ) - β| ≤ 2 * D := by
    intro e β he
    have h1 := (((Maps.A1_below (β + e * D)).2.2.sub_const β).abs)
    have h2 : |β + e * D - β| < 2 * D := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hD]
      have := mul_le_of_le_one_left hD.le he
      linarith
    exact (h1.eventually_lt_const h2).mono fun n hn => hn.le
  refine (hb (fun _ _ => C * Q) continuous_const (α + u * D) (γ + v * D) ?_).trans_eq
    (mul_comm C Q)
  filter_upwards [hbox u α hu, hbox v γ hv] with n h1 h2
  exact h _ _ ⟨h1, h2⟩

/-- A bound in the normalized inputs, read back at any input pair. -/
theorem SuccessPiece_read {Ω : Type} {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {x y : ℚ} {ω : Ω}
    (α γ : ℝ) {D Q : ℝ} (hD : 0 < D) (hQ : 0 < Q) (β : ℝ → ℝ)
    (h : ∀ u v : ℝ, |(resid F G x y (α + u * D) (γ + v * D) ω).1 / Q|
      + |(resid F G x y (α + u * D) (γ + v * D) ω).2 / Q| ≤ β (|u| + |v|)) (a c : ℝ) :
    |(resid F G x y a c ω).1| + |(resid F G x y a c ω).2|
      ≤ Q * β ((|a - α| + |c - γ|) / D) := by
  have h1 := h ((a - α) / D) ((c - γ) / D)
  rw [div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne', add_sub_cancel, add_sub_cancel,
    abs_div, abs_div (resid F G x y a c ω).2, abs_of_pos hQ, ← add_div, div_le_iff₀ hQ,
    abs_div (a - α), abs_div (c - γ), abs_of_pos hD, ← add_div, mul_comm] at h1
  exact h1

/-! ### The real inequalities -/

theorem SuccessPiece_one_le_log {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- The confidence which makes an exponential error at most `p ^ k / M`. -/
theorem SuccessPiece_exp {C p M : ℝ} {k : ℕ} (hC : 0 < C) (hp : 0 < p) (hM : 0 < M)
    (hk : 1 ≤ k) :
    C * Real.exp (-((-Real.log p + Real.log (M * C + 3)) * k)) ≤ p ^ k / M := by
  have hw : (0 : ℝ) < M * C + 3 := by positivity
  have h1 : 1 ≤ M * C + 3 := by nlinarith [mul_pos hM hC]
  have h2 : M * C + 3 ≤ (M * C + 3) ^ k := le_self_pow₀ h1 (by omega)
  rw [show -((-Real.log p + Real.log (M * C + 3)) * k)
      = (k : ℝ) * Real.log p - (k : ℝ) * Real.log (M * C + 3) by ring,
    Real.exp_sub, Real.exp_nat_mul, Real.exp_log hp, Real.exp_nat_mul, Real.exp_log hw,
    mul_div_assoc', div_le_div_iff₀ (by positivity) hM]
  have h3 : C * M ≤ (M * C + 3) ^ k := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 (pow_pos hp k).le]

theorem SuccessPiece_mul_log {t : ℝ} (ht : 0 < t) :
    t ^ (9 / 20 : ℝ) * (-Real.log t) ≤ 20 / 9 := by
  have hu : 0 < t ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos ht _
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hu)
  rw [Real.log_inv, Real.log_rpow ht] at h
  have h2 := mul_le_mul_of_nonneg_left h hu.le
  rw [mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at h2
  nlinarith

/-- The units of the second piece against those of the whole length. -/
theorem SuccessPiece_units {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {q : ℝ → ℝ} {κ : ℝ} (hU : Units P F G q κ)
    {r R t : ℝ} (hr : 0 < r) (hR : 0 < R) (ht : 0 < t) (ht1 : t ≤ 1) (hlo : t / 2 ≤ r / R)
    (hhi : r / R ≤ t) :
    q r ≤ t ^ (9 / 20 : ℝ) * q R ∧ r * q r ≤ t ^ (29 / 20 : ℝ) * (R * q R) ∧
      t ^ (31 / 20 : ℝ) * (R * q R) ≤ 4 * (r * q r) := by
  have hρ : 0 < r / R := div_pos hr hR
  have hrR : r ≤ R := (div_le_one hR).1 (hhi.trans ht1)
  have hQ : 0 < q R := hU.family.q_pos R hR
  have hq : 0 < q r := hU.family.q_pos r hr
  obtain ⟨hlow, hup⟩ := hU.ratio r R hr hrR
  have h1 : q r ≤ t ^ (9 / 20 : ℝ) * q R := by
    rw [← div_le_iff₀ hQ]
    exact hup.trans (Real.rpow_le_rpow hρ.le hhi (by norm_num))
  have hr' : r = r / R * R := by field_simp
  refine ⟨h1, ?_, ?_⟩
  · have e : t ^ (29 / 20 : ℝ) = t * t ^ (9 / 20 : ℝ) := by
      rw [show (29 / 20 : ℝ) = 1 + 9 / 20 by norm_num, Real.rpow_add ht, Real.rpow_one]
    have h2 : r ≤ t * R := (div_le_iff₀ hR).1 hhi
    calc r * q r ≤ (t * R) * (t ^ (9 / 20 : ℝ) * q R) :=
          mul_le_mul h2 h1 hq.le (mul_nonneg ht.le hR.le)
      _ = t ^ (29 / 20 : ℝ) * (R * q R) := by rw [e]; ring
  · have h2 : t ^ (31 / 20 : ℝ) ≤ 4 * (r / R) ^ (31 / 20 : ℝ) := by
      have h3 : t ^ (31 / 20 : ℝ) ≤ (2 * (r / R)) ^ (31 / 20 : ℝ) :=
        Real.rpow_le_rpow ht.le (by linarith) (by norm_num)
      rw [Real.mul_rpow (by norm_num) hρ.le] at h3
      have h4 : (2 : ℝ) ^ (31 / 20 : ℝ) ≤ 4 := by
        have h := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
          (show (31 / 20 : ℝ) ≤ (2 : ℕ) by norm_num)
        rw [Real.rpow_natCast] at h
        norm_num at h ⊢
        exact h
      exact h3.trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hρ.le _))
    have h5 : (r / R) ^ (31 / 20 : ℝ) ≤ (r / R) * (q r / q R) := by
      rw [show (31 / 20 : ℝ) = 1 + 11 / 20 by norm_num, Real.rpow_add hρ, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hlow hρ.le
    calc t ^ (31 / 20 : ℝ) * (R * q R)
        ≤ (4 * ((r / R) * (q r / q R))) * (R * q R) :=
          mul_le_mul_of_nonneg_right (h2.trans (by linarith)) (mul_nonneg hR.le hQ.le)
      _ = 4 * (r * q r) := by
          have := hQ.ne'
          have := hR.ne'
          field_simp

/-- The pulse of `k` cells at this `k` exceeds the level `2 M`. -/
theorem SuccessPiece_push {t η M : ℝ} {k : ℕ} (ht : 0 < t) (hη : 0 < η)
    (hM : 0 < M) (htM : t ≤ (η / (32 * M + η)) ^ 20) (hk : t ^ (-(4 / 3) : ℝ) ≤ k) :
    2 * M ≤ (t / (2 * k)) ^ (11 / 20 : ℝ) * ((k : ℝ) * η / 8) := by
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (Real.rpow_pos_of_pos ht _) hk
  have hb : 0 ≤ η / (32 * M + η) := div_nonneg hη.le (by linarith)
  have h1 : t ^ (1 / 20 : ℝ) ≤ η / (32 * M + η) := by
    have h := Real.rpow_le_rpow ht.le htM (show (0 : ℝ) ≤ 1 / 20 by norm_num)
    have e := Real.pow_rpow_inv_natCast hb (n := 20) (by norm_num)
    rw [show ((20 : ℕ) : ℝ)⁻¹ = 1 / 20 by norm_num] at e
    rwa [e] at h
  have h2 : (32 * M + η) / η ≤ t ^ (-(1 / 20) : ℝ) := by
    rw [Real.rpow_neg ht.le, ← inv_div η]
    exact inv_anti₀ (Real.rpow_pos_of_pos ht _) h1
  have h3 : t ^ (-(3 / 5) : ℝ) ≤ (k : ℝ) ^ (9 / 20 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg ht.le _) hk
      (show (0 : ℝ) ≤ 9 / 20 by norm_num)
    rw [← Real.rpow_mul ht.le] at h
    rwa [show (-(4 / 3) : ℝ) * (9 / 20) = -(3 / 5) by norm_num] at h
  have h4 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(11 / 20) : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
      (show (-1 : ℝ) ≤ -(11 / 20) by norm_num)
    rw [Real.rpow_neg_one] at h
    linarith
  have h5 : (t / (2 * k)) ^ (11 / 20 : ℝ) * (k : ℝ)
      = (2 : ℝ) ^ (-(11 / 20) : ℝ) * (t ^ (11 / 20 : ℝ) * (k : ℝ) ^ (9 / 20 : ℝ)) := by
    have e : (k : ℝ) ^ (9 / 20 : ℝ) * (k : ℝ) ^ (11 / 20 : ℝ) = k := by
      rw [← Real.rpow_add hk0, show (9 / 20 : ℝ) + 11 / 20 = 1 by norm_num, Real.rpow_one]
    have hk11 : (k : ℝ) ^ (11 / 20 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hk0 _).ne'
    have h211 : (2 : ℝ) ^ (11 / 20 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    rw [Real.div_rpow ht.le (by positivity), Real.mul_rpow (by norm_num) hk0.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    linear_combination (-1 : ℝ) * e
  have h6 : t ^ (-(1 / 20) : ℝ) = t ^ (11 / 20 : ℝ) * t ^ (-(3 / 5) : ℝ) := by
    rw [← Real.rpow_add ht]
    norm_num
  have h7 : t ^ (-(1 / 20) : ℝ) / 2 ≤ (t / (2 * k)) ^ (11 / 20 : ℝ) * (k : ℝ) := by
    rw [h5, h6, div_eq_inv_mul, ← one_div]
    exact mul_le_mul h4 (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg ht.le _))
      (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _))
      (Real.rpow_nonneg (by norm_num) _)
  have h8 : (32 * M + η) ≤ t ^ (-(1 / 20) : ℝ) * η := (div_le_iff₀ hη).1 h2
  have h9 := mul_le_mul_of_nonneg_right h7 (show (0 : ℝ) ≤ η / 8 by linarith)
  calc 2 * M ≤ t ^ (-(1 / 20) : ℝ) / 2 * (η / 8) := by nlinarith
    _ ≤ (t / (2 * k)) ^ (11 / 20 : ℝ) * (k : ℝ) * (η / 8) := h9
    _ = (t / (2 * k)) ^ (11 / 20 : ℝ) * ((k : ℝ) * η / 8) := by ring

theorem SuccessPiece_log4 : Real.log 4 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_gt_d9]

theorem SuccessPiece_log18 : Real.log 18 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num), show (3 : ℝ) = (3 : ℕ) * 1 by norm_num,
    Real.exp_nat_mul]
  have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
  exact le_trans (by norm_num) h

/-- The tail bound at confidence `A k` gives the crude bound. -/
theorem SuccessPiece_crude {CT qr Q z w D E S A C k : ℝ} (hCT : 0 < CT) (_hqr0 : 0 ≤ qr)
    (hQ : 0 < Q) (hz : 0 < z) (hw : 0 < w) (hD : 0 < D) (hE : 0 < E) (hS : 0 ≤ S)
    (hA : 1 ≤ A) (hk : 1 ≤ k) (hqr : qr ≤ z * Q) (hDE : D / E ≤ 4 / w)
    (hC : 2 * CT * (A + 3) ≤ C) :
    2 * CT * qr * (A * k + Real.log (2 + S / E))
      ≤ Q * (C * z * (k + Real.log (2 + S / D / w))) := by
  have h1 : S / E ≤ 4 * (S / D / w) := by
    have e : S / E = S / D * (D / E) := by
      have := hD.ne'
      field_simp
    rw [e]
    refine (mul_le_mul_of_nonneg_left hDE (div_nonneg hS hD.le)).trans_eq ?_
    ring
  have h2 : 0 ≤ S / D / w := div_nonneg (div_nonneg hS hD.le) hw.le
  have h3 : 0 ≤ S / E := div_nonneg hS hE.le
  have h4 : Real.log (2 + S / E) ≤ 2 + Real.log (2 + S / D / w) := by
    have h5 : Real.log (2 + S / E) ≤ Real.log (4 * (2 + S / D / w)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h5
    linarith [SuccessPiece_log4]
  have h6 : 0 ≤ Real.log (2 + S / D / w) := Real.log_nonneg (by linarith)
  have h7 : 0 ≤ Real.log (2 + S / E) := Real.log_nonneg (by linarith)
  have h8 : A * k + Real.log (2 + S / E) ≤ (A + 3) * (k + Real.log (2 + S / D / w)) := by
    have h9 : 0 ≤ (A + 2) * Real.log (2 + S / D / w) := mul_nonneg (by linarith) h6
    nlinarith
  have h10 : 0 ≤ A * k + Real.log (2 + S / E) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith)) h7
  have h11 : (0 : ℝ) ≤ k + Real.log (2 + S / D / w) := by linarith
  calc 2 * CT * qr * (A * k + Real.log (2 + S / E))
      ≤ 2 * CT * (z * Q) * ((A + 3) * (k + Real.log (2 + S / D / w))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hqr (by linarith)) h8 h10
          (mul_nonneg (by linarith) (mul_nonneg hz.le hQ.le))
    _ = (2 * CT * (A + 3)) * (Q * z * (k + Real.log (2 + S / D / w))) := by ring
    _ ≤ C * (Q * z * (k + Real.log (2 + S / D / w))) :=
        mul_le_mul_of_nonneg_right hC (mul_nonneg (mul_nonneg hQ.le hz.le) h11)
    _ = Q * (C * z * (k + Real.log (2 + S / D / w))) := by ring

/-- The tail bound at a constant confidence gives the bound on the small box. -/
theorem SuccessPiece_small {CT qr Q D E S t C θ : ℝ} (hCT : 0 < CT) (hQ : 0 < Q) (_hD : 0 < D)
    (hE : 0 < E) (hS : 0 ≤ S) (hS4 : S ≤ 4 * D) (ht : 0 ≤ t) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hqr : qr ≤ θ ^ (9 / 20 : ℝ) * Q) (hDE : D / E ≤ 4 / θ ^ (31 / 20 : ℝ))
    (hC : 2 * CT * (t + 7) ≤ C) :
    2 * CT * qr * (t + Real.log (2 + S / E)) ≤ C * Q := by
  have hw : 0 < θ ^ (31 / 20 : ℝ) := Real.rpow_pos_of_pos hθ _
  have hw1 : θ ^ (31 / 20 : ℝ) ≤ 1 := Real.rpow_le_one hθ.le hθ1 (by norm_num)
  have hz : 0 < θ ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos hθ _
  have hz1 : θ ^ (9 / 20 : ℝ) ≤ 1 := Real.rpow_le_one hθ.le hθ1 (by norm_num)
  have h1 : S / E ≤ 16 / θ ^ (31 / 20 : ℝ) := by
    have h2 : S / E ≤ 4 * (D / E) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hS4 hE.le
    refine h2.trans ((mul_le_mul_of_nonneg_left hDE (by norm_num)).trans_eq ?_)
    ring
  have h3 : 0 ≤ S / E := div_nonneg hS hE.le
  have h4 : Real.log (2 + S / E) ≤ 3 - 31 / 20 * Real.log θ := by
    have h5 : 2 + S / E ≤ 18 / θ ^ (31 / 20 : ℝ) := by
      have h6 : 2 ≤ 2 / θ ^ (31 / 20 : ℝ) := by
        rw [le_div_iff₀ hw]
        linarith
      have e : 18 / θ ^ (31 / 20 : ℝ) = 2 / θ ^ (31 / 20 : ℝ) + 16 / θ ^ (31 / 20 : ℝ) := by ring
      linarith
    have h7 := Real.log_le_log (by linarith) h5
    rw [Real.log_div (by norm_num) hw.ne', Real.log_rpow hθ] at h7
    linarith [SuccessPiece_log18]
  have h8 : θ ^ (9 / 20 : ℝ) * (t + Real.log (2 + S / E)) ≤ t + 7 := by
    have h9 := mul_le_mul_of_nonneg_left h4 hz.le
    have h10 := SuccessPiece_mul_log hθ
    have h11 : θ ^ (9 / 20 : ℝ) * (t + 3) ≤ t + 3 := mul_le_of_le_one_left (by linarith) hz1
    linarith
  have h12 : 0 ≤ t + Real.log (2 + S / E) := add_nonneg ht (Real.log_nonneg (by linarith))
  calc 2 * CT * qr * (t + Real.log (2 + S / E))
      ≤ 2 * CT * (θ ^ (9 / 20 : ℝ) * Q) * (t + Real.log (2 + S / E)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqr (by linarith)) h12
    _ = (2 * CT * Q) * (θ ^ (9 / 20 : ℝ) * (t + Real.log (2 + S / E))) := by ring
    _ ≤ (2 * CT * Q) * (t + 7) :=
        mul_le_mul_of_nonneg_left h8 (mul_nonneg (by linarith) hQ.le)
    _ = (2 * CT * (t + 7)) * Q := by ring
    _ ≤ C * Q := mul_le_mul_of_nonneg_right hC hQ.le

/-- The separation of the two centres. -/
theorem SuccessPiece_apart {C₀ A k D E θ ζ : ℝ} (hC₀ : 0 < C₀) (hA : 0 ≤ A) (_hk : 0 ≤ k)
    (hD : 0 < D) (hE : 0 < E) (hED : E ≤ D) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hkθ : k ≤ 2 * θ ^ (-(4 / 3) : ℝ)) (hDr : E ≤ θ ^ (29 / 20 : ℝ) * D)
    (hζ : C₀ * (4 * A + 3) + 1 ≤ |ζ|) :
    C₀ * (2 * (D / E) + A * k) * E + C₀ * (1 + A * k) * E < |ζ| * D := by
  have hkE : k * E ≤ 2 * D := by
    have h1 : k * E ≤ (2 * θ ^ (-(4 / 3) : ℝ)) * (θ ^ (29 / 20 : ℝ) * D) :=
      mul_le_mul hkθ hDr hE.le (mul_nonneg (by norm_num) (Real.rpow_nonneg hθ.le _))
    have h2 : θ ^ (-(4 / 3) : ℝ) * θ ^ (29 / 20 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hθ]
      exact Real.rpow_le_one hθ.le hθ1 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 * D by linarith)
    linear_combination h1 + h3
  have e : C₀ * (2 * (D / E) + A * k) * E + C₀ * (1 + A * k) * E
      = C₀ * (2 * D + 2 * A * (k * E) + E) := by
    have := hE.ne'
    field_simp
    ring
  rw [e]
  have h4 : C₀ * (2 * D + 2 * A * (k * E) + E) ≤ C₀ * (4 * A + 3) * D := by
    rw [mul_assoc C₀ (4 * A + 3) D]
    refine mul_le_mul_of_nonneg_left ?_ hC₀.le
    have := mul_le_mul_of_nonneg_left hkE (show 0 ≤ 2 * A by linarith)
    linarith
  exact h4.trans_lt (mul_lt_mul_of_pos_right (by linarith) hD)

/-- The pulse of `k` cells exceeds the level `2 M Q`. -/
theorem SuccessPiece_level {θ η Cs M Q ql u v e : ℝ} {k : ℕ} (hθ : 0 < θ) (hη : 0 < η)
    (hM : 0 < M) (hQ : 0 < Q) (hql0 : 0 < ql) (hθM : θ ≤ (η / (32 * M + η)) ^ 20)
    (hk : θ ^ (-(4 / 3) : ℝ) ≤ k) (hk1 : (1 : ℝ) ≤ k) (hkbig : 2 + 8 * Cs / η ≤ (k : ℝ))
    (hql : (θ / (2 * k)) ^ (11 / 20 : ℝ) * Q ≤ ql) (huv : η ≤ u + v) (he : -Cs ≤ e) :
    2 * M * Q ≤ e * ql + ((k : ℝ) - 1) * (u * ql + v * ql) / 4 := by
  have hpush := SuccessPiece_push (k := k) hθ hη hM hθM hk
  have hbig : (k : ℝ) * η / 8 ≤ -Cs + ((k : ℝ) - 1) * η / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hkbig (show 0 ≤ η / 8 by linarith)
    have e1 : (2 + 8 * Cs / η) * (η / 8) = η / 4 + Cs := by
      have := hη.ne'
      field_simp
      ring
    linarith
  have h1 : -Cs + ((k : ℝ) - 1) * η / 4 ≤ e + ((k : ℝ) - 1) * (u + v) / 4 := by
    have := mul_le_mul_of_nonneg_left huv (show (0 : ℝ) ≤ k - 1 by linarith)
    linarith
  have h2 : 0 ≤ (k : ℝ) * η / 8 := by positivity
  calc 2 * M * Q
      ≤ ((θ / (2 * k)) ^ (11 / 20 : ℝ) * ((k : ℝ) * η / 8)) * Q :=
        mul_le_mul_of_nonneg_right hpush hQ.le
    _ = ((θ / (2 * k)) ^ (11 / 20 : ℝ) * Q) * ((k : ℝ) * η / 8) := by ring
    _ ≤ ql * (e + ((k : ℝ) - 1) * (u + v) / 4) := mul_le_mul hql (hbig.trans h1) h2 hql0.le
    _ = e * ql + ((k : ℝ) - 1) * (u * ql + v * ql) / 4 := by ring

/-! ### The law of the middle map -/

/-- The failure of a rational bound on the law is at most the failure of the tail bound. -/
theorem SuccessPiece_fail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {x y r : ℚ} (hylen : (y : ℝ) - x = r)
    (hdm : Measurable (dataOf F G x y)) {ν : Measure MapData} (hν : P.map (dataOf F G x y) = ν)
    (B : ℚ → ℚ → ℝ) (p : ℚ → ℚ → Prop) (T : ℝ → ℝ → Ω → Prop)
    (h : ∀ (ω : Ω) (a c : ℚ), p a c → ¬ T a c ω →
      |(resid F G x y a c ω).1| + |(resid F G x y a c ω).2| ≤ B a c) :
    ν.real (SuccessPiece_box r B p)ᶜ ≤ P.real {ω | ∃ a c : ℝ, T a c ω} := by
  rw [← hν, map_measureReal_apply hdm (SuccessPiece_box_meas _ _ _).compl]
  refine measureReal_mono ?_
  intro ω hω
  by_contra hno
  apply hω
  intro a c hp
  have e : SuccessPiece_res r (dataOf F G x y ω) a c = resid F G x y a c ω := by
    simp only [SuccessPiece_res, resid, dataOf, hylen]
  rw [e]
  exact h ω a c hp fun hc => hno ⟨a, c, hc⟩

/-- The two events on the middle piece are obtained together by the coupling with two
independent copies. -/
theorem SuccessPiece_couple {ν : Measure MapData} [IsProbabilityMeasure ν] (r : ℚ)
    {α γ δ D E B v t ρ C₁ : ℝ} (hE : 0 < E) (_hED : E ≤ D) (hC₁ : 0 < C₁)
    (hρ : 0 ≤ ρ) {Sc : Set MapData} (hSc : MeasurableSet Sc)
    (hver : ν.real SuccessPiece_versionᶜ = 0)
    (hsmall : 9 / 10 ≤ ν.real (SuccessPiece_box r (fun _ _ => B)
      (fun a c => |(a : ℝ) - α| ≤ 2 * D ∧ |(c : ℝ) - γ| ≤ 2 * D)))
    (hlarge : ρ ≤ ν.real (SuccessPiece_large r (α + δ) (γ + δ) v))
    (hcrude : ν.real Scᶜ ≤ ρ / 10)
    (herr : C₁ * ∑ i : Fin 2, Real.exp (-![t, t] i) ≤ ρ / 10)
    (hcoup : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (μ : Measure Ω') (M : Ω' → MapData)
      (N : Fin 2 → Ω' → MapData), IsProbabilityMeasure μ ∧ Measurable M ∧
      (∀ j, Measurable (N j)) ∧ μ.map M = ν ∧ (∀ j, μ.map (N j) = ν) ∧ iIndepFun N μ ∧
      μ {w | ∃ (j : Fin 2) (a c : ℝ), |a - ![α, α + δ] j| ≤ ![2 * (D / E), 1] j * E ∧
          |c - ![γ, γ + δ] j| ≤ ![2 * (D / E), 1] j * E ∧ (M w).ev a c ≠ (N j w).ev a c}
        ≤ ENNReal.ofReal (C₁ * ∑ j, Real.exp (-![t, t] j))) :
    ρ / 2 ≤ ν.real (SuccessPiece_box r (fun _ _ => B)
      (fun a c => |(a : ℝ) - α| ≤ 2 * D ∧ |(c : ℝ) - γ| ≤ 2 * D)
        ∩ SuccessPiece_large r (α + δ) (γ + δ) v ∩ Sc) := by
  obtain ⟨Ω', _, μ, Mm, N, hμ, hMm, hNm, hMlaw, hNlaw, hind, hbad⟩ := hcoup
  have hSsm := SuccessPiece_box_meas r (fun _ _ => B)
    (fun a c => |(a : ℝ) - α| ≤ 2 * D ∧ |(c : ℝ) - γ| ≤ 2 * D)
  have hSlm := SuccessPiece_large_meas r (α + δ) (γ + δ) v
  have hlawS : ∀ (Z : Ω' → MapData), Measurable Z → μ.map Z = ν → ∀ S : Set MapData,
      MeasurableSet S → μ.real (Z ⁻¹' S) = ν.real S := fun Z hZ hZl S hS => by
    rw [← hZl, map_measureReal_apply hZ hS]
  have hprod : μ.real (N 0 ⁻¹' (SuccessPiece_box r (fun _ _ => B)
        (fun a c => |(a : ℝ) - α| ≤ 2 * D ∧ |(c : ℝ) - γ| ≤ 2 * D))
      ∩ N 1 ⁻¹' (SuccessPiece_large r (α + δ) (γ + δ) v))
      = ν.real (SuccessPiece_box r (fun _ _ => B)
          (fun a c => |(a : ℝ) - α| ≤ 2 * D ∧ |(c : ℝ) - γ| ≤ 2 * D))
        * ν.real (SuccessPiece_large r (α + δ) (γ + δ) v) := by
    have h1 := (hind.indepFun (show (0 : Fin 2) ≠ 1 by decide)).measure_inter_preimage_eq_mul
      _ _ hSsm hSlm
    rw [measureReal_def, h1, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      hlawS _ (hNm 0) (hNlaw 0) _ hSsm, hlawS _ (hNm 1) (hNlaw 1) _ hSlm]
  set Bad : Set Ω' := {w | ∃ (j : Fin 2) (a c : ℝ), |a - ![α, α + δ] j| ≤ ![2 * (D / E), 1] j * E ∧
      |c - ![γ, γ + δ] j| ≤ ![2 * (D / E), 1] j * E ∧ (Mm w).ev a c ≠ (N j w).ev a c} with hBad
  have hbadr : μ.real Bad ≤ ρ / 10 :=
    (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC₁.le
      (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)) hbad).trans herr
  have hsub : N 0 ⁻¹' (SuccessPiece_box r (fun _ _ => B)
        (fun a c => |(a : ℝ) - α| ≤ 2 * D ∧ |(c : ℝ) - γ| ≤ 2 * D))
      ∩ N 1 ⁻¹' (SuccessPiece_large r (α + δ) (γ + δ) v)
      ⊆ Mm ⁻¹' (SuccessPiece_box r (fun _ _ => B)
          (fun a c => |(a : ℝ) - α| ≤ 2 * D ∧ |(c : ℝ) - γ| ≤ 2 * D)
            ∩ SuccessPiece_large r (α + δ) (γ + δ) v ∩ Sc)
        ∪ Bad ∪ Mm ⁻¹' Scᶜ ∪ Mm ⁻¹' SuccessPiece_versionᶜ
        ∪ N 0 ⁻¹' SuccessPiece_versionᶜ := by
    intro w ⟨h0, h1⟩
    by_contra hno
    simp only [Set.mem_union, not_or] at hno
    obtain ⟨⟨⟨⟨hA, hB⟩, hC⟩, hMV⟩, hNV⟩ := hno
    have hMS : Mm w ∈ Sc := not_not.1 hC
    have hMV' : Mm w ∈ SuccessPiece_version := not_not.1 hMV
    have hNV' : N 0 w ∈ SuccessPiece_version := not_not.1 hNV
    have hagree : ∀ (j : Fin 2) (a c : ℝ),
        |a - ![α, α + δ] j| ≤ ![2 * (D / E), 1] j * E →
        |c - ![γ, γ + δ] j| ≤ ![2 * (D / E), 1] j * E →
        (Mm w).ev a c = (N j w).ev a c := by
      intro j a c ha hc
      by_contra hne
      exact hB ⟨j, a, c, ha, hc, hne⟩
    refine hA ⟨⟨?_, ?_⟩, hMS⟩
    · intro a c hbox
      have e2 : 2 * (D / E) * E = 2 * D := by
        have := hE.ne'
        field_simp
      have h2 := hagree 0 a c (hbox.1.trans_eq e2.symm) (hbox.2.trans_eq e2.symm)
      rw [hMV' a c, hNV' a c] at h2
      have h3 := h0 a c hbox
      unfold SuccessPiece_res at h3 ⊢
      rw [h2]
      exact h3
    · have h2 : (Mm w).ev (α + δ) (γ + δ) = (N 1 w).ev (α + δ) (γ + δ) := by
        refine hagree 1 _ _ ?_ ?_
        · change |α + δ - (α + δ)| ≤ 1 * E
          rw [sub_self, abs_zero]
          linarith
        · change |γ + δ - (γ + δ)| ≤ 1 * E
          rw [sub_self, abs_zero]
          linarith
      change v ≤ (residD r (Mm w) (α + δ) (γ + δ)).1 ∧ v ≤ (residD r (Mm w) (α + δ) (γ + δ)).2
      unfold residD
      rw [h2]
      exact h1
  have h5 := (measureReal_mono (μ := μ) hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add_left
      ((measureReal_union_le _ _).trans (add_le_add_left
        ((measureReal_union_le _ _).trans (add_le_add_left
          (measureReal_union_le _ _) _)) _)) _))
  rw [hprod, hlawS _ hMm hMlaw _ ((hSsm.inter hSlm).inter hSc),
    hlawS _ hMm hMlaw _ hSc.compl, hlawS _ hMm hMlaw _ SuccessPiece_version_meas.compl,
    hlawS _ (hNm 0) (hNlaw 0) _ SuccessPiece_version_meas.compl, hver] at h5
  have h6 := mul_le_mul hsmall hlarge hρ measureReal_nonneg
  linarith

/-- The maps of two adjacent intervals are independent. -/
theorem SuccessPiece_indep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} (hM : MapFamily P F G) {x y R : ℚ} (hxy : x < y)
    (hyR : y < R) {S T : Set MapData} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    P.real (dataOf F G x y ⁻¹' S ∩ dataOf F G y R ⁻¹' T)
      = P.real (dataOf F G x y ⁻¹' S) * P.real (dataOf F G y R ⁻¹' T) := by
  have hmono : StrictMono ![x, y, R] := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    · exact hxy
    · exact hyR
  have h1 := (hM.indep 2 ![x, y, R] hmono).indepFun (show (0 : Fin 2) ≠ 1 by decide)
  have hφ : ∀ (a b : ℚ) (i : {s : ℚ × ℚ // a ≤ s.1 ∧ s.1 < s.2 ∧ s.2 ≤ b}),
      Measurable fun (Z : {s : ℚ × ℚ // a ≤ s.1 ∧ s.1 < s.2 ∧ s.2 ≤ b} → ℝ → ℝ → ℝ × ℝ)
        (p : ℚ × ℚ) => Z i p.1 p.2 := by
    intro a b i
    refine Measurable.of_eval fun p => ?_
    exact (measurable_pi_apply (p.2 : ℝ)).comp
      ((measurable_pi_apply (p.1 : ℝ)).comp (measurable_pi_apply i))
  have h2 := h1.comp (hφ x y ⟨(x, y), le_rfl, hxy, le_rfl⟩)
    (hφ y R ⟨(y, R), le_rfl, hyR, le_rfl⟩)
  have h3 := h2.measure_inter_preimage_eq_mul S T hS hT
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal h3

/-! ### The proof -/

set_option maxHeartbeats 1000000 in
-- the constants and the assembly of the lemmas above
theorem SuccessPiece_holds : SuccessPiece := by
  intro hHigh Ω _ P _ F G q κ hU C₆ p₀ η Cs _ hp₀ hp1 hη hCs hThird
  obtain ⟨CT, hCT, hT⟩ := hU.family.tail
  obtain ⟨C₀, C₁, hC₀, hC₁, hsep⟩ := hU.family.sep
  have hM : MapFamily P F G := hU.family.toMapFamily
  have hData : DataStmt := (Maps.A3_holds Maps.A1_holds.1).1
  obtain ⟨L₃, hL₃⟩ := hThird
  -- the confidences and the two constants
  obtain ⟨A₁, hA₁⟩ : ∃ A : ℝ, A = -Real.log p₀ + Real.log (10 * CT + 3) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A : ℝ, A = -Real.log p₀ + Real.log (10 * (2 * C₁) + 3) := ⟨_, rfl⟩
  obtain ⟨t₀, ht₀⟩ : ∃ A : ℝ, A = Real.log (10 * CT + 3) := ⟨_, rfl⟩
  have hlp : 0 ≤ -Real.log p₀ := neg_nonneg.2 (Real.log_nonpos hp₀.le hp1)
  have ht₀1 : 1 ≤ t₀ := by
    rw [ht₀]
    exact SuccessPiece_one_le_log (by linarith)
  have hA₁1 : 1 ≤ A₁ := by linarith
  have hA₂1 : 1 ≤ A₂ := by
    have : 1 ≤ Real.log (10 * (2 * C₁) + 3) := SuccessPiece_one_le_log (by linarith)
    linarith
  obtain ⟨C₇, hC₇⟩ : ∃ C : ℝ, C = 2 * CT * (A₁ + t₀ + 10) := ⟨_, rfl⟩
  have hC₇0 : 0 < C₇ := by
    rw [hC₇]
    exact mul_pos (by linarith) (by linarith)
  refine ⟨C₇, C₀ * (4 * A₂ + 3) + 1, hC₇0, fun W M hW hM0 => ?_⟩
  obtain ⟨θ₀, hθ₀⟩ : ∃ b : ℝ,
      b = min (1 / 4) (min (η / (2 * η + 8 * Cs)) ((η / (32 * M + η)) ^ 20)) := ⟨_, rfl⟩
  have hθ₀0 : 0 < θ₀ := by
    rw [hθ₀]
    exact lt_min (by norm_num) (lt_min (div_pos hη (by linarith))
      (pow_pos (div_pos hη (by linarith)) _))
  refine ⟨θ₀, hθ₀0, fun θ hθ0 hθ => ⟨max L₃ 2, ?_⟩⟩
  intro L hL j hj l u v h s hl hlo hhi huv huvC hPulse
  rw [hθ₀] at hθ
  have hθ4 : (θ : ℝ) ≤ 1 / 4 := hθ.trans (min_le_left _ _)
  have hθk : (θ : ℝ) ≤ η / (2 * η + 8 * Cs) :=
    hθ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθM : (θ : ℝ) ≤ (η / (32 * M + η)) ^ 20 :=
    hθ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht : (0 : ℝ) < θ := by exact_mod_cast hθ0
  have ht1 : (θ : ℝ) ≤ 1 := hθ4.trans (by norm_num)
  -- the number of cells
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = kOf (θ : ℝ) := ⟨_, rfl⟩
  rw [← hk] at hlo hhi ⊢
  have hkge : (θ : ℝ) ^ (-(4 / 3) : ℝ) ≤ k := by
    rw [hk]
    exact Nat.le_ceil _
  have hpow1 : 1 ≤ (θ : ℝ) ^ (-(4 / 3) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by norm_num)
  have hkle : (k : ℝ) ≤ 2 * (θ : ℝ) ^ (-(4 / 3) : ℝ) := by
    have : (k : ℝ) < (θ : ℝ) ^ (-(4 / 3) : ℝ) + 1 := by
      rw [hk]
      exact Nat.ceil_lt_add_one (Real.rpow_nonneg ht.le _)
    linarith
  have hk1r : (1 : ℝ) ≤ k := hpow1.trans hkge
  have hk1 : 1 ≤ k := by exact_mod_cast hk1r
  have hkbig : 2 + 8 * Cs / η ≤ (k : ℝ) := by
    have h1 : (θ : ℝ)⁻¹ ≤ (θ : ℝ) ^ (-(4 / 3) : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
    have h2 : (2 * η + 8 * Cs) / η ≤ (θ : ℝ)⁻¹ := by
      rw [← inv_div η]
      exact inv_anti₀ ht hθk
    have e : (2 * η + 8 * Cs) / η = 2 + 8 * Cs / η := by
      have := hη.ne'
      field_simp
    linarith
  -- the lengths
  obtain ⟨R, hRdef⟩ : ∃ R : ℚ, R = dyad j := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : ℚ, r = (k : ℚ) * l := ⟨_, rfl⟩
  obtain ⟨x, hxdef⟩ : ∃ x : ℚ, x = cut1 L j := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : ℚ, y = x + r := ⟨_, rfl⟩
  have hR0 : 0 < R := by
    rw [hRdef]
    unfold dyad
    positivity
  have hr0 : 0 < r := by
    rw [hrdef]
    exact mul_pos (by exact_mod_cast hk1) hl
  have hrθ : r ≤ θ * R := by
    rw [← hRdef, ← hrdef] at hhi
    exact (div_le_iff₀ hR0).1 hhi
  have hθ4q : θ ≤ 1 / 4 := by
    have : (θ : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by
      push_cast
      exact hθ4
    exact_mod_cast this
  have hr4 : r ≤ R / 4 := by
    have := mul_le_mul_of_nonneg_right hθ4q hR0.le
    linarith
  have hxdef' : x = R / (L : ℚ) ^ 10 := by rw [hxdef, hRdef, cut1]
  have hx0 : 0 < x := by
    have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
    have : (0 : ℚ) < L := by exact_mod_cast (show 0 < L by omega)
    rw [hxdef']
    exact div_pos hR0 (pow_pos this _)
  have hxR : x ≤ R / 2 := by
    have hL2 : (2 : ℚ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
    have h10 : (2 : ℚ) ≤ (L : ℚ) ^ 10 := hL2.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [hxdef']
    exact div_le_div_of_nonneg_left hR0.le two_pos h10
  have hxy : x < y := by linarith
  have hyR : y < R := by linarith
  have hylen : (y : ℝ) - x = r := by
    rw [hydef]
    push_cast
    ring
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr0
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR0
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  have hρlo : (θ : ℝ) / 2 ≤ (r : ℝ) / R := by
    have : (((θ / 2 : ℚ)) : ℝ) ≤ ((r / R : ℚ) : ℝ) := Rat.cast_le.2 (by
      rw [hrdef, hRdef]
      exact hlo)
    push_cast at this
    exact this
  have hρhi : (r : ℝ) / R ≤ θ := by
    have : (((r / R : ℚ)) : ℝ) ≤ (θ : ℝ) := Rat.cast_le.2 (by
      rw [hrdef, hRdef]
      exact hhi)
    push_cast at this
    exact this
  -- the units
  obtain ⟨hqr, hDr, hDr'⟩ := SuccessPiece_units hU hrr hRr ht ht1 hρlo hρhi
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = q R := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = Dq q R := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = (r : ℝ) * q r := ⟨_, rfl⟩
  have hDval : D = (R : ℝ) * Q := by rw [hDdef, hQdef, Dq]
  rw [← hQdef] at hqr hDr hDr'
  rw [← hDval, ← hEdef] at hDr hDr'
  have hQ0 : 0 < Q := by
    rw [hQdef]
    exact hU.family.q_pos _ hRr
  have hqr0 : 0 < q r := hU.family.q_pos _ hrr
  have hD0 : 0 < D := by
    rw [hDval]
    exact mul_pos hRr hQ0
  have hE0 : 0 < E := by
    rw [hEdef]
    exact mul_pos hrr hqr0
  have hw0 : 0 < (θ : ℝ) ^ (31 / 20 : ℝ) := Real.rpow_pos_of_pos ht _
  have hz0 : 0 < (θ : ℝ) ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos ht _
  have hDE : D / E ≤ 4 / (θ : ℝ) ^ (31 / 20 : ℝ) := by
    rw [div_le_div_iff₀ hE0 hw0]
    linarith
  have hED : E ≤ D := by
    have : (θ : ℝ) ^ (29 / 20 : ℝ) ≤ 1 := Real.rpow_le_one ht.le ht1 (by norm_num)
    exact hDr.trans (mul_le_of_le_one_left hD0.le this)
  -- the reference line
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = s - (x : ℝ) * h := ⟨_, rfl⟩
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = s - (y : ℝ) * h := ⟨_, rfl⟩
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℝ, ζ = zeta L W M := ⟨_, rfl⟩
  -- the law of the middle map is the law of the map of length `r`
  obtain ⟨hdm, hdev⟩ := hData Ω P F G hM x y hxy
  obtain ⟨ν, hνdef⟩ : ∃ ν : Measure MapData, ν = mapLaw P F G r := ⟨_, rfl⟩
  have hν : P.map (dataOf F G x y) = ν := by
    have h1 := hM.law 0 r x hr0
    rw [zero_add, add_comm r x, ← hydef] at h1
    rw [hνdef]
    exact h1
  have hνP : IsProbabilityMeasure ν := by
    rw [← hν]
    exact (Measure.isProbabilityMeasure_map_iff hdm.aemeasurable).2 inferInstance
  have hνS : ∀ S : Set MapData, MeasurableSet S →
      ν.real S = P.real (dataOf F G x y ⁻¹' S) := fun S hS => by
    rw [← hν, map_measureReal_apply hdm hS]
  -- the tail bound on the middle piece
  have htail : ∀ τ : ℝ, 1 ≤ τ → P.real {ω | ∃ a c : ℝ, CT * q r *
      (τ + Real.log (2 + (|a - α| + |c - γ|) / E)) < bigger (resid F G x y a c ω)}
        ≤ CT * Real.exp (-τ) := by
    intro τ hτ
    have h1 := hT x y hxy α γ τ hτ
    rw [hylen, ← hEdef] at h1
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCT.le (Real.exp_pos _).le) h1
  have hsum : ∀ (ω : Ω) (a c : ℝ) (τ : ℝ),
      ¬ CT * q r * (τ + Real.log (2 + (|a - α| + |c - γ|) / E)) < bigger (resid F G x y a c ω) →
      |(resid F G x y a c ω).1| + |(resid F G x y a c ω).2|
        ≤ 2 * CT * q r * (τ + Real.log (2 + (|a - α| + |c - γ|) / E)) := by
    intro ω a c τ hn
    rw [not_lt] at hn
    have h1 := (le_max_left _ _).trans hn
    have h2 := (le_max_right _ _).trans hn
    linarith
  -- the crude bound
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ → ℝ, β = fun S => C₇ * (θ : ℝ) ^ (9 / 20 : ℝ) *
      (k + Real.log (2 + S / (θ : ℝ) ^ (31 / 20 : ℝ))) := ⟨_, rfl⟩
  obtain ⟨Sc, hScdef⟩ : ∃ S : Set MapData, S = SuccessPiece_box r
      (fun a c => Q * β ((|(a : ℝ) - α| + |(c : ℝ) - γ|) / D)) (fun _ _ => True) := ⟨_, rfl⟩
  have hScm : MeasurableSet Sc := by
    rw [hScdef]
    exact SuccessPiece_box_meas _ _ _
  have hcrude : ν.real Scᶜ ≤ p₀ ^ k / 10 := by
    have hτ1 : 1 ≤ A₁ * k := by nlinarith
    have h1 : CT * Real.exp (-(A₁ * k)) ≤ p₀ ^ k / 10 := by
      rw [hA₁]
      exact SuccessPiece_exp hCT hp₀ (by norm_num) hk1
    rw [hScdef]
    refine (SuccessPiece_fail hylen hdm hν _ _ (fun a c ω => CT * q r *
      (A₁ * k + Real.log (2 + (|a - α| + |c - γ|) / E)) < bigger (resid F G x y a c ω))
      ?_).trans ((htail _ hτ1).trans h1)
    intro ω a c _ hno
    refine (hsum ω a c _ hno).trans ?_
    rw [hβdef]
    exact SuccessPiece_crude hCT hqr0.le hQ0 hz0 hw0 hD0 hE0 (by positivity) hA₁1 hk1r hqr hDE
      (by rw [hC₇]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  -- the small box
  have hsmall : 9 / 10 ≤ ν.real (SuccessPiece_box r (fun _ _ => C₇ * Q)
      (fun a c => |(a : ℝ) - α| ≤ 2 * D ∧ |(c : ℝ) - γ| ≤ 2 * D)) := by
    have h0 : CT * Real.exp (-t₀) ≤ 1 / 10 := by
      have h1 := SuccessPiece_exp (p := 1) (M := 10) (k := 1) hCT one_pos (by norm_num) le_rfl
      rw [Real.log_one, neg_zero, zero_add, Nat.cast_one, mul_one, one_pow, ← ht₀] at h1
      exact h1
    have hc : ν.real (SuccessPiece_box r (fun _ _ => C₇ * Q)
        (fun a c => |(a : ℝ) - α| ≤ 2 * D ∧ |(c : ℝ) - γ| ≤ 2 * D))ᶜ ≤ 1 / 10 := by
      refine (SuccessPiece_fail hylen hdm hν _ _ (fun a c ω => CT * q r *
        (t₀ + Real.log (2 + (|a - α| + |c - γ|) / E)) < bigger (resid F G x y a c ω))
        ?_).trans ((htail t₀ ht₀1).trans h0)
      intro ω a c hbox hno
      refine (hsum ω a c t₀ hno).trans ?_
      exact SuccessPiece_small hCT hQ0 hD0 hE0 (by positivity) (by linarith [hbox.1, hbox.2])
        (by linarith) ht ht1 hqr hDE
        (by rw [hC₇]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have := probReal_compl_eq_one_sub (μ := ν) (SuccessPiece_box_meas r (fun _ _ => C₇ * Q)
      (fun a c => |(a : ℝ) - α| ≤ 2 * D ∧ |(c : ℝ) - γ| ≤ 2 * D))
    linarith
  -- the pulse at the point `ζ`
  have hlarge : p₀ ^ k ≤ ν.real (SuccessPiece_large r (α + ζ * D) (γ + ζ * D) (2 * M * Q)) := by
    have hq0 : 0 < q l := hU.family.q_pos _ hlr
    have huv0 : 0 < u * q l + v * q l := by
      have := mul_pos (lt_of_lt_of_le hη huv) hq0
      linarith
    have hP := hHigh Ω P F G q κ hU.family.toRowPaths l _ _ p₀ hl huv0 hp₀ hPulse k hk1
      x (α + ζ * D) (γ + ζ * D)
    rw [← hrdef, ← hydef] at hP
    have hlR : (l : ℝ) ≤ R := by
      have h1 : l ≤ r := by
        rw [hrdef]
        exact le_mul_of_one_le_left hl.le (by exact_mod_cast hk1)
      exact_mod_cast h1.trans (hr4.trans (by linarith))
    have hlθ : (θ : ℝ) / (2 * k) ≤ (l : ℝ) / R := by
      have e : (r : ℝ) / R = k * ((l : ℝ) / R) := by
        rw [hrdef]
        push_cast
        ring
      rw [e] at hρlo
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hql : (θ / (2 * k) : ℝ) ^ (11 / 20 : ℝ) * Q ≤ q l := by
      rw [← le_div_iff₀ hQ0, hQdef]
      exact (Real.rpow_le_rpow (by positivity) hlθ (by norm_num)).trans
        (hU.ratio l R hlr hlR).1
    have hu : -Cs ≤ u := by
      have := neg_abs_le u
      have := abs_nonneg v
      linarith
    have hv : -Cs ≤ v := by
      have := neg_abs_le v
      have := abs_nonneg u
      linarith
    rw [hνS _ (SuccessPiece_large_meas _ _ _ _)]
    have h2 := ENNReal.toReal_mono (measure_ne_top P _) hP
    rw [ENNReal.toReal_ofReal (pow_nonneg hp₀.le _)] at h2
    refine h2.trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_))
    filter_upwards [hdev] with ω hω hpulse
    have e : residD r (dataOf F G x y ω) (α + ζ * D) (γ + ζ * D)
        = resid F G x y (α + ζ * D) (γ + ζ * D) ω := by
      simp only [residD, resid, hω, hylen]
    change 2 * M * Q ≤ _ ∧ 2 * M * Q ≤ _
    rw [e]
    exact ⟨(SuccessPiece_level ht hη hM0 hQ0 hq0 hθM hkge hk1r hkbig hql huv hu).trans hpulse.1,
      (SuccessPiece_level ht hη hM0 hQ0 hq0 hθM hkge hk1r hkbig hql huv hv).trans hpulse.2⟩
  -- the coupling with two independent copies
  have hver : ν.real SuccessPiece_versionᶜ = 0 := by
    have h1 : ∀ᵐ d ∂ν, d ∈ SuccessPiece_version := by
      rw [← hν]
      refine (ae_map_iff hdm.aemeasurable SuccessPiece_version_meas).2 ?_
      filter_upwards [hdev] with ω hω a c
      exact hω a c
    have h2 : ν SuccessPiece_versionᶜ = 0 := ae_iff.1 h1
    rw [measureReal_def, h2, ENNReal.toReal_zero]
  have ht' : 1 ≤ A₂ * k := by nlinarith
  have hDE1 : 1 ≤ D / E := (one_le_div hE0).2 hED
  have hζW : C₀ * (4 * A₂ + 3) + 1 ≤ |ζ| := by
    have h1 : 0 ≤ ((L : ℝ) ^ 10)⁻¹ * M := mul_nonneg (by positivity) hM0.le
    have h2 : -ζ ≤ |ζ| := neg_le_abs ζ
    have e : -ζ = W + ((L : ℝ) ^ 10)⁻¹ * M := by
      rw [hζdef, zeta]
      ring
    linarith
  have hζD : C₀ * (2 * (D / E) + A₂ * k) * E + C₀ * (1 + A₂ * k) * E < |ζ| * D :=
    SuccessPiece_apart hC₀ (by linarith) (by linarith) hD0 hE0 hED ht ht1 hkle hDr hζW
  have herr : C₁ * ∑ i : Fin 2, Real.exp (-![A₂ * k, A₂ * k] i) ≤ p₀ ^ k / 10 := by
    have e : C₁ * ∑ i : Fin 2, Real.exp (-![A₂ * k, A₂ * k] i)
        = 2 * C₁ * Real.exp (-(A₂ * k)) := by
      rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    rw [e, hA₂]
    exact SuccessPiece_exp (by linarith) hp₀ (by norm_num) hk1
  have hcoup := hsep r hr0 2 ![α, α + ζ * D] ![γ, γ + ζ * D] ![2 * (D / E), 1]
    ![A₂ * k, A₂ * k]
    (fun i => by
      fin_cases i
      · change 1 ≤ 2 * (D / E)
        linarith
      · exact le_refl (1 : ℝ))
    (fun i => by
      fin_cases i <;> exact ht')
    (fun i i' hii lam _ => by
      have h01 : (1 - lam) * (α - (α + ζ * D)) + lam * (γ - (γ + ζ * D)) = -(ζ * D) := by
        ring
      have h10 : (1 - lam) * (α + ζ * D - α) + lam * (γ + ζ * D - γ) = ζ * D := by
        ring
      have habs : |ζ * D| = |ζ| * D := by rw [abs_mul, abs_of_pos hD0]
      rw [← hEdef]
      fin_cases i <;> fin_cases i'
      · exact absurd rfl hii
      · change C₀ * (2 * (D / E) + A₂ * k) * E + C₀ * (1 + A₂ * k) * E
          < |(1 - lam) * (α - (α + ζ * D)) + lam * (γ - (γ + ζ * D))|
        rw [h01, abs_neg, habs]
        exact hζD
      · change C₀ * (1 + A₂ * k) * E + C₀ * (2 * (D / E) + A₂ * k) * E
          < |(1 - lam) * (α + ζ * D - α) + lam * (γ + ζ * D - γ)|
        rw [h10, habs, add_comm]
        exact hζD
      · exact absurd rfl hii)
  rw [← hνdef, ← hEdef] at hcoup
  have hmid := SuccessPiece_couple (ν := ν) r hE0 hED hC₁ (pow_nonneg hp₀.le k) hScm hver
    hsmall hlarge hcrude herr hcoup
  -- the third piece, and its independence from the second
  obtain ⟨hdm3, -⟩ := hData Ω P F G hM y R hyR
  obtain ⟨α₃, hα₃⟩ : ∃ α₃ : ℝ, α₃ = s - (y : ℝ) * h := ⟨_, rfl⟩
  obtain ⟨γ₃, hγ₃⟩ : ∃ γ₃ : ℝ, γ₃ = s - (R : ℝ) * h := ⟨_, rfl⟩
  obtain ⟨So, hSodef⟩ : ∃ S : Set MapData, S = SuccessPiece_box ((R : ℝ) - y)
      (fun a c => Q * (C₆ * Lam ((|(a : ℝ) - α₃| + |(c : ℝ) - γ₃|) / D))) (fun _ _ => True) :=
    ⟨_, rfl⟩
  have hSom : MeasurableSet So := by
    rw [hSodef]
    exact SuccessPiece_box_meas _ _ _
  have hres3 : ∀ (ω : Ω) (a c : ℚ),
      SuccessPiece_res ((R : ℝ) - y) (dataOf F G y R ω) a c = resid F G y R a c ω := by
    intro ω a c
    simp only [SuccessPiece_res, resid, dataOf]
  have hthird : 9 / 10 ≤ P.real (dataOf F G y R ⁻¹' So) := by
    have h1 := hL₃ L ((le_max_left _ _).trans hL) j hj r h s hr0 (by rwa [← hRdef])
    have h2 : {ω | Third F G q C₆ L j r h s ω} ⊆ dataOf F G y R ⁻¹' So := by
      intro ω hω
      have h3 : Outer F G (Dq q (dyad j)) (q (dyad j)) h s C₆ (cut1 L j + r) (dyad j) ω := hω
      rw [← hRdef, ← hxdef, ← hydef, ← hQdef, ← hDdef] at h3
      have h4 : ∀ u v : ℝ, |(resid F G y R (α₃ + u * D) (γ₃ + v * D) ω).1 / Q|
          + |(resid F G y R (α₃ + u * D) (γ₃ + v * D) ω).2 / Q| ≤ C₆ * Lam (|u| + |v|) := by
        intro u v
        rw [hα₃, hγ₃]
        exact h3 u v
      rw [Set.mem_preimage, hSodef]
      intro a c _
      rw [hres3]
      exact SuccessPiece_read α₃ γ₃ hD0 hQ0 (fun S => C₆ * Lam S) h4 a c
    have h4 := ENNReal.toReal_mono (measure_ne_top P _) (h1.trans (measure_mono h2))
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h4
  -- the two pieces together
  obtain ⟨Sm, hSm⟩ : ∃ S : Set MapData, S = SuccessPiece_box r (fun _ _ => C₇ * Q)
      (fun a c => |(a : ℝ) - α| ≤ 2 * D ∧ |(c : ℝ) - γ| ≤ 2 * D)
        ∩ SuccessPiece_large r (α + ζ * D) (γ + ζ * D) (2 * M * Q) ∩ Sc := ⟨_, rfl⟩
  rw [← hSm] at hmid
  have hSmm : MeasurableSet Sm := by
    rw [hSm]
    exact ((SuccessPiece_box_meas _ _ _).inter (SuccessPiece_large_meas _ _ _ _)).inter hScm
  have hboth : p₀ ^ k / 3 ≤ P.real (dataOf F G x y ⁻¹' Sm ∩ dataOf F G y R ⁻¹' So) := by
    rw [SuccessPiece_indep hM hxy hyR hSmm hSom, ← hνS _ hSmm]
    have h1 := mul_le_mul hmid hthird (by norm_num) measureReal_nonneg
    have h2 : 0 ≤ p₀ ^ k := pow_nonneg hp₀.le _
    linarith
  refine (ENNReal.ofReal_le_ofReal hboth).trans ?_
  rw [ofReal_measureReal]
  refine measure_mono_ae ?_
  filter_upwards [hdev, SuccessPiece_below hM x y hxy, SuccessPiece_below hM y R hyR]
    with ω hev hb2 hb3 hω
  obtain ⟨hmem, hout⟩ := hω
  rw [Set.mem_preimage, hSm] at hmem
  obtain ⟨⟨hs, hlg⟩, hcr⟩ := hmem
  rw [hScdef] at hcr
  rw [Set.mem_preimage, hSodef] at hout
  have hres : ∀ a c : ℚ,
      SuccessPiece_res r (dataOf F G x y ω) a c = resid F G x y a c ω := by
    intro a c
    simp only [SuccessPiece_res, resid, dataOf, hylen]
  have hcrude' : Crude F G D Q h s C₇ θ k x y ω := by
    intro e f
    have hβc : Continuous fun w : ℝ × ℝ => β ((|w.1 - α| + |w.2 - γ|) / D) := by
      rw [hβdef]
      refine continuous_const.mul (continuous_const.add (Continuous.log (by fun_prop) ?_))
      intro w
      have h1 : 0 ≤ (|w.1 - α| + |w.2 - γ|) / D / (θ : ℝ) ^ (31 / 20 : ℝ) :=
        div_nonneg (div_nonneg (by positivity) hD0.le) hw0.le
      linarith
    have h1 := SuccessPiece_all hb2 α γ hD0 hQ0 β hβc (fun a c => by
      have h2 := hcr a c trivial
      rwa [hres] at h2) e f
    rw [hαdef, hγdef, hβdef] at h1
    exact h1
  have hsmall' : Small F G D Q h s C₇ x y ω := by
    intro e f he hf
    have h1 := SuccessPiece_unit hb2 α γ (C := C₇) hD0 hQ0 (fun a c hac => by
      have h2 := hs a c hac
      rwa [hres] at h2) e f he hf
    rw [hαdef, hγdef] at h1
    exact h1
  have hlarge' : Large F G D Q h s M ζ x y ω := by
    have e1 : residD r (dataOf F G x y ω) (α + ζ * D) (γ + ζ * D)
        = resid F G x y (α + ζ * D) (γ + ζ * D) ω := by
      simp only [residD, resid, hev, hylen]
    have h1 : 2 * M * Q ≤ (resid F G x y (α + ζ * D) (γ + ζ * D) ω).1 ∧
        2 * M * Q ≤ (resid F G x y (α + ζ * D) (γ + ζ * D) ω).2 := by
      rw [← e1]
      exact hlg
    rw [hαdef, hγdef] at h1
    exact ⟨(le_div_iff₀ hQ0).2 h1.1, (le_div_iff₀ hQ0).2 h1.2⟩
  have hout' : Outer F G D Q h s C₆ y R ω := by
    intro e f
    have hβc : Continuous fun w : ℝ × ℝ => C₆ * Lam ((|w.1 - α₃| + |w.2 - γ₃|) / D) := by
      unfold Lam
      refine continuous_const.mul (continuous_const.add (Continuous.log (by fun_prop) ?_))
      intro w
      positivity
    have h1 := SuccessPiece_all hb3 α₃ γ₃ hD0 hQ0 (fun S => C₆ * Lam S) hβc (fun a c => by
      have h2 := hout a c trivial
      rwa [hres3] at h2) e f
    rw [hα₃, hγ₃] at h1
    exact h1
  change Success F G q C₆ C₇ W M θ L j (k * l) h s ω
  unfold Success Third
  rw [← hrdef, ← hRdef, ← hxdef, ← hydef, ← hQdef, ← hDdef, ← hk, ← hζdef]
  exact ⟨hcrude', hsmall', hlarge', hout'⟩

end ArwHyper.RunningMaxima
