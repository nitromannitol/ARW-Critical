/-
The Laplacian of the cut field `Q₀` inside, outside and at the circle, and the closeness of its gradient to
that of the Taylor polynomial on the square about a centre.

Inside the disk `Q₀` is the radial solution minus `n` times the error of the asymptotic of the potential kernel.
The radial solution differs from its Taylor polynomial by `-(r²/2)` times the third order remainder of
`log |1 + u|`.
-/
import FinalRotors.H2
import AlignedRotor.KernelValue
import AlignedRotor.Harmonic

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

namespace H2Radial

theorem zdNorm_eq (w : Z2) : zdNorm w = ‖toC w‖ := by
  have hw : toC w = ((w 0 : ℝ) : ℂ) + ((w 1 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [toC]
  unfold zdNorm
  rw [Fin.sum_univ_two, hw, Complex.norm_add_mul_I]

theorem norm_step (d : Fin 4) : ‖toC (step d)‖ = 1 := by
  fin_cases d <;> simp [toC, step, Complex.norm_def, Complex.normSq_apply]

theorem norm_unit (i : Fin 2) : ‖toC (unitStep i)‖ = 1 := by
  fin_cases i <;> simp [toC, unitStep, Complex.norm_def, Complex.normSq_apply]

theorem near (x y : Z2) (hy : ‖toC y‖ = 1) : zdNorm x - 1 ≤ zdNorm (x + y) ∧ zdNorm (x + y) ≤ zdNorm x + 1 := by
  rw [zdNorm_eq, zdNorm_eq, toC_add]
  have h := abs_norm_sub_norm_le (toC x + toC y) (toC x)
  rw [add_sub_cancel_left, hy, abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- The smooth expression that `Q₀` is inside the disk. -/
noncomputable def F (n : ℕ) (r κ : ℝ) (x : Z2) : ℝ :=
  (zdNorm x ^ 2 - r ^ 2) / 4 - n * (potentialKernel 2 x - κ - Real.log r / (2 * Real.pi))

theorem Q_in {n : ℕ} {r κ : ℝ} {x : Z2} (h : zdNorm x ≤ r) : Qcut n r κ x = F n r κ x := if_pos h

theorem Q_out {n : ℕ} {r κ : ℝ} {x : Z2} (h : r < zdNorm x) : Qcut n r κ x = 0 := if_neg (not_le.2 h)

theorem lap_sq (x : Z2) : lap (fun w => zdNorm w ^ 2) x = 4 := by
  have e : ∀ w : Z2, zdNorm w ^ 2 = (w 0 : ℝ) ^ 2 + (w 1 : ℝ) ^ 2 := fun w => by
    rw [zdNorm_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [toC]
    ring
  unfold lap
  simp only [e, Fin.sum_univ_four, step, Pi.add_apply]
  simp
  ring

theorem lap_F (n : ℕ) (r κ : ℝ) (x : Z2) : lap (F n r κ) x = 1 - if x = 0 then (n : ℝ) else 0 := by
  have h : lap (F n r κ) x = lap (fun w => zdNorm w ^ 2) x / 4 - n * lap (potentialKernel 2) x := by
    unfold lap F
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [h, lap_sq, Harmonic.lap_kernel]
  split_ifs <;> ring

theorem F_eq {n : ℕ} {r : ℝ} (κ : ℝ) (hn : (n : ℝ) = Real.pi * r ^ 2) (hr : 0 < r) {w : Z2} (hw : 0 < zdNorm w) :
    F n r κ w = radial r (toC w)
      - n * (potentialKernel 2 w - (1 / (2 * Real.pi) * Real.log (zdNorm w) + κ)) := by
  unfold F radial
  rw [← zdNorm_eq, Real.log_div hr.ne' hw.ne', hn]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- The radial solution is quadratically small near the circle. -/
theorem abs_radial_le {r : ℝ} {z : ℂ} (h1 : r / 2 ≤ ‖z‖) (hr : 0 < r) :
    |radial r z| ≤ 5 / 4 * (r - ‖z‖) ^ 2 := by
  unfold radial
  set s := ‖z‖ with hs
  have hs0 : 0 < s := by linarith
  have hlog : Real.log (r / s) ≤ r / s - 1 := Real.log_le_sub_one_of_pos (div_pos hr hs0)
  have hlog' : 1 - s / r ≤ Real.log (r / s) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hr hs0)
    rwa [inv_div] at h
  have hr2 : 0 ≤ r ^ 2 / 2 := by positivity
  have up := mul_le_mul_of_nonneg_left hlog hr2
  have low := mul_le_mul_of_nonneg_left hlog' hr2
  have e1 : r ^ 2 / 2 * (1 - s / r) = r * (r - s) / 2 := by field_simp
  have e2 : r ^ 2 / 2 * (r / s - 1) = r * (r - s) / 2 + r * (r - s) ^ 2 / (2 * s) := by
    field_simp
    ring
  have e3 : r * (r - s) ^ 2 / (2 * s) ≤ (r - s) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show r ≤ 2 * s by linarith) (sq_nonneg (r - s))
    linarith
  rw [e1] at low
  rw [e2] at up
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (r - s)]

/-- The third order remainder of the logarithm is Lipschitz with constant `2 M²` on the disk of radius `M`. -/
theorem log_rem {M : ℝ} (hM : M ≤ 1 / 2) {u v : ℂ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖(Complex.log (1 + v) - v + v ^ 2 / 2) - (Complex.log (1 + u) - u + u ^ 2 / 2)‖ ≤ 2 * M ^ 2 * ‖v - u‖ := by
  have hb : ∀ w : ℂ, ‖w‖ ≤ M → 1 / 2 ≤ ‖1 + w‖ ∧ 1 + w ∈ slitPlane := fun w hw => by
    have h1 := norm_sub_norm_le (1 : ℂ) (-w)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h1
    have h2 := (abs_le.1 (Complex.abs_re_le_norm w)).1
    refine ⟨by linarith, Or.inl ?_⟩
    rw [Complex.add_re, Complex.one_re]
    linarith
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
    (f := fun w => Complex.log (1 + w) - w + w ^ 2 / 2) (f' := fun w => w ^ 2 / (1 + w))
    (s := Metric.closedBall 0 M) (fun w hw => ?_) (fun w hw => ?_) (convex_closedBall 0 M)
    (by simpa using hu) (by simpa using hv)
  · rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hne : 1 + w ≠ 0 := slitPlane_ne_zero (hb w hw).2
    have h1 := (Complex.hasDerivAt_log (hb w hw).2).comp w ((hasDerivAt_id w).const_add 1)
    have h2 := (h1.sub (hasDerivAt_id w)).add ((hasDerivAt_pow 2 w).div_const 2)
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    field_simp
    push_cast
    ring
  · rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [norm_div, norm_pow, div_le_iff₀ (by linarith [(hb w hw).1])]
    have h1 := pow_le_pow_left₀ (norm_nonneg w) hw 2
    have h2 := mul_le_mul_of_nonneg_left (hb w hw).1 (show 0 ≤ 2 * M ^ 2 by positivity)
    linarith

/-- The radial solution minus its Taylor polynomial at `r z` is `-(r²/2)` times the remainder of `log |1 + u|`,
`u = (x - r z) / (r z)`. -/
theorem radial_sub_P0 {r : ℝ} {z : ℂ} (hr : 0 < r) (hz : z ≠ 0) {w : Z2} {u : ℂ} (hu : toC w - r * z = r * z * u)
    (h1 : 1 + u ≠ 0) :
    radial r (toC w) - P0 r z w = -(r ^ 2 / 2) * (Complex.log (1 + u) - u + u ^ 2 / 2).re := by
  have hrz : (r : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') hz
  have hw : toC w = r * z * (1 + u) := by linear_combination hu
  have hn0 : ‖(r : ℂ) * z‖ ≠ 0 := norm_ne_zero_iff.2 hrz
  have hn1 : ‖1 + u‖ ≠ 0 := norm_ne_zero_iff.2 h1
  have hlog : Real.log (r / ‖toC w‖) = Real.log (r / ‖(r : ℂ) * z‖) - Real.log ‖1 + u‖ := by
    rw [hw, norm_mul, Real.log_div hr.ne' (mul_ne_zero hn0 hn1), Real.log_mul hn0 hn1, Real.log_div hr.ne' hn0]
    ring
  have hsq : ‖toC w‖ ^ 2 = ‖(r : ℂ) * z‖ ^ 2 + 2 * ((starRingEnd ℂ) (r * z) * (r * z * u)).re
      + ‖(r : ℂ) * z * u‖ ^ 2 := by
    rw [show toC w = r * z + r * z * u by rw [hw]; ring]
    simp only [Complex.sq_norm, Complex.normSq_add]
    rw [show (r : ℂ) * z * (starRingEnd ℂ) (r * z * u)
      = (starRingEnd ℂ) ((starRingEnd ℂ) (r * z) * (r * z * u)) by simp [map_mul], Complex.conj_re]
    ring
  have hzz : (starRingEnd ℂ) z / (‖z‖ ^ 2 : ℝ) = z⁻¹ := by
    rw [Complex.sq_norm, Complex.inv_def, div_eq_mul_inv, Complex.ofReal_inv]
  have hc : (starRingEnd ℂ) (r * (z - z / (‖z‖ ^ 2 : ℝ)) / 2) = (starRingEnd ℂ) (r * z) / 2 - r * z⁻¹ / 2 := by
    rw [← hzz]
    simp only [map_div₀, map_mul, map_sub, Complex.conj_ofReal, map_ofNat]
    ring
  have e1 : ((starRingEnd ℂ) (r * (z - z / (‖z‖ ^ 2 : ℝ)) / 2) * (r * z * u)).re
      = ((starRingEnd ℂ) (r * z) * (r * z * u)).re / 2 - r ^ 2 / 2 * u.re := by
    have e : (starRingEnd ℂ) (r * (z - z / (‖z‖ ^ 2 : ℝ)) / 2) * (r * z * u)
        = (starRingEnd ℂ) (r * z) * (r * z * u) / 2 - ((r ^ 2 / 2 : ℝ) : ℂ) * u := by
      rw [hc]
      push_cast
      field_simp
    rw [e, Complex.sub_re, Complex.re_ofReal_mul, Complex.div_ofNat_re]
  have e2 : ((r * z * u) ^ 2 / z ^ 2).re = r ^ 2 * (u ^ 2).re := by
    have e : (r * z * u) ^ 2 / z ^ 2 = ((r ^ 2 : ℝ) : ℂ) * u ^ 2 := by
      push_cast
      field_simp
    rw [e, Complex.re_ofReal_mul]
  unfold radial P0 radial
  rw [hu, hlog, hsq, e1, e2, Complex.add_re, Complex.sub_re, Complex.log_re, Complex.div_ofNat_re]
  ring

theorem S0_sq_le {r : ℝ} (hr : 0 < r) : S0 r ^ 2 ≤ r ^ ((1 : ℝ) / 10) := by
  have hy : 0 < r ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hr _
  have h0 : 0 ≤ S0 r := by
    unfold S0
    positivity
  have h1 : S0 r ≤ r ^ ((1 : ℝ) / 20) := by
    have h : (2 : ℝ) ^ ⌊Real.logb 2 (r ^ ((1 : ℝ) / 20))⌋ ≤ (2 : ℝ) ^ Real.logb 2 (r ^ ((1 : ℝ) / 20)) := by
      rw [← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _)
    rwa [Real.rpow_logb (by norm_num) (by norm_num) hy] at h
  refine (pow_le_pow_left₀ h0 h1 2).trans (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  norm_num

/-- The sizes at a large radius: `y = r^{1/10}`, `c = cutInv r`. -/
theorem sizes {r : ℝ} (hr : 10000 ≤ r) :
    1 ≤ r ^ ((1 : ℝ) / 10) ∧ 100 * r ^ ((1 : ℝ) / 10) ≤ r * cutInv r ∧
      (r ^ ((1 : ℝ) / 10)) ^ 2 ≤ r * cutInv r ∧ 0 < cutInv r ∧ cutInv r ≤ 1 := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hy1 : 1 ≤ r ^ ((1 : ℝ) / 10) := Real.one_le_rpow hr1 (by norm_num)
  have hrc : r ^ ((1 : ℝ) / 10) * r ^ ((1 : ℝ) / 2) ≤ r * cutInv r := by
    have e : r * cutInv r = r ^ (1 - (1 : ℝ) / 10 ^ 6) := by
      unfold cutInv
      rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_one]
    rw [e, ← Real.rpow_add hr0]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have h100 : 100 ≤ r ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hr0.le]
    linarith
  have hyh : r ^ ((1 : ℝ) / 10) ≤ r ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hy0 : 0 ≤ r ^ ((1 : ℝ) / 10) := by linarith
  refine ⟨hy1, ?_, ?_, Real.rpow_pos_of_pos hr0 _, Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)⟩
  · calc 100 * r ^ ((1 : ℝ) / 10) = r ^ ((1 : ℝ) / 10) * 100 := mul_comm _ _
      _ ≤ r ^ ((1 : ℝ) / 10) * r ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left h100 hy0
      _ ≤ r * cutInv r := hrc
  · rw [pow_two]
    exact (mul_le_mul_of_nonneg_left hyh hy0).trans hrc

theorem box_dist {c : ℂ} {L : ℝ} {x : Z2} (h : x ∈ boxAt c L) : ‖toC x - c‖ ≤ L := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have a : |(toC x - c).re| ≤ L / 2 := by
    rw [Complex.sub_re, abs_le]
    change -(L / 2) ≤ (x 0 : ℝ) - c.re ∧ (x 0 : ℝ) - c.re ≤ L / 2
    constructor <;> linarith
  have b : |(toC x - c).im| ≤ L / 2 := by
    rw [Complex.sub_im, abs_le]
    change -(L / 2) ≤ (x 1 : ℝ) - c.im ∧ (x 1 : ℝ) - c.im ≤ L / 2
    constructor <;> linarith
  linarith

end H2Radial

open H2Radial in
theorem radialFacts_holds : radialFacts := by
  obtain ⟨κ, CK, hK⟩ := kernelAsymptotics_holds
  set C' : ℝ := max CK 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hπ : 0 < Real.pi := Real.pi_pos
  set B : ℝ := 5 + 4 * Real.pi * C' with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨κ, max (8 * B) (441 + 8 * Real.pi * C'), 10000, fun n r hr hrr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hn : (n : ℝ) = Real.pi * r ^ 2 := by
    rw [hr, Real.sq_sqrt (by positivity)]
    field_simp
  -- the error term of the kernel, away from the origin
  have herr : ∀ (w : Z2) (a : ℝ), 0 < a → a ≤ zdNorm w →
      |(n : ℝ) * (potentialKernel 2 w - (1 / (2 * Real.pi) * Real.log (zdNorm w) + κ))|
        ≤ Real.pi * r ^ 2 * (C' / a ^ 2) := by
    intro w a ha haw
    have hw : w ≠ 0 := by
      rintro rfl
      have : zdNorm (0 : Z2) = 0 := by simp [zdNorm]
      linarith
    rw [abs_mul, Nat.abs_cast, hn]
    refine mul_le_mul_of_nonneg_left ((hK w hw).trans ?_) (by positivity)
    exact div_le_div₀ hC'0 (le_max_left _ _) (pow_pos ha 2) (pow_le_pow_left₀ ha.le haw 2)
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx1 hx2 => ?_, fun z hz x hx i => ?_⟩
  · rw [← lap_F n r κ x]
    unfold lap
    refine Finset.sum_congr rfl fun d _ => ?_
    have h := (near x (step d) (norm_step d)).2
    rw [Q_in (by linarith), Q_in (by linarith)]
  · unfold lap
    refine Finset.sum_eq_zero fun d _ => ?_
    have h := (near x (step d) (norm_step d)).1
    rw [Q_out (by linarith), Q_out (by linarith), sub_zero]
  · have hQ : ∀ w : Z2, r - 2 ≤ zdNorm w → |Qcut n r κ w| ≤ B := by
      intro w hw
      rcases le_or_gt (zdNorm w) r with h | h
      · have hw0 : 0 < zdNorm w := by linarith
        rw [Q_in h, F_eq κ hn hr0 hw0]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · have h' := abs_radial_le (r := r) (z := toC w) (by rw [← zdNorm_eq]; linarith)
            hr0
          rw [← zdNorm_eq] at h'
          have hd : (r - zdNorm w) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          linarith
        · refine (herr w (r / 2) (by linarith) (by linarith)).trans (le_of_eq ?_)
          field_simp
          ring
      · rw [Q_out h, abs_zero]
        exact hB0
    refine le_trans ?_ (le_max_left _ _)
    unfold lap
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h : ∀ d ∈ (Finset.univ : Finset (Fin 4)), |Qcut n r κ (x + step d) - Qcut n r κ x| ≤ 2 * B := by
      intro d _
      have h1 := (near x (step d) (norm_step d)).1
      refine (abs_sub _ _).trans ?_
      linarith [hQ x (by linarith), hQ (x + step d) (by linarith)]
    refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · obtain ⟨hy1, hyc, hy2, hc0, hc1⟩ := sizes hrr
    set y : ℝ := r ^ ((1 : ℝ) / 10) with hy
    set c : ℝ := cutInv r with hc
    have hS : S0 r ^ 2 ≤ y := S0_sq_le hr0
    obtain ⟨hz1, hz2⟩ := hz
    rw [← hc] at hz1 hz2
    have hzn : 0 < ‖z‖ := lt_of_lt_of_le hc0 hz1
    have hz0 : z ≠ 0 := norm_pos_iff.1 hzn
    have hrz : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hdist : ‖toC x - r * z‖ ≤ 20 * y := (box_dist hx).trans (by linarith)
    have hlow : r * c ≤ r * ‖z‖ := mul_le_mul_of_nonneg_left hz1 hr0.le
    have hupp : r * ‖z‖ ≤ r - r * c := by
      have := mul_le_mul_of_nonneg_left hz2 hr0.le
      linarith
    have hx1 : zdNorm x ≤ r * ‖z‖ + 20 * y := by
      rw [zdNorm_eq, ← hrz]
      have := norm_le_norm_add_norm_sub' (toC x) (r * z)
      linarith
    have hx2 : r * ‖z‖ - 20 * y ≤ zdNorm x := by
      rw [zdNorm_eq, ← hrz]
      have := norm_le_norm_add_norm_sub' (r * z) (toC x)
      rw [norm_sub_rev] at this
      linarith
    have hxD : zdNorm x ≤ r - r * c / 2 := by linarith
    refine ⟨hxD, ?_⟩
    have hxe := near x (unitStep i) (norm_unit i)
    have hdist' : ‖toC (x + unitStep i) - r * z‖ ≤ 21 * y := by
      rw [toC_add, add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_unit]
      linarith
    set M : ℝ := 21 * y / (r * ‖z‖) with hM
    have hrz0 : 0 < r * ‖z‖ := mul_pos hr0 hzn
    have hM2 : M ≤ 1 / 2 := by
      rw [hM, div_le_iff₀ hrz0]
      linarith
    have hrzc : (r : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast hr0.ne') hz0
    -- one point of the edge: the value of `Q₀ - P₀`
    have point : ∀ w : Z2, r * c / 2 ≤ zdNorm w → zdNorm w ≤ r → ‖toC w - r * z‖ ≤ 21 * y →
        ∃ u : ℂ, u = (toC w - r * z) / (r * z) ∧ ‖u‖ ≤ M ∧
          |Qcut n r κ w - P0 r z w - (-(r ^ 2 / 2) * (Complex.log (1 + u) - u + u ^ 2 / 2).re)|
            ≤ 4 * Real.pi * C' * c⁻¹ ^ 2 := by
      intro w hw1 hw2 hw3
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [norm_div, hrz, hM]
        exact div_le_div_of_nonneg_right hw3 hrz0.le
      · set u : ℂ := (toC w - r * z) / (r * z) with hu
        have huM : ‖u‖ ≤ M := by
          rw [hu, norm_div, hrz, hM]
          exact div_le_div_of_nonneg_right hw3 hrz0.le
        have h1u : 1 + u ≠ 0 := fun h => by
          have h' : u = -1 := by linear_combination h
          rw [h', norm_neg, norm_one] at huM
          linarith
        have hw0 : 0 < zdNorm w := lt_of_lt_of_le (by positivity) hw1
        have hmain := radial_sub_P0 hr0 hz0 (w := w) (u := u) (mul_div_cancel₀ (toC w - r * z) hrzc).symm h1u
        rw [Q_in hw2, F_eq κ hn hr0 hw0, ← hmain]
        have e : ∀ a b p : ℝ, a - b - p - (a - p) = -b := fun a b p => by ring
        rw [e, abs_neg]
        refine (herr w (r * c / 2) (by positivity) hw1).trans (le_of_eq ?_)
        field_simp
        ring
    obtain ⟨u, hu, huM, hQu⟩ := point x (by linarith) (by linarith) (hdist.trans (by linarith))
    obtain ⟨v, hv, hvM, hQv⟩ := point (x + unitStep i) (by linarith [hxe.1]) (by linarith [hxe.2]) hdist'
    have huv : ‖v - u‖ = 1 / (r * ‖z‖) := by
      have e : v - u = toC (unitStep i) / (r * z) := by
        rw [hu, hv, toC_add]
        ring
      rw [e, norm_div, norm_unit, hrz]
    have hrem := log_rem hM2 huM hvM
    rw [huv] at hrem
    have hre := (Complex.abs_re_le_norm _).trans hrem
    rw [Complex.sub_re] at hre
    -- the remainder of the radial part is bounded by `441 / c²`
    have hbig : r ^ 2 / 2 * (2 * M ^ 2 * (1 / (r * ‖z‖))) ≤ 441 * c⁻¹ ^ 2 := by
      have e : r ^ 2 / 2 * (2 * M ^ 2 * (1 / (r * ‖z‖))) = 441 * (y ^ 2 / (r * ‖z‖ ^ 3)) := by
        rw [hM]
        field_simp
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h3 : r * c ^ 3 ≤ r * ‖z‖ ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0.le hz1 3) hr0.le
      calc y ^ 2 / (r * ‖z‖ ^ 3) ≤ (r * c) / (r * c ^ 3) := by
            exact div_le_div₀ (by positivity) hy2 (by positivity) h3
        _ = c⁻¹ ^ 2 := by
            field_simp
    have hmid : |(-(r ^ 2 / 2) * (Complex.log (1 + v) - v + v ^ 2 / 2).re)
        - (-(r ^ 2 / 2) * (Complex.log (1 + u) - u + u ^ 2 / 2).re)| ≤ 441 * c⁻¹ ^ 2 := by
      rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2 / 2)]
      exact (mul_le_mul_of_nonneg_left hre (by positivity)).trans hbig
    have htot : |(Qcut n r κ (x + unitStep i) - Qcut n r κ x) - (P0 r z (x + unitStep i) - P0 r z x)|
        ≤ (441 + 8 * Real.pi * C') * c⁻¹ ^ 2 := by
      rw [abs_le] at hQu hQv hmid ⊢
      constructor <;> linarith [hQu.1, hQu.2, hQv.1, hQv.2, hmid.1, hmid.2]
    exact htot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end FinalRotors

#print axioms FinalRotors.radialFacts_holds
