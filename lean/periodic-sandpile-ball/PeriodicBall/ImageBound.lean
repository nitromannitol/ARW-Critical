/-
Row 22: pointwise upper bounds for the Green function of a finite set of lattice points, killed
outside the set, obtained by comparing it with the Green function minus an image charge placed
beyond the boundary of the ball that contains the set.
-/
import PeriodicBall.Root

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

variable {d : ℕ}

/-! ## The radial profile of the Green function -/

/-- The constant in the radial derivative of the Green function: `2/π` in the plane and
`2/ω_d` in higher dimensions. -/
private noncomputable def ibBeta (d : ℕ) : ℝ :=
  if d = 2 then 2 / Real.pi else 2 / unitBallVolume d

/-- The radial profile of the Green function: `c - (2/π) log s` in the plane and
`2 s^(2-d) / ((d-2) ω_d)` in higher dimensions. -/
private noncomputable def ibRad (d : ℕ) (c s : ℝ) : ℝ :=
  if d = 2 then c - 2 / Real.pi * Real.log s
  else 2 / (((d : ℝ) - 2) * unitBallVolume d) * (s ^ (d - 2))⁻¹

/-! ## Elementary real inequalities -/

/-- The arithmetic-geometric mean inequality in the form `s'^m ((m+1) s - m s') ≤ s^(m+1)`. -/
private lemma ib_bern (m : ℕ) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    s' ^ m * ((m + 1) * s - m * s') ≤ s ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    push_cast
    have h1 := mul_le_mul_of_nonneg_left ih hs
    have h2 : 0 ≤ ((n : ℝ) + 1) * (s' ^ n * (s - s') ^ 2) :=
      mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hs' n) (sq_nonneg _))
    rw [pow_succ s' n, pow_succ s (n + 1)]
    nlinarith

/-- The convex function `s ↦ s^(-m)` lies above its tangent line at `s`. -/
private lemma ib_inv_pow_tangent (m : ℕ) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    (s ^ m)⁻¹ - (s' ^ m)⁻¹ ≤ m * (s ^ (m + 1))⁻¹ * (s' - s) := by
  have hb := ib_bern m hs.le hs'.le
  have h1 : s ≠ 0 := hs.ne'
  have h2 : s' ≠ 0 := hs'.ne'
  have hD : 0 < s ^ (m + 1) * s' ^ m := mul_pos (pow_pos hs _) (pow_pos hs' _)
  have key : (s ^ m)⁻¹ - (s' ^ m)⁻¹ - m * (s ^ (m + 1))⁻¹ * (s' - s) =
      (s' ^ m * ((m + 1) * s - m * s') - s ^ (m + 1)) / (s ^ (m + 1) * s' ^ m) := by
    field_simp
    ring
  have : (s' ^ m * ((m + 1) * s - m * s') - s ^ (m + 1)) / (s ^ (m + 1) * s' ^ m) ≤ 0 := by
    rw [div_le_iff₀ hD, zero_mul]
    linarith
  linarith

/-- A second order bound for the increment of `s ↦ s^(-m)` when both points are at least `μ`. -/
private lemma ib_inv_pow_gap (m : ℕ) {s s' μ : ℝ} (hs : 0 < s) (hs' : 0 < s') (hμ : 0 < μ)
    (hμs : μ ≤ s) (hμs' : μ ≤ s') :
    ((s ^ m)⁻¹ - (s' ^ m)⁻¹) * (s' - s) ≤ m * (μ ^ (m + 1))⁻¹ * (s' - s) ^ 2 := by
  have hμi : ∀ u, μ ≤ u → (u ^ (m + 1))⁻¹ ≤ (μ ^ (m + 1))⁻¹ := fun u hu =>
    inv_anti₀ (pow_pos hμ _) (pow_le_pow_left₀ hμ.le hu _)
  have hsq : 0 ≤ (s' - s) ^ 2 := sq_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rcases le_total s s' with h | h
  · have t1 := mul_le_mul_of_nonneg_right (ib_inv_pow_tangent m hs hs') (sub_nonneg.mpr h)
    have t2 := mul_le_mul_of_nonneg_left (hμi s hμs) (mul_nonneg hm hsq)
    linarith
  · have t1 := mul_le_mul_of_nonneg_right (ib_inv_pow_tangent m hs' hs) (sub_nonneg.mpr h)
    have t2 := mul_le_mul_of_nonneg_left (hμi s' hμs') (mul_nonneg hm hsq)
    linarith

/-- The logarithm lies below its tangent line. -/
private lemma ib_log_tangent {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    Real.log s' - Real.log s ≤ (s' - s) / s := by
  rw [← Real.log_div hs'.ne' hs.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos hs' hs)
  have e : (s' - s) / s = s' / s - 1 := by rw [sub_div, div_self hs.ne']
  linarith

/-- A real power with a negative integer exponent is an inverse natural power. -/
private lemma ib_rpow_neg_nat {s : ℝ} (hs : 0 < s) (n : ℕ) {e : ℝ} (he : e = -(n : ℝ)) :
    s ^ e = (s ^ n)⁻¹ := by
  subst he
  rw [Real.rpow_neg hs.le, Real.rpow_natCast]

/-- Comparison of squares with a nonnegative right hand side. -/
private lemma ib_le_of_sq {u v : ℝ} (hv : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  by_contra hc
  push Not at hc
  have := pow_lt_pow_left₀ hc hv (by norm_num : (2 : ℕ) ≠ 0)
  linarith

/-- If `s ≥ ρ/2` then `s^(-n) ≤ 2^n ρ^(-n)`. -/
private lemma ib_inv_half {s ρ : ℝ} (hρ : 0 < ρ) (hs : ρ / 2 ≤ s) (n : ℕ) :
    (s ^ n)⁻¹ ≤ 2 ^ n * (ρ ^ n)⁻¹ := by
  have h1 := inv_anti₀ (pow_pos (half_pos hρ) n) (pow_le_pow_left₀ (half_pos hρ).le hs n)
  rwa [div_pow, inv_div, div_eq_mul_inv] at h1

/-! ## Properties of the radial profile -/

private lemma ib_unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  unfold unitBallVolume
  exact ENNReal.toReal_pos (Metric.measure_ball_pos MeasureTheory.volume _ one_pos).ne'
    MeasureTheory.measure_ball_lt_top.ne

private lemma ib_beta_pos (d : ℕ) : 0 < ibBeta d := by
  unfold ibBeta
  split_ifs
  · exact div_pos two_pos Real.pi_pos
  · exact div_pos two_pos (ib_unitBallVolume_pos d)

/-- The radial profile is convex, so it lies above its tangent lines. -/
private lemma ib_rad_tangent (hd : 2 ≤ d) (c : ℝ) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    ibRad d c s - ibRad d c s' ≤ ibBeta d * (s ^ (d - 1))⁻¹ * (s' - s) := by
  by_cases hd2 : d = 2
  · simp only [ibRad, ibBeta, if_pos hd2]
    subst hd2
    have hpi : 0 ≤ 2 / Real.pi := (div_pos two_pos Real.pi_pos).le
    have h := mul_le_mul_of_nonneg_left (ib_log_tangent hs hs') hpi
    have e : (s ^ (2 - 1))⁻¹ * (s' - s) = (s' - s) / s := by
      rw [div_eq_inv_mul]; norm_num
    calc _ = 2 / Real.pi * (Real.log s' - Real.log s) := by ring
      _ ≤ 2 / Real.pi * ((s' - s) / s) := h
      _ = _ := by rw [mul_assoc, e]
  · simp only [ibRad, ibBeta, if_neg hd2]
    have hω := ib_unitBallVolume_pos d
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
    have h1 : (d : ℝ) - 2 ≠ 0 := (by linarith : (0 : ℝ) < d - 2).ne'
    have t := ib_inv_pow_tangent (d - 2) hs hs'
    rw [show d - 2 + 1 = d - 1 by omega, Nat.cast_sub hd, Nat.cast_two] at t
    have hk : 0 ≤ 2 / (((d : ℝ) - 2) * unitBallVolume d) :=
      div_nonneg zero_le_two (mul_pos (by linarith) hω).le
    have h := mul_le_mul_of_nonneg_left t hk
    have e : 2 / (((d : ℝ) - 2) * unitBallVolume d) * ((d : ℝ) - 2) = 2 / unitBallVolume d := by
      rw [div_mul_eq_mul_div, mul_comm (2 : ℝ), mul_div_mul_left _ _ h1]
    have e2 : 2 / (((d : ℝ) - 2) * unitBallVolume d) *
        (((d : ℝ) - 2) * (s ^ (d - 1))⁻¹ * (s' - s)) =
          2 / unitBallVolume d * (s ^ (d - 1))⁻¹ * (s' - s) := by
      rw [← e]; ring
    linarith

/-- The radial profile is decreasing. -/
private lemma ib_rad_anti (hd : 2 ≤ d) (c : ℝ) {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') :
    ibRad d c s' ≤ ibRad d c s := by
  have hs' : 0 < s' := lt_of_lt_of_le hs hss
  have h := ib_rad_tangent hd c hs' hs
  have h2 : 0 ≤ ibBeta d * (s' ^ (d - 1))⁻¹ :=
    mul_nonneg (ib_beta_pos d).le (inv_nonneg.mpr (pow_nonneg hs'.le _))
  have h3 := mul_le_mul_of_nonneg_left (by linarith : s - s' ≤ 0) h2
  linarith

/-! ## Lattice points -/

private lemma ib_cellPoint_sub (x y : Cell d) : cellPoint (x - y) = cellPoint x - cellPoint y := by
  unfold cellPoint
  rw [← WithLp.toLp_sub]
  congr 1
  ext i
  simp

private lemma ib_cellPoint_add (x y : Cell d) : cellPoint (x + y) = cellPoint x + cellPoint y := by
  unfold cellPoint
  rw [← WithLp.toLp_add]
  congr 1
  ext i
  simp

private lemma ib_cellPoint_zero : cellPoint (0 : Cell d) = 0 := by
  unfold cellPoint
  rw [← WithLp.toLp_zero]
  congr 1
  ext i
  simp

private lemma ib_norm_cellPoint_single (j : Fin d) : ‖cellPoint (Pi.single j (1 : ℤ))‖ = 1 := by
  have h : cellPoint (Pi.single j (1 : ℤ)) = PiLp.single 2 j (1 : ℝ) := by
    unfold cellPoint PiLp.single
    congr 1
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h]
  simp

/-- The length of a lattice point bounds the absolute value of each coordinate. -/
private lemma ib_abs_coord_le (z : Cell d) (i : Fin d) : |(z i : ℝ)| ≤ ‖cellPoint z‖ := by
  have h2 := PiLp.norm_apply_le (cellPoint z) i
  have h3 : ‖(cellPoint z) i‖ = |(z i : ℝ)| := by
    simp [cellPoint, PiLp.toLp_apply, Real.norm_eq_abs]
  linarith

/-- A nonzero lattice point has length at least one. -/
private lemma ib_one_le_norm {z : Cell d} (hz : z ≠ 0) : 1 ≤ ‖cellPoint z‖ := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  have h1 : (1 : ℝ) ≤ |(z i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  linarith [ib_abs_coord_le z i]

/-- There are finitely many lattice points in a ball. -/
private lemma ib_finite_ball (R : ℝ) : {z : Cell d | ‖cellPoint z‖ < R}.Finite := by
  apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin d => Set.Icc (-⌈R⌉) ⌈R⌉)
    (fun _ => Set.finite_Icc _ _))
  intro z hz
  rw [Set.mem_pi]
  intro i _
  have h4 : |(z i : ℝ)| < R := lt_of_le_of_lt (ib_abs_coord_le z i) hz
  have h5 := Int.le_ceil R
  rw [abs_lt] at h4
  constructor
  · have : (-(⌈R⌉ : ℝ)) ≤ z i := by linarith
    exact_mod_cast this
  · have : (z i : ℝ) ≤ ⌈R⌉ := by linarith
    exact_mod_cast this

/-- A lattice neighbour is at distance one. -/
private lemma ib_norm_head_le (y : Cell d) (k : Fin ((zd d).deg y)) :
    ‖cellPoint ((zd d).head y k)‖ ≤ ‖cellPoint y‖ + 1 := by
  have hk : k.val < 2 * d := k.isLt
  by_cases h : k.val < d
  · have e : (zd d).head y k = y + Pi.single ⟨k.val, h⟩ 1 := dif_pos h
    rw [e, ib_cellPoint_add, ← ib_norm_cellPoint_single ⟨k.val, h⟩]
    exact norm_add_le _ _
  · have hlt : k.val - d < d := by omega
    have e : (zd d).head y k = y - Pi.single ⟨k.val - d, hlt⟩ 1 := dif_neg h
    rw [e, ib_cellPoint_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [ib_norm_cellPoint_single]

/-- The outer boundary of a set in the ball of radius `L` lies in the ball of radius `L + 1`. -/
private lemma ib_outer_norm_lt {A : Set (Cell d)} {L : ℝ} (hAL : ∀ y ∈ A, ‖cellPoint y‖ < L)
    {z : Cell d} (hz : z ∈ (zd d).outerBoundary A) : ‖cellPoint z‖ < L + 1 := by
  obtain ⟨-, w, hw, k, rfl⟩ := hz
  have h1 := ib_norm_head_le w k
  have h2 := hAL w hw
  linarith

/-! ## The Green function -/

/-- The asymptotics of the Green function in terms of the radial profile. -/
private lemma ib_asymp (h6 : Row06) (hd : 2 ≤ d) : ∃ c C1 : ℝ, 0 ≤ C1 ∧ ∀ z : Cell d, z ≠ 0 →
    |gfun d z - ibRad d c ‖cellPoint z‖| ≤ C1 * (‖cellPoint z‖ ^ d)⁻¹ := by
  by_cases hd2 : d = 2
  · subst hd2
    obtain ⟨c, C, hC⟩ := h6.2.1
    refine ⟨c, max C 0, le_max_right _ _, fun z hz => ?_⟩
    have hs0 : 0 < ‖cellPoint z‖ := by linarith [ib_one_le_norm hz]
    have h1 := hC z hz
    rw [ib_rpow_neg_nat (e := -(2 : ℝ)) hs0 2 (by norm_num)] at h1
    have e : gfun 2 z - ibRad 2 c ‖cellPoint z‖ =
        gfun 2 z + 2 / Real.pi * Real.log ‖cellPoint z‖ - c := by
      rw [ibRad, if_pos rfl]; ring
    rw [e]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (by positivity)))
  · obtain ⟨C, hC⟩ := h6.2.2.1 d (by omega)
    refine ⟨0, max C 0, le_max_right _ _, fun z hz => ?_⟩
    have hs0 : 0 < ‖cellPoint z‖ := by linarith [ib_one_le_norm hz]
    have h1 := hC z hz
    rw [ib_rpow_neg_nat (e := -(d : ℝ)) hs0 d rfl] at h1
    have e : 2 * ‖cellPoint z‖ ^ (2 - (d : ℝ)) / (((d : ℝ) - 2) * unitBallVolume d) =
        ibRad d 0 ‖cellPoint z‖ := by
      rw [ibRad, if_neg hd2, ib_rpow_neg_nat (e := 2 - (d : ℝ)) hs0 (d - 2)
        (by rw [Nat.cast_sub hd, Nat.cast_two]; ring)]
      ring
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (by positivity)))

/-- For `d ≥ 3` the Green function has a positive lower bound on every ball. -/
private lemma ib_lower3 (h6 : Row06) (h18 : Row18) (hd : 3 ≤ d) (R0 : ℝ) :
    ∃ m0 : ℝ, 0 < m0 ∧ ∀ z : Cell d, ‖cellPoint z‖ ≤ R0 → m0 ≤ gfun d z := by
  have hd2 : d ≠ 2 := by omega
  have hω := ib_unitBallVolume_pos d
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨c, C1, -, hasy⟩ := ib_asymp h6 (by omega : 2 ≤ d)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 / (((d : ℝ) - 2) * unitBallVolume d) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos two_pos (mul_pos (by linarith) hω)
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0 : ℝ, ρ0 = max 1 (2 * C1 / κ) := ⟨_, rfl⟩
  have hρ1 : 1 ≤ ρ0 := by rw [hρ0]; exact le_max_left _ _
  have hρ2 : 2 * C1 ≤ ρ0 * κ := by
    have h := le_max_right 1 (2 * C1 / κ)
    rw [← hρ0, div_le_iff₀ hκ0] at h
    exact h
  -- far from the origin the Green function is at least half of its radial profile
  have hfar : ∀ y : Cell d, ρ0 ≤ ‖cellPoint y‖ →
      κ / 2 * (‖cellPoint y‖ ^ (d - 2))⁻¹ ≤ gfun d y := by
    intro y hy
    have hs0 : 0 < ‖cellPoint y‖ := by linarith
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, ib_cellPoint_zero, norm_zero] at hs0
      exact lt_irrefl _ hs0
    have h1 := (abs_le.mp (hasy y hy0)).1
    rw [ibRad, if_neg hd2, ← hκ] at h1
    set s := ‖cellPoint y‖
    have hpd : s ^ d = s ^ (d - 2) * s ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have e : (s ^ (d - 2))⁻¹ = (s ^ d)⁻¹ * s ^ 2 := by
      rw [hpd, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs0.ne'), mul_one]
    have hY : 0 ≤ (s ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg hs0.le _)
    have hss : 0 ≤ s ^ 2 - s := by nlinarith
    have hs2 : 2 * C1 ≤ κ * s ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hy hκ0.le, mul_nonneg hκ0.le hss]
    rw [e] at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left hs2 hY]
  -- apply the minimum principle on a ball containing the given ball and the far region
  obtain ⟨R1, hR1⟩ : ∃ R1 : ℝ, R1 = max ρ0 R0 + 1 := ⟨_, rfl⟩
  have hR1a : ρ0 + 1 ≤ R1 := by rw [hR1]; linarith [le_max_left ρ0 R0]
  have hR1b : R0 < R1 := by rw [hR1]; linarith [le_max_right ρ0 R0]
  have hR1p : 0 < R1 + 1 := by linarith
  refine ⟨κ / 2 * ((R1 + 1) ^ (d - 2))⁻¹,
    mul_pos (half_pos hκ0) (inv_pos.mpr (pow_pos hR1p _)), fun z hz => ?_⟩
  have hB0 : (0 : Cell d) ∈ {w : Cell d | ‖cellPoint w‖ < R1} := by
    show ‖cellPoint (0 : Cell d)‖ < R1
    rw [ib_cellPoint_zero, norm_zero]
    linarith
  have hzB : z ∈ {w : Cell d | ‖cellPoint w‖ < R1} := show ‖cellPoint z‖ < R1 by linarith
  obtain ⟨y, hy, hyz⟩ := h18 d (by omega) _ (ib_finite_ball R1) ⟨0, hB0⟩ (gfun d)
    (fun x _ => by
      rw [h6.1 d (by omega) x, neg_nonpos]
      split_ifs <;> positivity) z hzB
  have hy2 := ib_outer_norm_lt (A := {w : Cell d | ‖cellPoint w‖ < R1}) (L := R1)
    (fun w hw => hw) hy
  obtain ⟨hyA, -⟩ := hy
  have hy1 : R1 ≤ ‖cellPoint y‖ := by
    by_contra h
    exact hyA (not_le.mp h)
  have hs0 : 0 < ‖cellPoint y‖ := by linarith
  have h3 := hfar y (by linarith)
  have h4 : ((R1 + 1) ^ (d - 2))⁻¹ ≤ (‖cellPoint y‖ ^ (d - 2))⁻¹ :=
    inv_anti₀ (pow_pos hs0 _) (pow_le_pow_left₀ hs0.le hy2.le _)
  have h5 := mul_le_mul_of_nonneg_left h4 (half_pos hκ0).le
  linarith

/-- For `d ≥ 3` the Green function is positive. -/
private lemma ib_pos3 (h6 : Row06) (h18 : Row18) (hd : 3 ≤ d) (z : Cell d) : 0 < gfun d z := by
  obtain ⟨m0, hm0, h⟩ := ib_lower3 h6 h18 hd ‖cellPoint z‖
  exact hm0.trans_le (h z le_rfl)

/-- Far away, the radial profile plus a small error is below the values of the Green function
on a fixed ball. -/
private lemma ib_small (h6 : Row06) (h18 : Row18) (hd : 2 ≤ d) (c R0 E : ℝ) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ s : ℝ, S ≤ s → ∀ z : Cell d, ‖cellPoint z‖ ≤ R0 →
      ibRad d c s + E * (s ^ d)⁻¹ ≤ gfun d z := by
  by_cases hd2 : d = 2
  · -- in the plane the profile tends to `-∞` while the Green function is bounded on the ball
    subst hd2
    obtain ⟨Cg, hCg⟩ := h6.2.2.2.2.1
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |Cg| * Real.log (2 + |R0|) := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = c + |E| + M := ⟨_, rfl⟩
    refine ⟨max 1 (Real.exp (Real.pi / 2 * K)), le_max_left _ _, fun s hs z hz => ?_⟩
    have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
    have hs0 : 0 < s := by linarith
    have hlog : Real.pi / 2 * K ≤ Real.log s := by
      have h := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hs)
      rwa [Real.log_exp] at h
    have hpi := Real.pi_pos
    have hlog2 : K ≤ 2 / Real.pi * Real.log s := by
      have h := mul_le_mul_of_nonneg_left hlog (div_pos two_pos hpi).le
      have e : 2 / Real.pi * (Real.pi / 2 * K) = K := by field_simp
      linarith
    have hinv : (s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs1)
    have hY : 0 ≤ (s ^ 2)⁻¹ := inv_nonneg.mpr (pow_nonneg hs0.le _)
    have hE : E * (s ^ 2)⁻¹ ≤ |E| :=
      calc E * (s ^ 2)⁻¹ ≤ |E| * (s ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self E) hY
        _ ≤ |E| * 1 := mul_le_mul_of_nonneg_left hinv (abs_nonneg E)
        _ = |E| := mul_one _
    have hg : -M ≤ gfun 2 z := by
      have h1 := hCg z
      have hz0 := norm_nonneg (cellPoint z)
      have h2 : Real.log (2 + ‖cellPoint z‖) ≤ Real.log (2 + |R0|) :=
        Real.log_le_log (by linarith) (by linarith [le_abs_self R0])
      have h3 : 0 ≤ Real.log (2 + ‖cellPoint z‖) := Real.log_nonneg (by linarith)
      have h4 : Cg * Real.log (2 + ‖cellPoint z‖) ≤ |Cg| * Real.log (2 + |R0|) :=
        calc Cg * Real.log (2 + ‖cellPoint z‖) ≤ |Cg| * Real.log (2 + ‖cellPoint z‖) :=
              mul_le_mul_of_nonneg_right (le_abs_self Cg) h3
          _ ≤ |Cg| * Real.log (2 + |R0|) := mul_le_mul_of_nonneg_left h2 (abs_nonneg Cg)
      have h5 := (abs_le.mp h1).1
      rw [hM]
      linarith
    rw [ibRad, if_pos rfl]
    linarith
  · -- in higher dimensions the profile tends to zero while the Green function has a positive
    -- lower bound on the ball
    have hd3 : 3 ≤ d := by omega
    obtain ⟨m0, hm0, hlow⟩ := ib_lower3 h6 h18 hd3 R0
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 / (((d : ℝ) - 2) * unitBallVolume d) := ⟨_, rfl⟩
    have hκ0 : 0 ≤ κ := by
      have hd3' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      rw [hκ]
      exact (div_pos two_pos (mul_pos (by linarith) (ib_unitBallVolume_pos d))).le
    refine ⟨max 1 ((κ + |E|) / m0), le_max_left _ _, fun s hs z hz => ?_⟩
    have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
    have hs0 : 0 < s := by linarith
    have hS : κ + |E| ≤ s * m0 := (div_le_iff₀ hm0).mp ((le_max_right _ _).trans hs)
    have hp1 := pow_le_pow_right₀ hs1 (by omega : 1 ≤ d - 2)
    have hp2 := pow_le_pow_right₀ hs1 (by omega : 1 ≤ d)
    rw [pow_one] at hp1 hp2
    have hi1 : (s ^ (d - 2))⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 hp1
    have hi2 : (s ^ d)⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 hp2
    have hY : 0 ≤ (s ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg hs0.le _)
    have hE : E * (s ^ d)⁻¹ ≤ |E| * s⁻¹ :=
      (mul_le_mul_of_nonneg_right (le_abs_self E) hY).trans
        (mul_le_mul_of_nonneg_left hi2 (abs_nonneg E))
    have hK : κ * (s ^ (d - 2))⁻¹ ≤ κ * s⁻¹ := mul_le_mul_of_nonneg_left hi1 hκ0
    have hm : (κ + |E|) * s⁻¹ ≤ m0 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hs0]
      linarith
    rw [ibRad, if_neg hd2, ← hκ]
    linarith [hlow z hz]

/-- For `d ≥ 3` the Green function is at most a constant times `(1 + |z|)^(2-d)`. -/
private lemma ib_upper3 (hd : 3 ≤ d) {c C1 : ℝ} (hC1 : 0 ≤ C1)
    (hasy : ∀ z : Cell d, z ≠ 0 →
      |gfun d z - ibRad d c ‖cellPoint z‖| ≤ C1 * (‖cellPoint z‖ ^ d)⁻¹) :
    ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ z : Cell d, gfun d z ≤ Cu * (1 + ‖cellPoint z‖) ^ (2 - (d : ℝ)) := by
  have hd2 : d ≠ 2 := by omega
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 / (((d : ℝ) - 2) * unitBallVolume d) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]; exact div_pos two_pos (mul_pos (by linarith) (ib_unitBallVolume_pos d))
  refine ⟨max |gfun d 0| ((κ + C1) * 2 ^ (d - 2)), le_max_of_le_left (abs_nonneg _),
    fun z => ?_⟩
  have hpos : 0 < 1 + ‖cellPoint z‖ := by linarith [norm_nonneg (cellPoint z)]
  rw [ib_rpow_neg_nat (e := 2 - (d : ℝ)) hpos (d - 2)
    (by rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_two]; ring)]
  by_cases hz : z = 0
  · subst hz
    rw [ib_cellPoint_zero, norm_zero, add_zero, one_pow, inv_one, mul_one]
    exact (le_abs_self _).trans (le_max_left _ _)
  · have hs1 := ib_one_le_norm hz
    have h1 := (abs_le.mp (hasy z hz)).2
    rw [ibRad, if_neg hd2, ← hκ] at h1
    set s := ‖cellPoint z‖
    have hs0 : 0 < s := by linarith
    have hp : s ^ (d - 2) ≤ s ^ d := pow_le_pow_right₀ hs1 (by omega)
    have hinv : (s ^ d)⁻¹ ≤ (s ^ (d - 2))⁻¹ := inv_anti₀ (pow_pos hs0 _) hp
    have hh := ib_inv_half hpos (by linarith : (1 + s) / 2 ≤ s) (d - 2)
    have hY : 0 ≤ ((1 + s) ^ (d - 2))⁻¹ := inv_nonneg.mpr (pow_nonneg hpos.le _)
    calc gfun d z ≤ (κ + C1) * (s ^ (d - 2))⁻¹ := by
          nlinarith [mul_le_mul_of_nonneg_left hinv hC1]
      _ ≤ (κ + C1) * (2 ^ (d - 2) * ((1 + s) ^ (d - 2))⁻¹) :=
          mul_le_mul_of_nonneg_left hh (by linarith)
      _ = (κ + C1) * 2 ^ (d - 2) * ((1 + s) ^ (d - 2))⁻¹ := by ring
      _ ≤ max |gfun d 0| ((κ + C1) * 2 ^ (d - 2)) * ((1 + s) ^ (d - 2))⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hY

/-! ## The image charge -/

/-- Every point is the barycentre of the corners of its unit cube, with nonnegative weights. -/
private lemma ib_corners (P : Space d) :
    ∃ (w : (Fin d → Bool) → ℝ) (q : (Fin d → Bool) → Cell d),
      (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1 ∧ ∑ e, w e • cellPoint (q e) = P ∧
        ∀ e, ‖cellPoint (q e) - P‖ ≤ d := by
  classical
  -- the weight of the corner on the upper or lower side in each coordinate
  obtain ⟨F, hF⟩ : ∃ F : Fin d → Bool → ℝ,
      F = fun i b => if b then Int.fract (P i) else 1 - Int.fract (P i) := ⟨_, rfl⟩
  have hFt : ∀ i, F i true = Int.fract (P i) := fun i => by simp [hF]
  have hFf : ∀ i, F i false = 1 - Int.fract (P i) := fun i => by simp [hF]
  -- the offset of the corner in each coordinate
  obtain ⟨V, hV⟩ : ∃ V : Bool → ℝ, V = fun b => if b then 1 else 0 := ⟨_, rfl⟩
  have hVt : V true = 1 := by simp [hV]
  have hVf : V false = 0 := by simp [hV]
  obtain ⟨w, hw⟩ : ∃ w : (Fin d → Bool) → ℝ, w = fun e => ∏ i, F i (e i) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : (Fin d → Bool) → Cell d,
      q = fun e i => ⌊P i⌋ + if e i then 1 else 0 := ⟨_, rfl⟩
  have hqv : ∀ e i, ((q e i : ℤ) : ℝ) = ⌊P i⌋ + V (e i) := by
    intro e i
    rw [hq]
    cases h : e i <;> simp [h, hVt, hVf]
  have hcp : ∀ (z : Cell d) i, (cellPoint z) i = (z i : ℝ) := fun _ _ => rfl
  have hw1 : ∑ e, w e = 1 := by
    simp only [hw]
    rw [← Fintype.prod_sum]
    simp [hFt, hFf]
  refine ⟨w, q, fun e => ?_, hw1, ?_, fun e => ?_⟩
  · rw [hw]
    refine Finset.prod_nonneg fun i _ => ?_
    cases e i
    · rw [hFf]; linarith [Int.fract_lt_one (P i)]
    · rw [hFt]; exact Int.fract_nonneg _
  · ext k
    have h1 : (∑ e, w e • cellPoint (q e)) k = ∑ e, w e * ((⌊P k⌋ : ℝ) + V (e k)) := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul, hcp, hqv]
    have h2 : ∑ e : Fin d → Bool, w e * V (e k) = Int.fract (P k) := by
      have h3 : ∀ e : Fin d → Bool,
          w e * V (e k) = ∏ i, F i (e i) * (if i = k then V (e i) else 1) := by
        intro e
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', hw]
        simp
      have h4 : ∀ i, ∑ b, F i b * (if i = k then V b else 1) =
          if i = k then Int.fract (P k) else 1 := by
        intro i
        by_cases hik : i = k
        · subst hik; simp [hFt, hFf, hVt, hVf]
        · simp [hFt, hFf, hik]
      have h5 : ∑ e : Fin d → Bool, ∏ i, F i (e i) * (if i = k then V (e i) else 1) =
          ∏ i, ∑ b, F i b * (if i = k then V b else 1) :=
        (Fintype.prod_sum (fun i b => F i b * (if i = k then V b else 1))).symm
      rw [Finset.sum_congr rfl fun e _ => h3 e, h5,
        Finset.prod_congr rfl fun i _ => h4 i, Finset.prod_ite_eq']
      simp
    rw [h1]
    calc ∑ e, w e * ((⌊P k⌋ : ℝ) + V (e k)) = (⌊P k⌋ : ℝ) * ∑ e, w e + ∑ e, w e * V (e k) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ = P k := by rw [hw1, h2, mul_one, Int.floor_add_fract]
  · apply ib_le_of_sq (Nat.cast_nonneg d)
    rw [EuclideanSpace.norm_sq_eq]
    have hc : ∀ i, ‖(cellPoint (q e) - P) i‖ ^ 2 ≤ 1 := by
      intro i
      rw [PiLp.sub_apply, hcp, hqv, Real.norm_eq_abs, sq_abs]
      have h1 := Int.floor_add_fract (P i)
      have h2 := Int.fract_nonneg (P i)
      have h3 := Int.fract_lt_one (P i)
      have h4 : 0 ≤ V (e i) ∧ V (e i) ≤ 1 := by
        cases e i
        · rw [hVf]; norm_num
        · rw [hVt]; norm_num
      have h5 : (⌊P i⌋ : ℝ) + V (e i) - P i = V (e i) - Int.fract (P i) := by linarith
      rw [h5]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - V (e i) + Int.fract (P i))
        (by linarith : 0 ≤ 1 + V (e i) - Int.fract (P i))]
    calc ∑ i, ‖(cellPoint (q e) - P) i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hc i
      _ = d := by simp
      _ ≤ (d : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos d with h | h
          · simp [h]
          · have : (1 : ℝ) ≤ d := by exact_mod_cast h
            nlinarith

/-- Every vector has a unit vector in its direction. -/
private lemma ib_unit_dir (hd : 1 ≤ d) (X : Space d) :
    ∃ ν : Space d, ‖ν‖ = 1 ∧ inner ℝ X ν = ‖X‖ := by
  by_cases hX : X = 0
  · refine ⟨PiLp.single 2 (⟨0, by omega⟩ : Fin d) (1 : ℝ), by simp, ?_⟩
    rw [hX, inner_zero_left, norm_zero]
  · have h : ‖X‖ ≠ 0 := norm_ne_zero_iff.mpr hX
    refine ⟨‖X‖⁻¹ • X, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
        inv_mul_cancel₀ h, one_mul]

/-- The Laplacian of a weighted sum of translates of the Green function. -/
private lemma ib_lap_wsum {ι : Type*} [Fintype ι] (w : ι → ℝ) (q : ι → Cell d) (y : Cell d) :
    (zd d).laplacian (fun z => ∑ j, w j * gfun d (z - q j)) y =
      ∑ j, w j * (zd d).laplacian (gfun d) (y - q j) := by
  have h : ∀ j, w j * (zd d).laplacian (gfun d) (y - q j) = ∑ i, w j *
      (gfun d (y + Pi.single i 1 - q j) + gfun d (y - Pi.single i 1 - q j) -
        2 * gfun d (y - q j)) := by
    intro j
    rw [← KilledGreen.laplacian_shift_zd, zd_laplacian_apply, Finset.mul_sum]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [zd_laplacian_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The comparison: if the Green function with pole `x` minus charges outside `A` is
nonnegative on the outer boundary of `A`, it bounds the killed Green function on `A`. -/
private lemma ib_gkill_le_image (h6 : Row06) (h18 : Row18) (h21 : Row21) (hd : 2 ≤ d)
    {ι : Type*} [Fintype ι] (A : Set (Cell d)) (hA : A.Finite) (x : Cell d) (hx : x ∈ A)
    (w : ι → ℝ) (q : ι → Cell d) (hq : ∀ j, q j ∉ A)
    (hH : ∀ z ∈ (zd d).outerBoundary A, 0 ≤ gfun d (z - x) - ∑ j, w j * gfun d (z - q j))
    (y : Cell d) (hy : y ∈ A) :
    gkill d A x y ≤ gfun d (y - x) - ∑ j, w j * gfun d (y - q j) := by
  let f : Cell d → ℝ := fun z => gfun d (z - x) - ∑ j, w j * gfun d (z - q j) - gkill d A x z
  have hlap : ∀ z ∈ A, (zd d).laplacian f z ≤ 0 := by
    intro z hz
    have e1 : (zd d).laplacian f z = (zd d).laplacian (fun z => gfun d (z - x)) z -
        (zd d).laplacian (fun z => ∑ j, w j * gfun d (z - q j)) z -
          (zd d).laplacian (gkill d A x) z := by
      simp only [f, zd_laplacian_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hq0 : ∀ j, (zd d).laplacian (gfun d) (z - q j) = 0 := by
      intro j
      have hzq : z ≠ q j := fun h => hq j (by rw [← h]; exact hz)
      rw [h6.1 d hd, if_neg (sub_ne_zero.mpr hzq), neg_zero]
    rw [e1, KilledGreen.laplacian_shift_zd (gfun d) x z, ib_lap_wsum w q z,
      (h21 d hd A hA).2.2 x hx z hz, h6.1 d hd (z - x)]
    simp only [hq0, mul_zero, Finset.sum_const_zero]
    by_cases hzx : z = x
    · subst hzx; simp
    · rw [if_neg (sub_ne_zero.mpr hzx), if_neg hzx]; simp
  obtain ⟨z, hz, hfz⟩ := h18 d (by omega) A hA ⟨x, hx⟩ f hlap y hy
  have hz' := hz
  obtain ⟨hzA, -⟩ := hz'
  have hg0 : gkill d A x z = 0 := (h21 d hd A hA).2.1 x z hzA
  have hHz := hH z hz
  simp only [f, hg0] at hfz
  linarith

/-- A lattice point far from `P` is at comparable distances from `P` and from a corner near `P`. -/
private lemma ib_corner_facts (hd : 2 ≤ d) {P : Space d} {Q : Cell d}
    (hQ : ‖cellPoint Q - P‖ ≤ d) (y : Cell d) (hy : 2 * (d : ℝ) ≤ ‖cellPoint y - P‖) :
    ‖cellPoint y - P‖ / 2 ≤ ‖cellPoint (y - Q)‖ ∧ y - Q ≠ 0 ∧
      |‖cellPoint (y - Q)‖ - ‖cellPoint y - P‖| ≤ d := by
  have hs : cellPoint (y - Q) = (cellPoint y - P) - (cellPoint Q - P) := by
    rw [ib_cellPoint_sub]; abel
  have h1 := abs_norm_sub_norm_le (cellPoint y - P - (cellPoint Q - P)) (cellPoint y - P)
  rw [sub_sub_cancel_left, norm_neg, ← hs] at h1
  have h2 : |‖cellPoint (y - Q)‖ - ‖cellPoint y - P‖| ≤ d := h1.trans hQ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : ‖cellPoint y - P‖ / 2 ≤ ‖cellPoint (y - Q)‖ := by linarith [(abs_le.mp h2).1]
  refine ⟨h3, fun h => ?_, h2⟩
  rw [h, ib_cellPoint_zero, norm_zero] at h3
  linarith

/-- Upper bound for the averaged image charge: the first order terms cancel at the barycentre,
so the error is of order `ρ^(-d)`. -/
private lemma ib_image_upper (hd : 2 ≤ d) {c C1 : ℝ} (hC1 : 0 ≤ C1)
    (hasy : ∀ z : Cell d, z ≠ 0 →
      |gfun d z - ibRad d c ‖cellPoint z‖| ≤ C1 * (‖cellPoint z‖ ^ d)⁻¹)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (q : ι → Cell d) (P : Space d) (hw0 : ∀ j, 0 ≤ w j)
    (hw1 : ∑ j, w j = 1) (hbar : ∑ j, w j • cellPoint (q j) = P)
    (hq : ∀ j, ‖cellPoint (q j) - P‖ ≤ d) (y : Cell d) (hy : 2 * (d : ℝ) ≤ ‖cellPoint y - P‖) :
    ∑ j, w j * gfun d (y - q j) ≤ ibRad d c ‖cellPoint y - P‖ +
      (ibBeta d * ((d - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * 2 ^ d + C1 * 2 ^ d) *
        (‖cellPoint y - P‖ ^ d)⁻¹ := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖cellPoint y - P‖ := ⟨_, rfl⟩
  rw [← hρ] at hy ⊢
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ0 : 0 < ρ := by linarith
  have hβ := ib_beta_pos d
  have hR : 0 ≤ (ρ ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg hρ0.le _)
  have hR1 : 0 ≤ (ρ ^ (d - 1))⁻¹ := inv_nonneg.mpr (pow_nonneg hρ0.le _)
  have hm : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  -- the bound for a single corner, up to a first order term
  have hj : ∀ j, gfun d (y - q j) ≤ ibRad d c ρ +
      (ibBeta d * ((d - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * 2 ^ d + C1 * 2 ^ d) * (ρ ^ d)⁻¹ +
        ibBeta d * (ρ ^ (d - 1))⁻¹ * (ρ - ‖cellPoint (y - q j)‖) := by
    intro j
    obtain ⟨hs3, hne, hsd⟩ := ib_corner_facts hd (hq j) y (by rw [← hρ]; exact hy)
    rw [← hρ] at hs3 hsd
    obtain ⟨hsd1, hsd2⟩ := abs_le.mp hsd
    have hpos : 0 < ‖cellPoint (y - q j)‖ := by linarith
    have hg := (abs_le.mp (hasy _ hne)).2
    have hinv := mul_le_mul_of_nonneg_left (ib_inv_half hρ0 hs3 d) hC1
    have htan := ib_rad_tangent hd c hpos hρ0
    have hgap := ib_inv_pow_gap (d - 1) hpos hρ0 (half_pos hρ0) hs3 (by linarith)
    rw [show d - 1 + 1 = d by omega, div_pow, inv_div, div_eq_mul_inv] at hgap
    have hgap' := mul_le_mul_of_nonneg_left hgap hβ.le
    have hsq : (ρ - ‖cellPoint (y - q j)‖) ^ 2 ≤ (d : ℝ) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    have hsq' := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (mul_nonneg hβ.le hm) (mul_nonneg (by positivity) hR) :
        0 ≤ ibBeta d * ((d - 1 : ℕ) : ℝ) * (2 ^ d * (ρ ^ d)⁻¹))
    linarith
  -- the first order terms have a nonpositive average, by the triangle inequality
  have hbar' : ∑ j, w j • (cellPoint y - cellPoint (q j)) = cellPoint y - P := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hbar]
  have hconv : ρ ≤ ∑ j, w j * ‖cellPoint (y - q j)‖ := by
    rw [hρ, ← hbar']
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [norm_smul, Real.norm_of_nonneg (hw0 j), ib_cellPoint_sub]
  have e : ∀ A B : ℝ, ∑ j, w j * (A + B * (ρ - ‖cellPoint (y - q j)‖)) =
      A + B * (ρ - ∑ j, w j * ‖cellPoint (y - q j)‖) := by
    intro A B
    have h : ∀ j, w j * (A + B * (ρ - ‖cellPoint (y - q j)‖)) =
        (A + B * ρ) * w j - B * (w j * ‖cellPoint (y - q j)‖) := fun j => by ring
    simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1]
    ring
  have hsum : ∑ j, w j * gfun d (y - q j) ≤ ∑ j, w j * (ibRad d c ρ +
      (ibBeta d * ((d - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * 2 ^ d + C1 * 2 ^ d) * (ρ ^ d)⁻¹ +
        ibBeta d * (ρ ^ (d - 1))⁻¹ * (ρ - ‖cellPoint (y - q j)‖)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj j) (hw0 j)
  rw [e] at hsum
  have hBc := mul_le_mul_of_nonneg_left
    (by linarith : ρ - ∑ j, w j * ‖cellPoint (y - q j)‖ ≤ 0) (mul_nonneg hβ.le hR1)
  linarith

/-- Lower bound for the averaged image charge. -/
private lemma ib_image_lower (hd : 2 ≤ d) {c C1 : ℝ} (hC1 : 0 ≤ C1)
    (hasy : ∀ z : Cell d, z ≠ 0 →
      |gfun d z - ibRad d c ‖cellPoint z‖| ≤ C1 * (‖cellPoint z‖ ^ d)⁻¹)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (q : ι → Cell d) (P : Space d) (hw0 : ∀ j, 0 ≤ w j)
    (hw1 : ∑ j, w j = 1) (hq : ∀ j, ‖cellPoint (q j) - P‖ ≤ d) (y : Cell d)
    (hy : 2 * (d : ℝ) ≤ ‖cellPoint y - P‖) :
    ibRad d c (‖cellPoint y - P‖ + d) - C1 * 2 ^ d * (‖cellPoint y - P‖ ^ d)⁻¹ ≤
      ∑ j, w j * gfun d (y - q j) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖cellPoint y - P‖ := ⟨_, rfl⟩
  rw [← hρ] at hy ⊢
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ0 : 0 < ρ := by linarith
  have hj : ∀ j, ibRad d c (ρ + d) - C1 * 2 ^ d * (ρ ^ d)⁻¹ ≤ gfun d (y - q j) := by
    intro j
    obtain ⟨hs3, hne, hsd⟩ := ib_corner_facts hd (hq j) y (by rw [← hρ]; exact hy)
    rw [← hρ] at hs3 hsd
    have hpos : 0 < ‖cellPoint (y - q j)‖ := by linarith
    have hs1 : ‖cellPoint (y - q j)‖ ≤ ρ + d := by linarith [(abs_le.mp hsd).2]
    have hg := (abs_le.mp (hasy _ hne)).1
    have hrad := ib_rad_anti hd c hpos hs1
    have hinv := mul_le_mul_of_nonneg_left (ib_inv_half hρ0 hs3 d) hC1
    linarith
  calc ibRad d c (ρ + d) - C1 * 2 ^ d * (ρ ^ d)⁻¹ =
        ∑ j, w j * (ibRad d c (ρ + d) - C1 * 2 ^ d * (ρ ^ d)⁻¹) := by
        rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ j, w j * gfun d (y - q j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj j) (hw0 j)

/-- A gap between the squared distances to the pole and to the image gives a gap between the
values of the radial profile that beats an error of order `r^(-d)`. -/
private lemma ib_radial_gap (hd : 2 ≤ d) (c : ℝ) {E r ρ a : ℝ} (hr : 0 < r)
    (hgap : r ^ 2 + a ^ 2 / 2 ≤ ρ ^ 2) (hρ : 0 ≤ ρ) (h1 : E * 2 ^ (d - 1) ≤ ibBeta d * r ^ 2)
    (h2 : 6 * (E * 2 ^ (d - 1)) ≤ ibBeta d * a ^ 2) :
    ibRad d c ρ + E * (r ^ d)⁻¹ ≤ ibRad d c r := by
  have hβ := ib_beta_pos d
  have hrρ : r ≤ ρ := ib_le_of_sq hρ (by nlinarith [sq_nonneg a])
  -- compare at the point `m = min ρ (2r)`, which lies between `r` and `ρ`
  obtain ⟨m, hm⟩ : ∃ m, m = min ρ (2 * r) := ⟨_, rfl⟩
  have hm1 : r ≤ m := by rw [hm]; exact le_min hrρ (by linarith)
  have hm2 : m ≤ ρ := by rw [hm]; exact min_le_left _ _
  have hm3 : m ≤ 2 * r := by rw [hm]; exact min_le_right _ _
  have hm0 : 0 < m := by linarith
  have hkey : E * 2 ^ (d - 1) ≤ ibBeta d * r * (m - r) := by
    rcases le_total ρ (2 * r) with h | h
    · have hmρ : m = ρ := by rw [hm]; exact min_eq_left h
      rw [hmρ]
      have h4 := mul_le_mul_of_nonneg_left (by linarith : ρ + r ≤ 3 * r)
        (by linarith : 0 ≤ ρ - r)
      have h3 : a ^ 2 ≤ 6 * r * (ρ - r) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 hβ.le]
    · have hm2r : m = 2 * r := by rw [hm]; exact min_eq_right h
      rw [hm2r]
      nlinarith
  have htan := ib_rad_tangent hd c hm0 hr
  have hanti := ib_rad_anti hd c hm0 hm2
  have hX : 0 < r ^ (d - 1) := pow_pos hr _
  have hT : (0 : ℝ) < 2 ^ (d - 1) := pow_pos two_pos _
  have hrd : r ^ d = r ^ (d - 1) * r := by
    rw [← pow_succ]; congr 1; omega
  have hstep1 : E / (r ^ (d - 1) * r) ≤ ibBeta d * (m - r) / (2 ^ (d - 1) * r ^ (d - 1)) := by
    rw [div_le_div_iff₀ (mul_pos hX hr) (mul_pos hT hX)]
    have := mul_le_mul_of_nonneg_right hkey hX.le
    nlinarith
  have hstep2 : ibBeta d * (m - r) / (2 ^ (d - 1) * r ^ (d - 1)) ≤
      ibBeta d * (m ^ (d - 1))⁻¹ * (m - r) := by
    have hinv : ((2 * r) ^ (d - 1))⁻¹ ≤ (m ^ (d - 1))⁻¹ :=
      inv_anti₀ (pow_pos hm0 _) (pow_le_pow_left₀ hm0.le hm3 _)
    have e : ibBeta d * (m - r) / (2 ^ (d - 1) * r ^ (d - 1)) =
        ibBeta d * ((2 * r) ^ (d - 1))⁻¹ * (m - r) := by
      rw [mul_pow, div_eq_mul_inv]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hβ.le)
      (sub_nonneg.mpr hm1)
  have e1 : E * (r ^ d)⁻¹ = E / (r ^ (d - 1) * r) := by rw [hrd, div_eq_mul_inv]
  linarith

/-! ## The bounds as real inequalities -/

/-- A gap between squares gives a gap between the numbers. -/
private lemma ib_half {u v a : ℝ} (hv : 0 ≤ v) (h : u ^ 2 + a ^ 2 / 2 ≤ v ^ 2) :
    a / 2 ≤ v ∧ u ≤ v :=
  ⟨ib_le_of_sq hv (by nlinarith [sq_nonneg u, sq_nonneg a]),
    ib_le_of_sq hv (by nlinarith [sq_nonneg a])⟩

/-- On the outer boundary the comparison function is nonnegative: close to the pole by the
choice of the far image, and far from the pole by the radial gap. -/
private lemma ib_boundary (hd : 2 ≤ d) {c C1 C2 K S a gz σ rz ρ : ℝ} (hC1 : 0 ≤ C1)
    (hC20 : 0 ≤ C2) (hK0 : 0 ≤ K) (hS0 : 0 ≤ S) (hKβ : (C1 + C2) * 2 ^ (d - 1) = K * ibBeta d)
    (ha : 6 * K + 2 * S + 1 ≤ a) (hrz1 : 1 ≤ rz) (hρ0 : 0 ≤ ρ)
    (hgap : rz ^ 2 + a ^ 2 / 2 ≤ ρ ^ 2) (hup : σ ≤ ibRad d c ρ + C2 * (ρ ^ d)⁻¹)
    (hS : S ≤ ρ → rz ≤ K + 1 → ibRad d c ρ + C2 * (ρ ^ d)⁻¹ ≤ gz)
    (hgz : |gz - ibRad d c rz| ≤ C1 * (rz ^ d)⁻¹) : 0 ≤ gz - σ := by
  have _ := hC1
  obtain ⟨hρa, hrzρ⟩ := ib_half hρ0 hgap
  by_cases hsmall : rz ≤ K + 1
  · have := hS (by linarith) hsmall
    linarith
  · push Not at hsmall
    have hrz0 : 0 < rz := by linarith
    have hβ := ib_beta_pos d
    have hE1 : (C1 + C2) * 2 ^ (d - 1) ≤ ibBeta d * rz ^ 2 := by
      rw [hKβ]
      have : K ≤ rz ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hrz1 hrz0.le]
      nlinarith [mul_le_mul_of_nonneg_left this hβ.le]
    have hE2 : 6 * ((C1 + C2) * 2 ^ (d - 1)) ≤ ibBeta d * a ^ 2 := by
      rw [hKβ]
      have : 6 * K ≤ a ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ a by linarith) (show 0 ≤ a by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left this hβ.le]
    have hrad := ib_radial_gap hd c (E := C1 + C2) hrz0 hgap hρ0 hE1 hE2
    have hasz := abs_le.mp hgz
    have hinv : (ρ ^ d)⁻¹ ≤ (rz ^ d)⁻¹ :=
      inv_anti₀ (pow_pos hrz0 d) (pow_le_pow_left₀ hrz0.le hrzρ d)
    have := mul_le_mul_of_nonneg_left hinv hC20
    linarith

/-- The bound far from the pole, as an inequality between real numbers. -/
private lemma ib_far (hd : 2 ≤ d) {c C1 Ak C G gy σ r ρ t a : ℝ} (hC1 : 0 ≤ C1) (ht1 : 1 ≤ t)
    (htr : t ≤ r) (hrρ : r ≤ ρ) (hρr : ρ ≤ r + a) (ha : a = Ak * t)
    (hG : G ≤ gy - σ) (hgy : |gy - ibRad d c r| ≤ C1 * (r ^ d)⁻¹)
    (hσ : ibRad d c (ρ + d) - C1 * 2 ^ d * (ρ ^ d)⁻¹ ≤ σ)
    (hC : ibBeta d * (Ak + d) + C1 + C1 * 2 ^ d ≤ C) : G ≤ C * t * r ^ (1 - (d : ℝ)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hβ := ib_beta_pos d
  have htan := ib_rad_tangent hd c hr0 (by linarith : (0 : ℝ) < ρ + d)
  have hgy' := abs_le.mp hgy
  rw [ib_rpow_neg_nat (e := 1 - (d : ℝ)) hr0 (d - 1)
    (by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring)]
  have hrinv : 0 ≤ (r ^ (d - 1))⁻¹ := inv_nonneg.mpr (pow_nonneg hr0.le _)
  have hI1 : (r ^ d)⁻¹ ≤ t * (r ^ (d - 1))⁻¹ := by
    have h2 : (r ^ d)⁻¹ ≤ (r ^ (d - 1))⁻¹ :=
      inv_anti₀ (pow_pos hr0 _) (pow_le_pow_right₀ hr1 (by omega))
    have h3 : (r ^ (d - 1))⁻¹ ≤ t * (r ^ (d - 1))⁻¹ :=
      le_mul_of_one_le_left hrinv ht1
    linarith
  have hI2 : (ρ ^ d)⁻¹ ≤ (r ^ d)⁻¹ := inv_anti₀ (pow_pos hr0 _) (pow_le_pow_left₀ hr0.le hrρ d)
  have hdt : (d : ℝ) ≤ d * t := le_mul_of_one_le_right hd0 ht1
  have ha' : ibBeta d * (r ^ (d - 1))⁻¹ * (ρ + d - r) ≤
      ibBeta d * (r ^ (d - 1))⁻¹ * ((Ak + d) * t) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hβ.le hrinv)
  have hb' := mul_le_mul_of_nonneg_left hI1 hC1
  have hc' := mul_le_mul_of_nonneg_left (hI2.trans hI1)
    (mul_nonneg hC1 (by positivity) : (0 : ℝ) ≤ C1 * 2 ^ d)
  have hd' : 0 ≤ (C - (ibBeta d * (Ak + d) + C1 + C1 * 2 ^ d)) * t * (r ^ (d - 1))⁻¹ :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hrinv
  linarith

/-- The bound near the pole in the plane, as an inequality between real numbers. -/
private lemma ib_near2 (hd2 : d = 2) {c C1 Ak C G gy σ r ρ t a g0 : ℝ} (hC1 : 0 ≤ C1)
    (hAk : 0 ≤ Ak) (ht1 : 1 ≤ t) (hr0 : 0 ≤ r) (hrt : r < t) (hρ2 : 2 ≤ ρ) (hρr : ρ ≤ r + a)
    (ha : a = Ak * t) (hG : G ≤ gy - σ)
    (hσ : ibRad d c (ρ + d) - C1 * 2 ^ d * (ρ ^ d)⁻¹ ≤ σ) (hgy : r = 0 → gy ≤ |g0|)
    (hgy' : r ≠ 0 → 1 ≤ r ∧ |gy - ibRad d c r| ≤ C1 * (r ^ d)⁻¹)
    (hC : |g0| + |c| + 2 * C1 + 2 / Real.pi * Real.log (Ak + 3) + 2 / Real.pi ≤ C) :
    G ≤ C * (1 + Real.log (2 * t / (1 + r))) := by
  have hd2' : (d : ℝ) = 2 := by exact_mod_cast hd2
  have hpi : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have hlogAk : 0 ≤ Real.log (Ak + 3) := Real.log_nonneg (by linarith)
  have hℓ0 : 0 ≤ Real.log (2 * t / (1 + r)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hrad : ∀ s, ibRad d c s = c - 2 / Real.pi * Real.log s := fun s => by
    simp only [ibRad, if_pos hd2]
  rw [hrad] at hσ
  have hIρ : C1 * 2 ^ d * (ρ ^ d)⁻¹ ≤ C1 := by
    have : 2 ^ d * (ρ ^ d)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos (by linarith) d)]
      exact pow_le_pow_left₀ (by norm_num) hρ2 d
    have := mul_le_mul_of_nonneg_left this hC1
    linarith
  have hρd : ρ + d ≤ (Ak + 3) * t := by linarith
  have hlogρ : Real.log (ρ + d) ≤ Real.log (Ak + 3) + Real.log t := by
    rw [← Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
    exact Real.log_le_log (by linarith) hρd
  have hc1 := neg_le_abs c
  have hg0 := abs_nonneg g0
  have hc0 := abs_nonneg c
  have hlρ := mul_le_mul_of_nonneg_left hlogρ hpi.le
  have hCℓ := mul_le_mul_of_nonneg_right hC (by linarith : 0 ≤ 1 + Real.log (2 * t / (1 + r)))
  have hcc : 2 / Real.pi * Real.log (2 * t / (1 + r)) ≤
      (|g0| + |c| + 2 * C1 + 2 / Real.pi * Real.log (Ak + 3) + 2 / Real.pi) *
        Real.log (2 * t / (1 + r)) := by
    have := mul_nonneg hpi.le hlogAk
    exact mul_le_mul_of_nonneg_right (by linarith) hℓ0
  by_cases hr00 : r = 0
  · have hlt : Real.log t ≤ Real.log (2 * t / (1 + r)) :=
      Real.log_le_log (by linarith) (by rw [hr00, add_zero, div_one]; linarith)
    have := hgy hr00
    have := mul_le_mul_of_nonneg_left hlt hpi.le
    linarith
  · obtain ⟨hr1, hgr⟩ := hgy' hr00
    rw [hrad] at hgr
    have hgr' := abs_le.mp hgr
    have hIr : C1 * (r ^ d)⁻¹ ≤ C1 := by
      have : (r ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr1)
      have := mul_le_mul_of_nonneg_left this hC1
      linarith
    have hlt : Real.log t - Real.log r ≤ Real.log (2 * t / (1 + r)) := by
      rw [← Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
      have htr := mul_le_mul_of_nonneg_left hr1 (by linarith : (0 : ℝ) ≤ t)
      exact Real.log_le_log (div_pos (by linarith) (by linarith))
        (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith)
    have := mul_le_mul_of_nonneg_left hlt hpi.le
    linarith

/-! ## The bounds -/

set_option maxHeartbeats 400000 in
/-- **Row 22.** The killed Green function of a finite set in the ball of radius `L` is at most
`C t r^(1-d)` when `r ≥ t`, at most `C (1+r)^(2-d)` when `r < t` and `d ≥ 3`, and at most
`C (1 + log (2t/(1+r)))` when `r < t` in the plane, where `t = 1 + L - |x|` and `r = |y - x|`. -/
theorem row22_of (h6 : Row06) (h18 : Row18) (h21 : Row21) : Row22 := by
  intro d hd
  obtain ⟨c, C1, hC1, hasy⟩ := ib_asymp h6 hd
  have hβ : 0 < ibBeta d := ib_beta_pos d
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- the constants, which depend on `d` only
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ,
      C2 = ibBeta d * ((d - 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 * 2 ^ d + C1 * 2 ^ d := ⟨_, rfl⟩
  have hC20 : 0 ≤ C2 := by
    rw [hC2]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hβ.le (Nat.cast_nonneg _))
      (by positivity)) (by positivity)) (mul_nonneg hC1 (by positivity))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (C1 + C2) * 2 ^ (d - 1) / ibBeta d := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]; exact div_nonneg (mul_nonneg (by linarith) (by positivity)) hβ.le
  have hKβ : (C1 + C2) * 2 ^ (d - 1) = K * ibBeta d := by
    rw [hK, div_mul_cancel₀ _ hβ.ne']
  obtain ⟨S, hS1, hS⟩ := ib_small h6 h18 hd c (K + 1) C2
  obtain ⟨Ak, hAk⟩ : ∃ Ak : ℝ, Ak = 4 * d + 6 * K + 2 * S + 4 := ⟨_, rfl⟩
  have hAk4 : 4 ≤ Ak := by rw [hAk]; linarith
  obtain ⟨Cb, hCb0, hCb⟩ : ∃ Cb : ℝ, 0 ≤ Cb ∧ (3 ≤ d → ∀ z : Cell d,
      gfun d z ≤ Cb * (1 + ‖cellPoint z‖) ^ (2 - (d : ℝ))) := by
    by_cases h3 : 3 ≤ d
    · obtain ⟨Cu, hCu0, hCu⟩ := ib_upper3 h3 hC1 hasy
      exact ⟨Cu, hCu0, fun _ => hCu⟩
    · exact ⟨0, le_rfl, fun h => absurd h h3⟩
  obtain ⟨Ca, hCa⟩ : ∃ Ca : ℝ, Ca = ibBeta d * (Ak + d) + C1 + C1 * 2 ^ d := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = |gfun d 0| + |c| + 2 * C1 +
      2 / Real.pi * Real.log (Ak + 3) + 2 / Real.pi := ⟨_, rfl⟩
  have hCa0 : 0 ≤ Ca := by
    have h1 : 0 ≤ ibBeta d * (Ak + d) := mul_nonneg hβ.le (by linarith)
    have h2 : 0 ≤ C1 * 2 ^ d := mul_nonneg hC1 (by positivity)
    linarith
  have hlogAk : 0 ≤ Real.log (Ak + 3) := Real.log_nonneg (by linarith)
  have hpi : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have hCc2 : 2 / Real.pi ≤ Cc := by
    have := abs_nonneg (gfun d 0)
    have := abs_nonneg c
    have := mul_nonneg hpi.le hlogAk
    linarith
  refine ⟨Ca + Cb + Cc, ?_⟩
  intro L hL A hA hAL x hx y
  dsimp only
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + L - ‖cellPoint x‖ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖cellPoint (y - x)‖ := ⟨_, rfl⟩
  rw [← ht, ← hr]
  have hxL := hAL x hx
  have ht1 : 1 ≤ t := by rw [ht]; linarith
  have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg _
  have hCnn : 0 ≤ Ca + Cb + Cc := by linarith
  -- the distance of the image point from `x`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Ak * t := ⟨_, rfl⟩
  have haAk : Ak ≤ a := by
    have := mul_le_mul_of_nonneg_left ht1 (by linarith : (0 : ℝ) ≤ Ak)
    rw [ha]; linarith
  have ha4t : 4 * t ≤ a := by
    rw [ha]; exact mul_le_mul_of_nonneg_right hAk4 (by linarith)
  have ha0 : 0 ≤ a := by linarith
  -- the image point `P`, beyond `x` in the direction of `x`, and its corners
  obtain ⟨ν, hν1, hXν⟩ := ib_unit_dir (by omega : 1 ≤ d) (cellPoint x)
  obtain ⟨P, hP⟩ : ∃ P : Space d, P = cellPoint x + a • ν := ⟨_, rfl⟩
  obtain ⟨w, q, hw0, hw1, hbar, hq⟩ := ib_corners P
  have hPnorm : ‖cellPoint x‖ + a ≤ ‖P‖ := by
    have h1 : inner ℝ P ν = ‖cellPoint x‖ + a := by
      rw [hP, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν1, hXν]
      ring
    have h2 := real_inner_le_norm P ν
    rw [hν1, mul_one] at h2
    linarith
  have hPX : ‖P - cellPoint x‖ = a := by
    rw [hP, add_sub_cancel_left, norm_smul, hν1, mul_one, Real.norm_of_nonneg ha0]
  -- every point of the ball of radius `L + 1` is much closer to `x` than to `P`
  have hgap : ∀ z : Cell d, ‖cellPoint z‖ ≤ L + 1 →
      ‖cellPoint (z - x)‖ ^ 2 + a ^ 2 / 2 ≤ ‖cellPoint z - P‖ ^ 2 := by
    intro z hz
    have e1 : cellPoint z - P = (cellPoint z - cellPoint x) - a • ν := by rw [hP]; abel
    have e2 : inner ℝ (cellPoint z - cellPoint x) ν ≤ t := by
      rw [inner_sub_left, hXν]
      have := real_inner_le_norm (cellPoint z) ν
      rw [hν1, mul_one] at this
      linarith
    rw [e1, norm_sub_sq_real, real_inner_smul_right, norm_smul, hν1, mul_one,
      Real.norm_of_nonneg ha0, ib_cellPoint_sub]
    have h1 := mul_le_mul_of_nonneg_left e2 ha0
    have h2 := mul_le_mul_of_nonneg_left ha4t ha0
    linarith
  -- the corners lie outside `A`
  have hqA : ∀ e, q e ∉ A := by
    intro e he
    have h1 := hAL _ he
    have h2 := hq e
    have h3 := norm_sub_norm_le P (cellPoint (q e))
    rw [norm_sub_rev] at h3
    linarith
  -- the comparison function is nonnegative on the outer boundary
  have hH : ∀ z ∈ (zd d).outerBoundary A,
      0 ≤ gfun d (z - x) - ∑ e, w e * gfun d (z - q e) := by
    intro z hz
    have hzL : ‖cellPoint z‖ < L + 1 := ib_outer_norm_lt hAL hz
    have hzx : z - x ≠ 0 := fun h => hz.1 (by rw [sub_eq_zero.mp h]; exact hx)
    have hg := hgap z hzL.le
    have hρa := (ib_half (norm_nonneg _) hg).1
    have hup := ib_image_upper hd hC1 hasy w q P hw0 hw1 hbar hq z (by linarith)
    rw [← hC2] at hup
    exact ib_boundary hd hC1 hC20 hK0 (by linarith) hKβ (by linarith) (ib_one_le_norm hzx)
      (norm_nonneg _) hg hup (fun h1 h2 => hS _ h1 (z - x) h2) (hasy (z - x) hzx)
  have hcmp := ib_gkill_le_image h6 h18 h21 hd A hA x hx w q hqA hH
  have hzero : y ∉ A → gkill d A x y = 0 := fun hy => (h21 d hd A hA).2.1 x y hy
  -- the distance from `y ∈ A` to the image point
  have hyfacts : y ∈ A → ∃ ρ : ℝ, ρ = ‖cellPoint y - P‖ ∧ a / 2 ≤ ρ ∧ r ≤ ρ ∧ ρ ≤ r + a := by
    intro hy
    have hg := hgap y (by linarith [hAL y hy])
    rw [← hr] at hg
    obtain ⟨h1, h2⟩ := ib_half (norm_nonneg _) hg
    refine ⟨_, rfl, h1, h2, ?_⟩
    rw [hr, ← hPX, ib_cellPoint_sub]
    calc ‖cellPoint y - P‖ = ‖(cellPoint y - cellPoint x) - (P - cellPoint x)‖ := by
          congr 1; abel
      _ ≤ ‖cellPoint y - cellPoint x‖ + ‖P - cellPoint x‖ := norm_sub_le _ _
  refine ⟨fun htr => ?_, fun hrt h3 => ?_, fun hrt hd2 => ?_⟩
  · -- far from the pole
    by_cases hy : y ∈ A
    · obtain ⟨ρ, hρ, hρa, hrρ, hρr⟩ := hyfacts hy
      have hyx : y - x ≠ 0 := by
        intro h
        have : r = 0 := by rw [hr, h, ib_cellPoint_zero, norm_zero]
        linarith
      have hlow := ib_image_lower hd hC1 hasy w q P hw0 hw1 hq y (by rw [← hρ]; linarith)
      rw [← hρ] at hlow
      have hgy := hasy (y - x) hyx
      rw [← hr] at hgy
      exact ib_far hd hC1 ht1 htr hrρ hρr ha (hcmp y hy) hgy hlow (by linarith)
    · rw [hzero hy]
      exact mul_nonneg (mul_nonneg hCnn (by linarith)) (Real.rpow_nonneg hr0 _)
  · -- near the pole, `d ≥ 3`
    by_cases hy : y ∈ A
    · have hsum : 0 ≤ ∑ e, w e * gfun d (y - q e) :=
        Finset.sum_nonneg fun e _ => mul_nonneg (hw0 e) (ib_pos3 h6 h18 h3 _).le
      have h1 := hcmp y hy
      have h2 := hCb h3 (y - x)
      rw [← hr] at h2
      have h4 : 0 ≤ (Ca + Cc) * (1 + r) ^ (2 - (d : ℝ)) :=
        mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
      linarith
    · rw [hzero hy]
      exact mul_nonneg hCnn (Real.rpow_nonneg (by linarith) _)
  · -- near the pole, in the plane
    have hℓ0 : 0 ≤ Real.log (2 * t / (1 + r)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    by_cases hy : y ∈ A
    · obtain ⟨ρ, hρ, hρa, hrρ, hρr⟩ := hyfacts hy
      have hlow := ib_image_lower hd hC1 hasy w q P hw0 hw1 hq y (by rw [← hρ]; linarith)
      rw [← hρ] at hlow
      refine ib_near2 (g0 := gfun d 0) hd2 hC1 (by linarith) ht1 hr0 hrt (by linarith) hρr ha
        (hcmp y hy) hlow (fun h => ?_) (fun h => ?_) (by linarith)
      · by_cases hyx : y - x = 0
        · rw [hyx]; exact le_abs_self _
        · have := ib_one_le_norm hyx
          rw [← hr] at this
          linarith
      · have hyx : y - x ≠ 0 := by
          intro h0
          apply h
          rw [hr, h0, ib_cellPoint_zero, norm_zero]
        have hgy := hasy (y - x) hyx
        rw [← hr] at hgy
        exact ⟨by rw [hr]; exact ib_one_le_norm hyx, hgy⟩
    · rw [hzero hy]
      exact mul_nonneg hCnn (by linarith)

end LaplacianGrowth.PeriodicBall
