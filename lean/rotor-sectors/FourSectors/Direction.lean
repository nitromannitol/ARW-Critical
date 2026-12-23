import FourSectors.Portion

/-!
The comparison in every direction with a rate: along the closed walk around the crossing portion the dual function does
not decrease, while its size says that it does.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

namespace DirectionAux

open PortionAux

/-! ### Lattice facts -/

theorem along_add (v x y : Z2) : along v (x + y) = along v x + along v y := by
  unfold along
  rw [← add_div]
  congr 1
  simp only [zdot, Pi.add_apply]
  push_cast
  ring

theorem across_add (v x y : Z2) : across v (x + y) = across v x + across v y := by
  unfold across
  rw [← add_div]
  congr 1
  simp only [Pi.add_apply]
  push_cast
  ring

theorem abs_along_le (v u : Z2) (hv : 0 < zdNorm v) : |along v u| ≤ zdNorm u ∧ |across v u| ≤ zdNorm u := by
  have h := along_sq_add v u hv
  constructor
  · refine abs_le_of_sq_le_sq ?_ (PortionAux.zdNorm_nonneg _)
    have := sq_nonneg (across v u)
    linarith
  · refine abs_le_of_sq_le_sq ?_ (PortionAux.zdNorm_nonneg _)
    have := sq_nonneg (along v u)
    linarith

theorem norm_step (d : Fin 4) : zdNorm (step d) = 1 := by
  rw [zdNorm, Fin.sum_univ_two]
  fin_cases d <;> simp [step]

theorem norm_corner (k δ : Fin 4) : zdNorm (corner k δ) ≤ 2 := by
  refine le_of_sq_le_sq ?_ zero_le_two
  rw [PortionAux.zdNorm_sq]
  have h : zdot (corner k δ) (corner k δ) ≤ 4 := by
    revert k δ
    decide
  have : (zdot (corner k δ) (corner k δ) : ℝ) ≤ 4 := by exact_mod_cast h
  linarith

theorem corner_succ (k δ : Fin 4) : corner k (δ + 1) = corner k δ + step (k + δ + 1) := by
  revert k δ
  decide

theorem step_opp (k : Fin 4) : step (k + 2) = -step k := by
  revert k
  decide

theorem step_opp' (k : Fin 4) : step (k + 3) = -step (k + 1) := by
  revert k
  decide

/-! ### The profile to first order -/

theorem prof_up {r s₁ s₂ : ℝ} (h1 : 0 < s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ r) :
    prof r s₁ - prof r s₂ ≤ (s₂ - s₁) * ((r - s₁) + (r - s₁) ^ 2 / (2 * s₁)) := by
  have hs2 : 0 < s₂ := h1.trans_le h12
  have hr : 0 < r := hs2.trans_le h2
  unfold prof
  rw [if_pos (h12.trans h2), if_pos h2]
  have hlog : Real.log (r / s₁) - Real.log (r / s₂) ≤ (s₂ - s₁) / s₁ := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s₂ / s₁ by positivity)
    have e : (s₂ - s₁) / s₁ = s₂ / s₁ - 1 := by field_simp
    rw [Real.log_div hr.ne' h1.ne', Real.log_div hr.ne' hs2.ne']
    rw [Real.log_div hs2.ne' h1.ne'] at h
    linarith
  have h3 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ r ^ 2 / 2 by positivity)
  have h4 : r ^ 2 / 2 * ((s₂ - s₁) / s₁) - (s₂ ^ 2 - s₁ ^ 2) / 4
      ≤ (s₂ - s₁) * ((r - s₁) + (r - s₁) ^ 2 / (2 * s₁)) := by
    have e : (s₂ - s₁) * ((r - s₁) + (r - s₁) ^ 2 / (2 * s₁))
        - (r ^ 2 / 2 * ((s₂ - s₁) / s₁) - (s₂ ^ 2 - s₁ ^ 2) / 4) = (s₂ - s₁) ^ 2 / 4 := by
      field_simp
      ring
    have := sq_nonneg (s₂ - s₁)
    linarith
  nlinarith [h3, h4]

theorem prof_lin {r m₁ m₂ B : ℝ} (hr : 0 < r) (h1 : r / 2 ≤ m₁) (h1' : m₁ ≤ r) (h2 : r / 2 ≤ m₂) (h2' : m₂ ≤ r)
    (hd : |m₂ - m₁| ≤ 1) (hB1 : r - m₁ ≤ B) (hB2 : r - m₂ ≤ B) :
    |prof r m₁ - prof r m₂ - (m₂ - m₁) * (r - m₁)| ≤ 1 + B ^ 2 / r := by
  have hsq : (m₂ - m₁) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hd
  have quad : ∀ m, r / 2 ≤ m → m ≤ r → r - m ≤ B → (r - m) ^ 2 / (2 * m) ≤ B ^ 2 / r := by
    intro m hm hm' hmB
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by linarith) hmB 2) hr (by linarith)
  have hB0 : 0 ≤ B ^ 2 / r := div_nonneg (sq_nonneg _) hr.le
  rw [abs_le]
  rcases le_total m₁ m₂ with h | h
  · have lo := prof_drop (r := r) (by linarith : 0 < m₁) h h2'
    have up := prof_up (r := r) (by linarith : 0 < m₁) h h2'
    have q := quad m₁ h1 h1' hB1
    have q0 : 0 ≤ (r - m₁) ^ 2 / (2 * m₁) := div_nonneg (sq_nonneg _) (by linarith)
    have hd1 : m₂ - m₁ ≤ 1 := (le_abs_self _).trans hd
    have h3 : (m₂ - m₁) * ((r - m₁) ^ 2 / (2 * m₁)) ≤ 1 * (B ^ 2 / r) := mul_le_mul hd1 q q0 zero_le_one
    constructor
    · have e : (m₂ - m₁) * (r - m₂) = (m₂ - m₁) * (r - m₁) - (m₂ - m₁) ^ 2 := by ring
      linarith
    · rw [mul_add] at up
      linarith
  · have lo := prof_drop (r := r) (by linarith : 0 < m₂) h h1'
    have up := prof_up (r := r) (by linarith : 0 < m₂) h h1'
    have q := quad m₂ h2 h2' hB2
    have q0 : 0 ≤ (r - m₂) ^ 2 / (2 * m₂) := div_nonneg (sq_nonneg _) (by linarith)
    have hd1 : m₁ - m₂ ≤ 1 := by
      have := (abs_le.1 hd).1
      linarith
    have h3 : (m₁ - m₂) * ((r - m₂) ^ 2 / (2 * m₂)) ≤ 1 * (B ^ 2 / r) := mul_le_mul hd1 q q0 zero_le_one
    constructor
    · rw [mul_add] at up
      have e : (m₁ - m₂) * (r - m₂) = -((m₂ - m₁) * (r - m₁)) + (m₂ - m₁) ^ 2 := by ring
      linarith
    · have e : (m₁ - m₂) * (r - m₁) = -((m₂ - m₁) * (r - m₁)) := by ring
      linarith

/-! ### The net current -/

theorem dep_approx (d : Fin 4) (m : ℤ) : |(dep d m : ℝ) - (m : ℝ) / 4| ≤ 3 / 4 := by
  have h : -3 ≤ 4 * dep d m - m ∧ 4 * dep d m - m ≤ 3 := by
    unfold dep
    fin_cases d <;> simp <;> omega
  have h1 : (-3 : ℝ) ≤ 4 * (dep d m : ℝ) - m := by exact_mod_cast h.1
  have h2 : 4 * (dep d m : ℝ) - m ≤ 3 := by exact_mod_cast h.2
  rw [abs_le]
  constructor <;> linarith

theorem netJ_approx (G : Agg) (d : Fin 4) (q : Z2) :
    |(netJ G d q : ℝ) - (G.U q - G.U (q + step d))| ≤ 3 / 2 := by
  have h1 := abs_le.1 (dep_approx d (G.v q))
  have h2 := abs_le.1 (dep_approx (d + 2) (G.v (q + step d)))
  unfold netJ Agg.U
  push_cast at h1 h2 ⊢
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The net current at a bounded translate of `y`, in terms of the depth and the direction at `y`. -/
theorem current (G : Agg) (CF C1 V H B : ℝ) (hCF : 0 ≤ CF) (hC1 : 0 ≤ C1) (hV : 0 ≤ V) (hH : H = Real.log G.r)
    (hH1 : 1 ≤ H)
    (hF : ∀ x y : Z2, G.r / 3 ≤ zdNorm x → zdNorm x ≤ 2 * G.r → G.r / 3 ≤ zdNorm y → zdNorm y ≤ 2 * G.r →
      |G.U x - G.U y - (prof G.r (zdNorm x) - prof G.r (zdNorm y))| ≤ CF * (1 + zdNorm (x - y) * Real.log G.r))
    (y w : Z2) (d : Fin 4) (hw : zdNorm w ≤ V) (hy1 : G.r - B + V + 1 ≤ zdNorm y) (hy2 : -(C1 + 2) * H ≤ G.r - zdNorm y)
    (hr8 : B ≤ G.r / 8) (hVr : 8 * V + 16 ≤ G.r) (hCr : (C1 + 2) * H ≤ G.r / 8) (hB0 : 0 ≤ B) (hBr : B ^ 2 ≤ (C1 + 3 + V) ^ 2 * (G.r * H)) :
    |(netJ G d (y - w) : ℝ) - (G.r - zdNorm y) * ((zdot y (step d) : ℝ) / zdNorm y)|
      ≤ (2 * CF + (C1 + 3 + V) ^ 2 + C1 + 2 * V + 7) * H := by
  set r := G.r with hr
  set q := y - w with hq
  set e := step d with he
  have hr0 : 0 < r := by linarith
  have hyu : zdNorm y ≤ r + (C1 + 2) * H := by linarith
  have hyl : r - B + V + 1 ≤ zdNorm y := hy1
  have hq1 : zdNorm y - V ≤ zdNorm q := by
    have := le_zdNorm_sub y w
    linarith
  have hq2 : zdNorm q ≤ zdNorm y + V := by
    have := zdNorm_sub_le y w
    linarith
  have hne : zdNorm e = 1 := norm_step d
  have hs1 : zdNorm q - 1 ≤ zdNorm (q + e) := by
    have h := le_zdNorm_sub q (-e)
    have e1 : q - -e = q + e := by abel
    have e2 : zdNorm (-e) = 1 := by
      have : zdNorm (-e) = zdNorm e := by
        unfold zdNorm
        simp
      rw [this, hne]
    rwa [e1, e2] at h
  have hs2 : zdNorm (q + e) ≤ zdNorm q + 1 := by
    have h := zdNorm_sub_le q (-e)
    have e1 : q - -e = q + e := by abel
    have e2 : zdNorm (-e) = 1 := by
      have : zdNorm (-e) = zdNorm e := by
        unfold zdNorm
        simp
      rw [this, hne]
    rwa [e1, e2] at h
  set s1 := zdNorm q with hs1d
  set s2 := zdNorm (q + e) with hs2d
  have hs1l : r / 2 + 1 ≤ s1 := by linarith
  have hd12 : |s2 - s1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  -- the current and the odometer
  have a1 := netJ_approx G d q
  have a2 : |G.U q - G.U (q + e) - (prof r s1 - prof r s2)| ≤ 2 * CF * H := by
    have h := hF q (q + e) (by linarith) (by linarith) (by linarith) (by linarith)
    have e1 : zdNorm (q - (q + e)) = 1 := by
      have : q - (q + e) = -e := by abel
      rw [this]
      have : zdNorm (-e) = zdNorm e := by
        unfold zdNorm
        simp
      rw [this, hne]
    rw [e1, one_mul, ← hH] at h
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_left (show 1 + H ≤ 2 * H by linarith) hCF
    linarith
  -- the profile
  set m1 := min s1 r with hm1
  set m2 := min s2 r with hm2
  have hprof : ∀ s, prof r s = prof r (min s r) := by
    intro s
    rcases le_total s r with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      unfold prof
      rw [if_pos le_rfl, div_self hr0.ne', Real.log_one]
      split_ifs with h'
      · have : s = r := le_antisymm h' h
        rw [this, div_self hr0.ne', Real.log_one]
      · ring
  have hdm : |m2 - m1| ≤ 1 := (abs_min_sub_min_le_max s2 r s1 r).trans (by simpa using hd12)
  have hB1 : r - m1 ≤ B := by
    rcases le_total s1 r with h | h
    · rw [hm1, min_eq_left h]
      linarith
    · rw [hm1, min_eq_right h]
      linarith
  have hB2 : r - m2 ≤ B := by
    rcases le_total s2 r with h | h
    · rw [hm2, min_eq_left h]
      linarith
    · rw [hm2, min_eq_right h]
      linarith
  have a3 : |prof r s1 - prof r s2 - (m2 - m1) * (r - m1)| ≤ 1 + (C1 + 3 + V) ^ 2 * H := by
    rw [hprof s1, hprof s2, ← hm1, ← hm2]
    refine (prof_lin hr0 (le_min (by linarith) (by linarith)) (min_le_right _ _)
      (le_min (by linarith) (by linarith)) (min_le_right _ _) hdm hB1 hB2).trans ?_
    have : B ^ 2 / r ≤ (C1 + 3 + V) ^ 2 * H := by
      rw [div_le_iff₀ hr0]
      have e : (C1 + 3 + V) ^ 2 * H * r = (C1 + 3 + V) ^ 2 * (r * H) := by ring
      linarith
    linarith
  -- removing the truncation
  set f := r - m1 with hf
  have hf0 : 0 ≤ f := sub_nonneg.2 (min_le_right _ _)
  have a4 : |(m2 - m1) * f - (s2 - s1) * f| ≤ 1 := by
    rcases le_or_gt s1 r with h | h
    · have e1 : m1 = s1 := min_eq_left h
      rcases le_or_gt s2 r with h' | h'
      · have e2 : m2 = s2 := min_eq_left h'
        rw [e1, e2, sub_self, abs_zero]
        exact zero_le_one
      · have e2 : m2 = r := min_eq_right h'.le
        have hf1 : f ≤ 1 := by
          rw [hf, e1]
          linarith [(abs_le.1 hd12).2]
        have : (m2 - m1) * f - (s2 - s1) * f = -((s2 - r) * f) := by
          rw [e1, e2]
          ring
        rw [this, abs_neg, abs_mul, abs_of_nonneg hf0, abs_of_nonneg (by linarith : 0 ≤ s2 - r)]
        refine mul_le_one₀ ?_ hf0 hf1
        have hfe : f = r - s1 := by rw [hf, e1]
        linarith [(abs_le.1 hd12).2]
    · have : f = 0 := by
        rw [hf, hm1, min_eq_right h.le, sub_self]
      rw [this, mul_zero, mul_zero, sub_self, abs_zero]
      exact zero_le_one
  -- the increment of the norm
  have hs10 : 0 < s1 := by linarith
  have hfB : f ≤ B := hB1
  have a5 : |(s2 - s1) * f - ((zdot q e : ℝ) / s1) * f| ≤ 1 := by
    have h : s2 ^ 2 = s1 ^ 2 + 2 * (zdot q e : ℝ) + 1 := by
      have he1 : (zdot e e : ℝ) = 1 := by
        rw [← PortionAux.zdNorm_sq, hne, one_pow]
      rw [← he1, hs2d, hs1d, PortionAux.zdNorm_sq, PortionAux.zdNorm_sq]
      simp only [zdot, Pi.add_apply]
      push_cast
      ring
    have e1 : (s2 - s1) - (zdot q e : ℝ) / s1 = (1 - (s2 - s1) ^ 2) / (2 * s1) := by
      field_simp
      linear_combination h
    have h1 : (s2 - s1) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hd12
    rw [← sub_mul, e1, abs_mul, abs_of_nonneg hf0, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * s1),
      abs_of_nonneg (by linarith : 0 ≤ 1 - (s2 - s1) ^ 2), div_mul_eq_mul_div, div_le_one (by linarith)]
    have h2 : (1 - (s2 - s1) ^ 2) * f ≤ 1 * f :=
      mul_le_mul_of_nonneg_right (by have := sq_nonneg (s2 - s1); linarith) hf0
    linarith
  -- moving the base point
  set sy := zdNorm y with hsy
  have hsy0 : 0 < sy := by linarith
  have hcoord : ∀ u : Z2, |(zdot u e : ℝ)| ≤ zdNorm u := by
    intro u
    have h0 := abs_coord_le u 0
    have h1 := abs_coord_le u 1
    rw [he]
    fin_cases d <;> simp [zdot, step, h0, h1]
  have hhat : |(zdot q e : ℝ) / s1 - (zdot y e : ℝ) / sy| ≤ 2 * V / s1 := by
    have e1 : (zdot q e : ℝ) - (zdot y e : ℝ) = -(zdot w e : ℝ) := by
      rw [hq]
      simp only [zdot, Pi.sub_apply]
      push_cast
      ring
    have e2 : (zdot q e : ℝ) / s1 - (zdot y e : ℝ) / sy
        = -(zdot w e : ℝ) / s1 + (zdot y e : ℝ) / sy * ((sy - s1) / s1) := by
      rw [← e1]
      field_simp
      ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    have h1 : |-(zdot w e : ℝ) / s1| ≤ V / s1 := by
      rw [abs_div, abs_neg, abs_of_pos hs10]
      exact div_le_div_of_nonneg_right ((hcoord w).trans hw) hs10.le
    have h2 : |(zdot y e : ℝ) / sy * ((sy - s1) / s1)| ≤ 1 * (V / s1) := by
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
      · rw [abs_div, abs_of_pos hsy0, div_le_one hsy0]
        exact hcoord y
      · rw [abs_div, abs_of_pos hs10]
        exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hs10.le
    have e3 : 2 * V / s1 = V / s1 + 1 * (V / s1) := by ring
    linarith
  have a6 : |((zdot q e : ℝ) / s1) * f - ((zdot y e : ℝ) / sy) * f| ≤ V / 2 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hf0]
    refine (mul_le_mul hhat hfB hf0 (div_nonneg (by linarith) hs10.le)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hs10]
    have h1 := mul_le_mul_of_nonneg_left (show B ≤ s1 / 4 by linarith) (show 0 ≤ 2 * V by linarith)
    have e1 : 2 * V * (s1 / 4) = V / 2 * s1 := by ring
    linarith
  have a7 : |((zdot y e : ℝ) / sy) * f - ((zdot y e : ℝ) / sy) * (r - sy)| ≤ V + (C1 + 2) * H := by
    rw [← mul_sub, abs_mul]
    have h1 : |(zdot y e : ℝ) / sy| ≤ 1 := by
      rw [abs_div, abs_of_pos hsy0, div_le_one hsy0]
      exact hcoord y
    have h2 : |f - (r - sy)| ≤ V + (C1 + 2) * H := by
      have hCH : 0 ≤ (C1 + 2) * H := mul_nonneg (by linarith) (by linarith)
      rw [abs_le]
      rcases le_total s1 r with h | h
      · have : f = r - s1 := by rw [hf, hm1, min_eq_left h]
        constructor <;> linarith
      · have : f = 0 := by rw [hf, hm1, min_eq_right h, sub_self]
        constructor <;> linarith
    refine (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  -- sum of the errors
  have total : |(netJ G d q : ℝ) - (r - sy) * ((zdot y e : ℝ) / sy)|
      ≤ 3 / 2 + 2 * CF * H + (1 + (C1 + 3 + V) ^ 2 * H) + 1 + 1 + V / 2 + (V + (C1 + 2) * H) := by
    have b1 := abs_le.1 a1
    have b2 := abs_le.1 a2
    have b3 := abs_le.1 a3
    have b4 := abs_le.1 a4
    have b5 := abs_le.1 a5
    have b6 := abs_le.1 a6
    have b7 := abs_le.1 a7
    have ec : (r - sy) * ((zdot y e : ℝ) / sy) = ((zdot y e : ℝ) / sy) * (r - sy) := mul_comm _ _
    rw [ec, abs_le]
    constructor
    · linarith only [b1.1, b2.1, b3.1, b4.1, b5.1, b6.1, b7.1]
    · linarith only [b1.2, b2.2, b3.2, b4.2, b5.2, b6.2, b7.2]
  refine total.trans ?_
  have h1 : V ≤ V * H := le_mul_of_one_le_right hV hH1
  have e1 : (2 * CF + (C1 + 3 + V) ^ 2 + C1 + 2 * V + 7) * H
      = 2 * CF * H + (C1 + 3 + V) ^ 2 * H + C1 * H + 2 * (V * H) + 7 * H := by ring
  have e2 : (C1 + 2) * H = C1 * H + 2 * H := by ring
  linarith

/-! ### The dual function -/

theorem list_sum_axis (k : Fin 4) (l : List (Fin 2)) :
    (l.map (axis k)).sum = (l.count 0 : ℤ) • axis k 0 + (l.count 1 : ℤ) • axis k 1 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · simp [add_smul]
      abel
    · simp [add_smul]
      abel

/-- Along a dual edge with the set of excess visits on its right the dual function does not decrease. -/
theorem edge_mono (hG : SignLemma) (G : Agg) (k : Fin 4) (l : List (Fin 2)) (v : Z2) (hv : (l.map (axis k)).sum = v)
    (p : Z2) (δ : Fin 4) (hin : p + corner k δ ∈ Dset G v) (hout : p + corner k (δ + 1) ∉ Dset G v)
    (hpre : Prefixes G k l (p + corner k δ)) :
    PsiSum G k l p ≤ PsiSum G k l (p + step (k + δ)) := by
  have a0 : axis k 0 = step k := rfl
  have a1 : axis k 1 = step (k + 1) := rfl
  have d0 : ∀ f : Z2 → ℤ, ∀ x, partialD k 0 f x = f (x - step (k + 1)) - f x := fun _ _ => rfl
  have d1 : ∀ f : Z2 → ℤ, ∀ x, partialD k 1 f x = f x - f (x - step k) := fun _ _ => rfl
  have i0 : (0 : Fin 4) + 1 = 1 := by decide
  have i1 : (1 : Fin 4) + 1 = 2 := by decide
  have i2 : (2 : Fin 4) + 1 = 3 := by decide
  have i3 : (3 : Fin 4) + 1 = 0 := by decide
  have c0 : corner k 0 = step k := rfl
  have c1 : corner k 1 = step k + step (k + 1) := rfl
  have c2 : corner k 2 = step (k + 1) := rfl
  have c3 : corner k 3 = 0 := rfl
  have hδ : δ = 0 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 := by omega
  rcases hδ with rfl | rfl | rfl | rfl
  · rw [i0, c1] at hout
    rw [c0] at hin hpre
    have e : p + step k + axis k 1 = p + (step k + step (k + 1)) := by rw [a1, add_assoc]
    have h := (hG G k l 1 (p + step k)).1 (hv ▸ hin) (by rw [hv, e]; exact hout) hpre
    rw [d1, add_sub_cancel_right] at h
    rw [add_zero]
    omega
  · rw [i1, c2] at hout
    rw [c1] at hin
    have e : p + step (k + 1) + axis k 0 = p + (step k + step (k + 1)) := by rw [a0]; abel
    have h := (hG G k l 0 (p + step (k + 1))).2 (by rw [hv]; exact hout) (by rw [hv, e]; exact hin)
    rw [d0, add_sub_cancel_right] at h
    omega
  · rw [i2, c3, add_zero] at hout
    rw [c2] at hin
    have h := (hG G k l 1 p).2 (by rw [hv]; exact hout) (by rw [hv, a1]; exact hin)
    rw [d1] at h
    have e : p + step (k + 2) = p - step k := by rw [step_opp, ← sub_eq_add_neg]
    rw [e]
    omega
  · rw [i3, c0] at hout
    rw [c3, add_zero] at hin hpre
    have h := (hG G k l 0 p).1 (hv ▸ hin) (by rw [hv, a0]; exact hout) hpre
    rw [d0] at h
    have e : p + step (k + 3) = p - step (k + 1) := by rw [step_opp', ← sub_eq_add_neg]
    rw [e]
    omega

/-- The size of the dual function, letter by letter. -/
theorem sum_approx (G : Agg) (k : Fin 4) (a b : ℕ) (y : Z2) (Y1 Y2 E : ℝ)
    (h : ∀ a' b' : ℕ, a' ≤ a → b' ≤ b → ∀ j : Fin 2,
      |(psiAt G k j (y - ((a' : ℤ) • axis k 0 + (b' : ℤ) • axis k 1)) : ℝ) - ![Y1, Y2] j| ≤ E) :
    ∀ (l : List (Fin 2)) (a' b' : ℕ), a' + l.count 0 ≤ a → b' + l.count 1 ≤ b →
      |(PsiSum G k l (y - ((a' : ℤ) • axis k 0 + (b' : ℤ) • axis k 1)) : ℝ)
        - ((l.count 0 : ℝ) * Y1 + (l.count 1 : ℝ) * Y2)| ≤ l.length * E := by
  intro l
  induction l with
  | nil => intro a' b' _ _; simp [PsiSum]
  | cons j l ih =>
    intro a' b' h0 h1
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · rw [List.count_cons_self] at h0 ⊢
      rw [List.count_cons_of_ne (by decide)] at h1 ⊢
      have e : y - ((a' : ℤ) • axis k 0 + (b' : ℤ) • axis k 1) - axis k 0
          = y - (((a' + 1 : ℕ) : ℤ) • axis k 0 + (b' : ℤ) • axis k 1) := by
        push_cast
        rw [add_smul, one_smul]
        abel
      have i := ih (a' + 1) b' (by omega) h1
      have j0 := h a' b' (by omega) (by omega) 0
      simp only [Matrix.cons_val_zero] at j0
      rw [PsiSum, e, List.length_cons]
      push_cast at i j0 ⊢
      have b1 := abs_le.1 i
      have b2 := abs_le.1 j0
      rw [abs_le]
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    · rw [List.count_cons_self] at h1 ⊢
      rw [List.count_cons_of_ne (by decide)] at h0 ⊢
      have e : y - ((a' : ℤ) • axis k 0 + (b' : ℤ) • axis k 1) - axis k 1
          = y - ((a' : ℤ) • axis k 0 + ((b' + 1 : ℕ) : ℤ) • axis k 1) := by
        push_cast
        rw [add_smul, one_smul]
        abel
      have i := ih a' (b' + 1) h0 (by omega)
      have j1 := h a' b' (by omega) (by omega) 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at j1
      rw [PsiSum, e, List.length_cons]
      push_cast at i j1 ⊢
      have b1 := abs_le.1 i
      have b2 := abs_le.1 j1
      rw [abs_le]
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-! ### A segment of a walk between two levels -/

theorem segment (f : ℕ → ℝ) (hf : ∀ m, |f (m + 1) - f m| ≤ 1) (i₁ j₁ : ℕ) (hij : i₁ ≤ j₁) (α β : ℝ)
    (hαβ : α < β) (h1 : f i₁ ≤ α) (h2 : β ≤ f j₁) :
    ∃ i j, i ≤ j ∧ α - 1 ≤ f i ∧ f i ≤ α ∧ β ≤ f j ∧ f j ≤ β + 1 ∧
      ∀ m, i ≤ m → m ≤ j → α - 1 ≤ f m ∧ f m ≤ β + 1 := by
  classical
  have hex : ∃ m, i₁ ≤ m ∧ β ≤ f m := ⟨j₁, hij, h2⟩
  set j := Nat.find hex with hj
  have hjs : i₁ ≤ j ∧ β ≤ f j := Nat.find_spec hex
  have hjmin : ∀ m, m < j → i₁ ≤ m → f m < β := by
    intro m hm hm1
    by_contra h
    exact Nat.find_min hex hm ⟨hm1, not_lt.1 h⟩
  set P : ℕ → Prop := fun m => i₁ ≤ m ∧ f m ≤ α with hP
  set i := Nat.findGreatest P j with hi
  have his : P i := Nat.findGreatest_spec hjs.1 ⟨le_rfl, h1⟩
  have hij' : i ≤ j := Nat.findGreatest_le j
  have himax : ∀ m, i < m → m ≤ j → α < f m := by
    intro m hm hmj
    by_contra h
    exact Nat.findGreatest_is_greatest hm hmj ⟨his.1.trans hm.le, not_lt.1 h⟩
  have hlt : i < j := by
    refine lt_of_le_of_ne hij' fun h => ?_
    have := his.2
    rw [h] at this
    linarith [hjs.2]
  have hfi : α - 1 ≤ f i := by
    have h3 := himax (i + 1) (Nat.lt_succ_self _) hlt
    have := (abs_le.1 (hf i)).2
    linarith
  have hfj : f j ≤ β + 1 := by
    have h3 := hjmin (j - 1) (by omega) (by have := his.1; omega)
    have h4 := (abs_le.1 (hf (j - 1))).2
    have e : j - 1 + 1 = j := by omega
    rw [e] at h4
    linarith
  refine ⟨i, j, hij', hfi, his.2, hjs.2, hfj, fun m hm1 hm2 => ?_⟩
  rcases eq_or_lt_of_le hm1 with rfl | hm1'
  · exact ⟨hfi, by linarith [his.2]⟩
  rcases eq_or_lt_of_le hm2 with rfl | hm2'
  · exact ⟨by linarith [hjs.2], hfj⟩
  have h3 := himax m hm1' hm2
  have h4 := hjmin m hm2' (by have := his.1; omega)
  exact ⟨by linarith, by linarith⟩

end DirectionAux

open PortionAux DirectionAux

set_option maxHeartbeats 1600000 in
theorem directionRate_of (hF : FineGradient) (hP : CrossingPortion) (hG : SignLemma) (hY : CycleLemma) :
    DirectionRate := by
  classical
  have key : ∀ n : ℕ, ∀ (k : Fin 4) (a b : ℕ), a + b = n → 1 ≤ n →
      DirectionRateAt ((a : ℤ) • axis k 0 + (b : ℤ) • axis k 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro k a b hn hn1
      set v := (a : ℤ) • axis k 0 + (b : ℤ) • axis k 1 with hv
      obtain ⟨lam, C1, r5, hC1, h5⟩ := hP k a b (by omega)
        (fun a' b' _ _ h3 h4 => IH (a' + b') (by omega) k a' b' rfl h4) v hv
      obtain ⟨CF, rF, hCF, hF'⟩ := hF
      have hvv : (zdot v v : ℝ) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
        rw [hv, (axis_coords k a b a b).1]
        push_cast
        ring
      have hV2 : zdNorm v ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by rw [PortionAux.zdNorm_sq, hvv]
      have hV1 : 1 ≤ zdNorm v := by
        have h : (1 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
          have : 1 ≤ a ^ 2 + b ^ 2 := by
            rcases Nat.eq_zero_or_pos a with h | h
            · have : 0 < b ^ 2 := pow_pos (by omega) 2
              omega
            · have : 0 < a ^ 2 := pow_pos h 2
              omega
          exact_mod_cast this
        rw [← hV2] at h
        exact (one_le_sq_iff₀ (PortionAux.zdNorm_nonneg v)).1 h
      have hV0 : 0 < zdNorm v := by linarith
      set V := zdNorm v with hVdef
      set E := 2 * CF + (C1 + 3 + V) ^ 2 + C1 + 2 * V + 7 + V with hE
      have hE0 : 0 < E := by
        have := sq_nonneg (C1 + 3 + V)
        linarith
      set N := (a : ℝ) + b with hN
      have hN0 : 0 ≤ N := by positivity
      set Lam := max lam 0 + 4 * N * E / V + 17 with hLam
      have hfrac : 0 ≤ 4 * N * E / V := div_nonneg (mul_nonneg (by linarith) hE0.le) hV0.le
      have hLam17 : 17 ≤ Lam := by
        have := le_max_right lam 0
        linarith
      have hLamlam : lam ≤ Lam := by
        have := le_max_left lam 0
        linarith
      set K := 64 * (C1 + 3 + V) ^ 2 + 8 * (C1 + 2) + 1 with hK
      have hK0 : 0 < K := by positivity
      obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ r, R ≤ r → K * Real.log r ≤ r := by
        have h := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < K⁻¹ by positivity)
        obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 h
        refine ⟨max R 1, fun r hr => ?_⟩
        have h1 : 1 ≤ r := (le_max_right _ _).trans hr
        have h2 := hR r ((le_max_left _ _).trans hr)
        rw [Real.norm_of_nonneg (Real.log_nonneg h1), id, Real.norm_of_nonneg (by linarith)] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 hK0.le
        rwa [← mul_assoc, mul_inv_cancel₀ hK0.ne', one_mul] at h3
      refine ⟨2 * V * Lam, max (max r5 rF) (max R (8 * V + 16)), mul_pos (by linarith) (by linarith), ?_⟩
      intro G hGr x0 hx0r hx0
      set r := G.r with hr
      have hr5 : r5 ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hGr)
      have hrF : rF ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hGr)
      have hrR : R ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hGr)
      have hrV : 8 * V + 16 ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hGr)
      have hr0 : 0 < r := by linarith
      set H := Real.log r with hH
      have hH1 : 1 ≤ H := by
        rw [hH, Real.le_log_iff_exp_le hr0]
        have := Real.exp_one_lt_d9
        linarith
      have hH0 : 0 < H := by linarith
      by_contra hcon
      rw [not_le, inner_toC] at hcon
      have hKH : K * H ≤ r := hR r hrR
      have hsmall : ∀ c : ℝ, c ≤ K → c * H ≤ r := fun c hc => (mul_le_mul_of_nonneg_right hc hH0.le).trans hKH
      have p1 : 0 ≤ 64 * (C1 + 3 + V) ^ 2 := by positivity
      have k1 : 64 * (C1 + 3 + V) ^ 2 * H ≤ r := hsmall _ (by rw [hK]; linarith)
      have k2 : 8 * (C1 + 2) * H ≤ r := hsmall _ (by rw [hK]; linarith)
      have hrH0 : 0 ≤ r * H := mul_nonneg hr0.le hH0.le
      set q := Real.sqrt (r * H) with hq
      have hq0 : 0 ≤ q := Real.sqrt_nonneg _
      have hq2 : q ^ 2 = r * H := Real.sq_sqrt hrH0
      have hHr : H ≤ r := by
        have := Real.log_le_sub_one_of_pos hr0
        linarith
      have hHq : H ≤ q := by
        refine le_of_sq_le_sq ?_ hq0
        rw [hq2, sq]
        exact mul_le_mul_of_nonneg_right hHr hH0.le
      have hq1 : 1 ≤ q := hH1.trans hHq
      -- the site far along the vector
      have hx0pos : 0 < zdNorm x0 := by linarith
      have hdot : ∀ u : Z2, (zdot u v : ℝ) = along v u * V := by
        intro u
        unfold along
        rw [← hVdef, div_mul_cancel₀ _ hV0.ne']
      have hfar : Lam * q ≤ along v x0 := by
        rw [lt_div_iff₀ hx0pos, hdot] at hcon
        have h1 : Real.sqrt (H / r) * r = q := by
          have e : r * H = H / r * r ^ 2 := by
            field_simp
          rw [hq, e, Real.sqrt_mul (div_nonneg hH0.le hr0.le), Real.sqrt_sq hr0.le]
        have h2 : 2 * V * Lam * Real.sqrt (H / r) * (r / 2) ≤ 2 * V * Lam * Real.sqrt (H / r) * zdNorm x0 := by
          refine mul_le_mul_of_nonneg_left hx0r (mul_nonneg (mul_nonneg (by linarith) (by linarith))
            (Real.sqrt_nonneg _))
        have e : 2 * V * Lam * Real.sqrt (H / r) * (r / 2) = Lam * (Real.sqrt (H / r) * r) * V := by ring
        rw [e, h1] at h2
        exact le_of_mul_le_mul_right (h2.trans hcon.le) hV0
      set t0 := along v x0 with ht0
      have ht00 : 0 ≤ t0 := le_trans (mul_nonneg (by linarith) hq0) hfar
      set T := Real.sqrt (t0 * q) with hT
      have hT0 : 0 ≤ T := Real.sqrt_nonneg _
      have hT2 : T ^ 2 = t0 * q := Real.sq_sqrt (mul_nonneg ht00 hq0)
      have hTlow : Lam * (r * H) ≤ T ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hfar hq0
        have e : Lam * (r * H) = Lam * q * q := by rw [mul_assoc, ← sq, hq2]
        rw [hT2, e]
        exact h
      have hrH : r ≤ r * H := le_mul_of_one_le_right hr0.le hH1
      have hTrH : r * H ≤ T ^ 2 := le_trans (le_mul_of_one_le_left hrH0 (by linarith)) hTlow
      have hqT : q ≤ T := le_of_sq_le_sq (hq2 ▸ hTrH) hT0
      have hT4 : 4 ≤ T := by
        have h : (4 : ℝ) ^ 2 ≤ T ^ 2 := le_trans (by norm_num; linarith) (hrH.trans hTrH)
        exact le_of_sq_le_sq h hT0
      have hlamx : lam * Real.sqrt (G.r * Real.log G.r) ≤ along v x0 := by
        rw [← hr, ← hH, ← hq, ← ht0]
        exact (mul_le_mul_of_nonneg_right hLamlam hq0).trans hfar
      obtain ⟨C, sig, l, hsig, hl0, hl1, hCD, hCconn, hCx, ⟨xa, hxaC, hxa⟩, ⟨xb, hxbC, hxb⟩, hbd⟩ :=
        h5 G hr5 x0 hx0 hx0r hlamx T (by rw [← hr, ← hH])
      rw [← hr, ← hH] at hCx
      have hsum : (l.map (axis k)).sum = v := by
        rw [list_sum_axis, hl0, hl1]
      -- the closed walk
      obtain ⟨xmax, hxmaxC, hmax⟩ := C.exists_max_image (along v) ⟨xa, hxaC⟩
      obtain ⟨xmin, hxminC, hmin⟩ := C.exists_min_image (along v) ⟨xa, hxaC⟩
      set t : Z2 →+ ℝ := AddMonoidHom.mk' (along v) (along_add v) with ht
      obtain ⟨p, hp, htp⟩ : ∃ p : Fin 4, (p = k ∨ p = k + 1) ∧ 0 < t (step p) := by
        have hz : ∀ (a' b' : ℕ), (zdot ((a' : ℤ) • axis k 0 + (b' : ℤ) • axis k 1) v : ℝ)
            = (a' : ℝ) * a + (b' : ℝ) * b := by
          intro a' b'
          rw [hv, (axis_coords k a' b' a b).1]
          push_cast
          ring
        rcases Nat.eq_zero_or_pos a with ha | ha
        · have hb : 0 < b := by omega
          refine ⟨k + 1, Or.inr rfl, ?_⟩
          have e : step (k + 1) = ((0 : ℕ) : ℤ) • axis k 0 + ((1 : ℕ) : ℤ) • axis k 1 := by
            simp [axis]
          change 0 < along v (step (k + 1))
          unfold along
          rw [← hVdef, e, hz]
          have : (0 : ℝ) < b := by exact_mod_cast hb
          exact div_pos (by simpa using this) hV0
        · refine ⟨k, Or.inl rfl, ?_⟩
          have e : step k = ((1 : ℕ) : ℤ) • axis k 0 + ((0 : ℕ) : ℤ) • axis k 1 := by
            simp [axis]
          change 0 < along v (step k)
          unfold along
          rw [← hVdef, e, hz]
          have : (0 : ℝ) < a := by exact_mod_cast ha
          exact div_pos (by simpa using this) hV0
      obtain ⟨m, w, hm0, hper, hsep, hnext, ⟨i1, hi1, -⟩, ⟨i2, hi2, -⟩⟩ :=
        hY k C hCconn t p hp htp xmax hxmaxC xmin hxminC (fun y hy => ⟨hmin y hy, hmax y hy⟩)
      set τ : ℕ → ℝ := fun i => along v (w i).1 with hτ
      have hτstep : ∀ i, |τ (i + 1) - τ i| ≤ 1 := by
        intro i
        simp only [hτ]
        rw [hnext i, along_add, add_sub_cancel_left]
        exact (abs_along_le v _ (hVdef ▸ hV0)).1.trans_eq (norm_step _)
      have hcor : ∀ i, |along v (corner k (w i).2)| ≤ 2 := fun i =>
        (abs_along_le v _ (hVdef ▸ hV0)).1.trans (norm_corner _ _)
      have hmono : ∀ i j, i ≤ j → (∀ e, i ≤ e → e ≤ j → 2 * T - 1 ≤ τ e ∧ τ e ≤ 3 * T + 1) →
          PsiSum G k l (w i).1 ≤ PsiSum G k l (w j).1 := by
        intro i j hij
        induction j, hij using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ j hij ih =>
          intro hband
          refine (ih fun e h1 h2 => hband e h1 (by omega)).trans ?_
          have hb := hband j hij (by omega)
          have hs := hsep j
          set x := (w j).1 + corner k (w j).2 with hx
          set z := (w j).1 + corner k ((w j).2 + 1) with hz
          have hxC : x ∈ C := hs.1
          have hzC : z ∉ C := hs.2
          have hadj : z = x + step (k + (w j).2 + 1) := by
            rw [hz, hx, add_assoc, corner_succ]
          have htx : |along v x - τ j| ≤ 2 := by
            rw [hx, along_add, add_sub_cancel_left]
            exact hcor j
          have htz : |along v z - along v x| ≤ 1 := by
            rw [hadj, along_add, add_sub_cancel_left]
            exact (abs_along_le v _ (hVdef ▸ hV0)).1.trans_eq (norm_step _)
          have b1 := abs_le.1 htx
          have b2 := abs_le.1 htz
          have hzD : z ∉ Dset G v := by
            rw [hadj]
            refine hbd x hxC _ (hadj ▸ hzC) ?_ ?_
            · rw [← hadj]
              linarith [b1.1, b2.1, hb.1]
            · rw [← hadj]
              linarith [b1.2, b2.2, hb.2]
          rw [hnext j]
          exact edge_mono hG G k l v hsum (w j).1 (w j).2 (hCD hxC) hzD (hCx x hxC).2.2.2.2.2
      -- the two segments
      have hwper : ∀ (c i : ℕ), w (i + c * m) = w i := by
        intro c
        induction c with
        | zero => simp
        | succ c ih =>
          intro i
          rw [Nat.succ_mul, ← add_assoc, hper, ih]
      have htop : 3 * T ≤ τ i1 := by
        have h1 : along v xmax = τ i1 + along v (corner k (w i1).2) := by
          rw [← hi1, along_add]
        have h2 := hmax xa hxaC
        have h3 := (abs_le.1 (hcor i1)).2
        linarith
      have hbot : τ i2 ≤ 2 * T := by
        have h1 : along v xmin = τ i2 + along v (corner k (w i2).2) := by
          rw [← hi2, along_add]
        have h2 := hmin xb hxbC
        have h3 := (abs_le.1 (hcor i2)).1
        linarith
      have hper_le : ∀ c i : ℕ, c ≤ i + c * m := by
        intro c i
        have := Nat.le_mul_of_pos_right c hm0
        omega
      -- the size of the dual function on the walk
      set Q : ℕ → ℝ := fun i => r * (sig * across v (w i).1) / zdNorm (w i).1 with hQ
      have hsabs : |sig| = 1 := by rcases hsig with h | h <;> simp [h]
      have hM : C1 * r * H / T ≤ C1 * q := by
        rw [div_le_iff₀ (by linarith)]
        have h1 : r * H ≤ q * T := by
          rw [← hq2, sq]
          exact mul_le_mul_of_nonneg_left hqT hq0
        have h2 := mul_le_mul_of_nonneg_left h1 hC1.le
        have e1 : C1 * r * H = C1 * (r * H) := by ring
        have e2 : C1 * q * T = C1 * (q * T) := by ring
        linarith
      set B := (C1 + 3 + V) * q with hB
      have hB0 : 0 ≤ B := mul_nonneg (by linarith) hq0
      have hBr8 : B ≤ r / 8 := by
        refine le_of_sq_le_sq ?_ (by linarith)
        have e : B ^ 2 = (C1 + 3 + V) ^ 2 * (r * H) := by rw [hB, mul_pow, hq2]
        have h := mul_le_mul_of_nonneg_left k1 (show 0 ≤ r / 64 by linarith)
        have e1 : r / 64 * (64 * (C1 + 3 + V) ^ 2 * H) = (C1 + 3 + V) ^ 2 * (r * H) := by ring
        have e2 : r / 64 * r = (r / 8) ^ 2 := by ring
        linarith
      have hBsq : B ^ 2 ≤ (C1 + 3 + V) ^ 2 * (r * H) := by rw [hB, mul_pow, hq2]
      have hCH : (C1 + 2) * H ≤ r / 8 := by
        have e : 8 * (C1 + 2) * H = 8 * ((C1 + 2) * H) := by ring
        linarith
      have label : ∀ i, r - B + V + 1 ≤ zdNorm (w i).1 ∧ -(C1 + 2) * H ≤ r - zdNorm (w i).1 ∧
          r / 4 ≤ sig * across v (w i).1 := by
        intro i
        have hxC : (w i).1 + corner k (w i).2 ∈ C := (hsep i).1
        have h := hCx _ hxC
        have hc := norm_corner k (w i).2
        have hy1 : zdNorm ((w i).1 + corner k (w i).2) ≤ zdNorm (w i).1 + 2 := by
          have h1 := zdNorm_sub_le (w i).1 (-corner k (w i).2)
          have e1 : (w i).1 - -corner k (w i).2 = (w i).1 + corner k (w i).2 := by abel
          have e2 : zdNorm (-corner k (w i).2) = zdNorm (corner k (w i).2) := by
            unfold zdNorm
            simp
          rw [e1, e2] at h1
          linarith
        have hy2 : zdNorm (w i).1 ≤ zdNorm ((w i).1 + corner k (w i).2) + 2 := by
          have h1 := zdNorm_sub_le ((w i).1 + corner k (w i).2) (corner k (w i).2)
          rw [add_sub_cancel_right] at h1
          linarith
        refine ⟨?_, ?_, ?_⟩
        · have h1 := h.2.2.2.1
          have h2 : C1 * q + V + 1 + 2 ≤ B := by
            have h3 : V ≤ V * q := le_mul_of_one_le_right hV0.le hq1
            have e : B = C1 * q + 3 * q + V * q := by
              rw [hB]
              ring
            linarith
          linarith
        · have h1 := h.2.2.1
          have e : -(C1 + 2) * H = -(C1 * H) - 2 * H := by ring
          linarith
        · have h1 := h.2.2.2.2.1
          rw [across_add, mul_add] at h1
          have h2 : |sig * across v (corner k (w i).2)| ≤ 2 := by
            rw [abs_mul, hsabs, one_mul]
            exact (abs_along_le v _ (hVdef ▸ hV0)).2.trans hc
          have h3 := (abs_le.1 h2).2
          linarith
      have size : ∀ i, |sig * (PsiSum G k l (w i).1 : ℝ) - V * Q i| ≤ N * (E * H) := by
        intro i
        set y := (w i).1 with hy
        obtain ⟨l1, l2, l3⟩ := label i
        rw [← hy] at l1 l2 l3
        have hyr : r / 2 ≤ zdNorm y := by linarith
        have hy0 : 0 < zdNorm y := by linarith
        set Y1 := r / zdNorm y * (zdot y (axis k 1) : ℝ) with hY1
        set Y2 := -(r / zdNorm y * (zdot y (axis k 0) : ℝ)) with hY2
        have hpsi : ∀ a' b' : ℕ, a' ≤ a → b' ≤ b → ∀ j : Fin 2,
            |(psiAt G k j (y - ((a' : ℤ) • axis k 0 + (b' : ℤ) • axis k 1)) : ℝ) - ![Y1, Y2] j| ≤ E * H := by
          intro a' b' ha' hb' j
          set u := (a' : ℤ) • axis k 0 + (b' : ℤ) • axis k 1 with hu
          have huV : zdNorm u ≤ V := by
            have h : zdNorm u ^ 2 = (a' : ℝ) ^ 2 + (b' : ℝ) ^ 2 := by
              rw [PortionAux.zdNorm_sq, hu, (axis_coords k a' b' a' b').1]
              push_cast
              ring
            refine le_of_sq_le_sq ?_ hV0.le
            rw [h, hV2]
            exact add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ha') 2)
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hb') 2)
          have cur : ∀ d : Fin 4, |(netJ G d (y - u) : ℝ) - (r - zdNorm y) * ((zdot y (step d) : ℝ) / zdNorm y)|
              ≤ (2 * CF + (C1 + 3 + V) ^ 2 + C1 + 2 * V + 7) * H := fun d =>
            current G CF C1 V H B hCF.le hC1.le hV0.le (by rw [← hr]) hH1 (hF' G hrF).1 y u d huV
              (by rw [← hr]; exact l1) (by rw [← hr]; exact l2) (by rw [← hr]; exact hBr8)
              (by rw [← hr]; exact hrV) (by rw [← hr]; exact hCH) hB0 (by rw [← hr]; exact hBsq)
          have coord : ∀ d : Fin 4, |(zdot u (step d) : ℝ)| ≤ V * H := by
            intro d
            have h0 := (abs_coord_le u 0).trans huV
            have h1 := (abs_coord_le u 1).trans huV
            have : |(zdot u (step d) : ℝ)| ≤ V := by
              fin_cases d <;> simp [zdot, step, h0, h1]
            exact this.trans (le_mul_of_one_le_right hV0.le hH1)
          have shift : ∀ d : Fin 4, (zdot (y - u) (step d) : ℝ) = zdot y (step d) - zdot u (step d) := by
            intro d
            simp only [zdot, Pi.sub_apply]
            push_cast
            ring
          have full : ∀ z : ℝ, z + (r - zdNorm y) * (z / zdNorm y) = r / zdNorm y * z := by
            intro z
            field_simp
            ring
          have eE : E * H = (2 * CF + (C1 + 3 + V) ^ 2 + C1 + 2 * V + 7) * H + V * H := by
            rw [hE]
            ring
          have hj : j = 0 ∨ j = 1 := by omega
          rcases hj with rfl | rfl
          · have e : psiAt G k 0 (y - u) = zdot (y - u) (axis k 1) + netJ G (k + 1) (y - u) := rfl
            have a1 : axis k 1 = step (k + 1) := rfl
            have b1 := abs_le.1 (cur (k + 1))
            have b2 := abs_le.1 (coord (k + 1))
            have f1 := full (zdot y (step (k + 1)))
            simp only [Matrix.cons_val_zero]
            rw [e, a1, Int.cast_add, shift, hY1, a1, ← f1, eE, abs_le]
            constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
          · have e : psiAt G k 1 (y - u) = -zdot (y - u) (axis k 0) - netJ G k (y - u) := rfl
            have a0 : axis k 0 = step k := rfl
            have b1 := abs_le.1 (cur k)
            have b2 := abs_le.1 (coord k)
            have f1 := full (zdot y (step k))
            simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
            rw [e, a0, Int.cast_sub, Int.cast_neg, shift, hY2, a0, ← f1, eE, abs_le]
            constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
        have h := sum_approx G k a b y Y1 Y2 (E * H) hpsi l 0 0 (by omega) (by omega)
        have e0 : y - (((0 : ℕ) : ℤ) • axis k 0 + ((0 : ℕ) : ℤ) • axis k 1) = y := by simp
        have hlen : l.length = a + b := by
          have h2 : ∀ l : List (Fin 2), l.length = l.count 0 + l.count 1 := by
            intro l
            induction l with
            | nil => simp
            | cons j l ih =>
              have hj : j = 0 ∨ j = 1 := by omega
              rcases hj with rfl | rfl <;> simp [ih] <;> omega
          rw [h2, hl0, hl1]
        rw [e0, hl0, hl1, hlen, Nat.cast_add, ← hN] at h
        have hdet : (a : ℝ) * (zdot y (axis k 1) : ℝ) - b * (zdot y (axis k 0) : ℝ) = across v y * V := by
          have h1 : (det v y : ℤ) = a * zdot y (axis k 1) - b * zdot y (axis k 0) := by
            have a0 : axis k 0 = step k := rfl
            have a1 : axis k 1 = step (k + 1) := rfl
            rw [hv, a0, a1]
            have i0 : (0 : Fin 4) + 1 = 1 := by decide
            have i1 : (1 : Fin 4) + 1 = 2 := by decide
            have i2 : (2 : Fin 4) + 1 = 3 := by decide
            have i3 : (3 : Fin 4) + 1 = 0 := by decide
            have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
            rcases hk with rfl | rfl | rfl | rfl
            all_goals
              simp only [i0, i1, i2, i3]
              simp [det, zdot, step]
              try ring
          have h2 : across v y = (det v y : ℝ) / zdNorm v := rfl
          rw [h2, ← hVdef, div_mul_cancel₀ _ hV0.ne', h1]
          push_cast
          ring
        have hmain : (a : ℝ) * Y1 + b * Y2 = r / zdNorm y * (across v y * V) := by
          rw [← hdet, hY1, hY2]
          ring
        rw [hmain] at h
        have e1 : sig * (PsiSum G k l y : ℝ) - V * Q i
            = sig * ((PsiSum G k l y : ℝ) - r / zdNorm y * (across v y * V)) := by
          simp only [hQ, ← hy]
          ring
        rw [e1, abs_mul, hsabs, one_mul]
        exact h
      -- the decrease
      have drop : ∀ i1 i2 : ℕ, 2 * T - 1 ≤ τ i1 → τ i1 ≤ 2 * T → 3 * T ≤ τ i2 → τ i2 ≤ 3 * T + 1 →
          T ^ 2 / (2 * r) ≤ Q i1 - Q i2 := by
        intro i j h1 h2 h3 h4
        have bounds : ∀ e, 7 * r / 8 ≤ zdNorm (w e).1 ∧ zdNorm (w e).1 ≤ 9 * r / 8 ∧ 0 ≤ Q e ∧ Q e ≤ r ∧
            Q e ^ 2 = r ^ 2 - r ^ 2 * τ e ^ 2 / zdNorm (w e).1 ^ 2 := by
          intro e
          obtain ⟨l1, l2, l3⟩ := label e
          have hy0 : 0 < zdNorm (w e).1 := by linarith
          have hu : zdNorm (w e).1 ≤ 9 * r / 8 := by linarith
          have hl : 7 * r / 8 ≤ zdNorm (w e).1 := by linarith
          have hs0 : 0 ≤ sig * across v (w e).1 := by linarith
          have hs1 : sig * across v (w e).1 ≤ zdNorm (w e).1 := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul, hsabs, one_mul]
            exact (abs_along_le v _ (hVdef ▸ hV0)).2
          refine ⟨hl, hu, div_nonneg (mul_nonneg hr0.le hs0) hy0.le, ?_, ?_⟩
          · simp only [hQ]
            rw [div_le_iff₀ hy0]
            exact mul_le_mul_of_nonneg_left hs1 hr0.le
          · have h := along_sq_add v (w e).1 (hVdef ▸ hV0)
            have hsig2 : sig ^ 2 = 1 := by rw [← sq_abs, hsabs, one_pow]
            simp only [hQ, hτ]
            rw [div_pow, mul_pow, mul_pow, hsig2, one_mul]
            have e1 : across v (w e).1 ^ 2 = zdNorm (w e).1 ^ 2 - along v (w e).1 ^ 2 := by linarith
            rw [e1]
            field_simp
        obtain ⟨il, iu, iq0, iqr, iq⟩ := bounds i
        obtain ⟨jl, ju, jq0, jqr, jq⟩ := bounds j
        have hi0 : 0 < zdNorm (w i).1 := by linarith
        have hj0 : 0 < zdNorm (w j).1 := by linarith
        have A1 : r ^ 2 * τ i ^ 2 / zdNorm (w i).1 ^ 2 ≤ 256 / 49 * T ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          have x1 : τ i ^ 2 ≤ (2 * T) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
          have x2 : (7 * r / 8) ^ 2 ≤ zdNorm (w i).1 ^ 2 := pow_le_pow_left₀ (by linarith) il 2
          have x3 := mul_le_mul_of_nonneg_left x1 (sq_nonneg r)
          have x4 := mul_le_mul_of_nonneg_left x2 (show 0 ≤ 256 / 49 * T ^ 2 by positivity)
          have e : r ^ 2 * (2 * T) ^ 2 = 256 / 49 * T ^ 2 * (7 * r / 8) ^ 2 := by ring
          linarith
        have A2 : 64 / 9 * T ^ 2 ≤ r ^ 2 * τ j ^ 2 / zdNorm (w j).1 ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have x1 : (3 * T) ^ 2 ≤ τ j ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
          have x2 : zdNorm (w j).1 ^ 2 ≤ (9 * r / 8) ^ 2 := pow_le_pow_left₀ hj0.le ju 2
          have x3 := mul_le_mul_of_nonneg_left x1 (sq_nonneg r)
          have x4 := mul_le_mul_of_nonneg_left x2 (show 0 ≤ 64 / 9 * T ^ 2 by positivity)
          have e : r ^ 2 * (3 * T) ^ 2 = 64 / 9 * T ^ 2 * (9 * r / 8) ^ 2 := by ring
          linarith
        have hdiff : T ^ 2 ≤ (Q i - Q j) * (Q i + Q j) := by
          have e : (Q i - Q j) * (Q i + Q j) = Q i ^ 2 - Q j ^ 2 := by ring
          rw [e, iq, jq]
          have := sq_nonneg T
          linarith
        have hsum0 : 0 ≤ Q i + Q j := by linarith
        have hpos : 0 ≤ Q i - Q j := by
          by_contra hc
          have h5 : (Q i - Q j) * (Q i + Q j) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hsum0
          have h6 : 0 < T ^ 2 := by
            have : (0 : ℝ) < T := by linarith
            positivity
          linarith
        rw [div_le_iff₀ (by linarith)]
        exact hdiff.trans (mul_le_mul_of_nonneg_left (by linarith) hpos)
      -- conclusion
      have final : ∀ i j : ℕ, 2 * T - 1 ≤ τ i → τ i ≤ 2 * T → 3 * T ≤ τ j → τ j ≤ 3 * T + 1 →
          sig * (PsiSum G k l (w i).1 : ℝ) ≤ sig * (PsiSum G k l (w j).1 : ℝ) → False := by
        intro i j h1 h2 h3 h4 hle
        have hd := drop i j h1 h2 h3 h4
        have s1 := (abs_le.1 (size i)).1
        have s2 := (abs_le.1 (size j)).2
        have h6 : Lam * H / 2 ≤ T ^ 2 / (2 * r) := by
          rw [le_div_iff₀ (by linarith)]
          have e : Lam * H / 2 * (2 * r) = Lam * (r * H) := by ring
          linarith
        have h7 := mul_le_mul_of_nonneg_left (h6.trans hd) hV0.le
        have h8 : V * (Q i - Q j) ≤ 2 * (N * (E * H)) := by
          rw [mul_sub]
          linarith
        have h9 : V * Lam * H ≤ 4 * N * E * H := by
          have e1 : V * (Lam * H / 2) = V * Lam * H / 2 := by ring
          have e2 : 2 * (N * (E * H)) = 4 * N * E * H / 2 := by ring
          linarith
        have h10 : V * Lam ≤ 4 * N * E := le_of_mul_le_mul_right h9 hH0
        have h11 : V * (4 * N * E / V) = 4 * N * E := by
          rw [mul_div_cancel₀ _ hV0.ne']
        have h12 : 4 * N * E / V + 17 ≤ Lam := by
          have := le_max_right lam 0
          linarith
        have h13 := mul_le_mul_of_nonneg_left h12 hV0.le
        rw [mul_add, h11] at h13
        linarith
      rcases hsig with h | h
      · -- the rising segment
        obtain ⟨i, j, hij, a1, a2, a3, a4, hband⟩ := segment τ hτstep i2 (i1 + (i2 + 1) * m)
          (by have := hper_le (i2 + 1) i1; omega) (2 * T) (3 * T) (by linarith) hbot
          (by simp only [hτ, hwper]; exact htop)
        refine final i j a1 a2 a3 a4 ?_
        rw [h, one_mul, one_mul]
        exact_mod_cast hmono i j hij hband
      · -- the falling segment
        obtain ⟨i, j, hij, a1, a2, a3, a4, hband⟩ := segment (fun e => -τ e)
          (fun e => by rw [neg_sub_neg, abs_sub_comm]; exact hτstep e) i1 (i2 + (i1 + 1) * m)
          (by have := hper_le (i1 + 1) i2; omega) (-(3 * T)) (-(2 * T)) (by linarith) (by linarith)
          (by simp only [hτ, hwper]; exact neg_le_neg hbot)
        refine final j i (by linarith) (by linarith) (by linarith) (by linarith) ?_
        rw [h, neg_one_mul, neg_one_mul, neg_le_neg_iff]
        exact_mod_cast hmono i j hij fun e h1 h2 => by
          have := hband e h1 h2
          exact ⟨by linarith [this.2], by linarith [this.1]⟩
  intro v hv
  obtain ⟨k, a, b, hab⟩ : ∃ (k : Fin 4) (a b : ℕ), v = (a : ℤ) • axis k 0 + (b : ℤ) • axis k 1 := by
    have mk : ∀ (k : Fin 4) (p q : ℤ), 0 ≤ p → 0 ≤ q → v = p • step k + q • step (k + 1) →
        ∃ (k : Fin 4) (a b : ℕ), v = (a : ℤ) • axis k 0 + (b : ℤ) • axis k 1 := by
      intro k p q hp hq h
      refine ⟨k, p.toNat, q.toNat, ?_⟩
      rw [Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hq]
      exact h
    have i0 : (0 : Fin 4) + 1 = 1 := by decide
    have i1 : (1 : Fin 4) + 1 = 2 := by decide
    have i2 : (2 : Fin 4) + 1 = 3 := by decide
    have i3 : (3 : Fin 4) + 1 = 0 := by decide
    rcases le_total 0 (v 0) with h0 | h0 <;> rcases le_total 0 (v 1) with h1 | h1
    · refine mk 0 (v 0) (v 1) h0 h1 ?_
      funext i
      fin_cases i <;> simp [step]
    · refine mk 3 (-v 1) (v 0) (by omega) h0 ?_
      rw [i3]
      funext i
      fin_cases i <;> simp [step]
    · refine mk 1 (v 1) (-v 0) h1 (by omega) ?_
      rw [i1]
      funext i
      fin_cases i <;> simp [step]
    · refine mk 2 (-v 0) (-v 1) (by omega) (by omega) ?_
      rw [i2]
      funext i
      fin_cases i <;> simp [step]
  have hn : 1 ≤ a + b := by
    by_contra h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    exact hv (by rw [hab, ha, hb]; simp)
  rw [hab]
  exact key (a + b) k a b rfl hn

end AlignedRotor.FourSectors
