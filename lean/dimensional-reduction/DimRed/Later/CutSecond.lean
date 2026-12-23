module

public import DimRed.Later.CutoffFacts
public import DimRed.Later.SecondDiffBound

@[expose] public section

/-! Second differences of the cut-off kernel in the transition region and outside. -/

namespace DimRed.Later

theorem cutSecond_holds : CutoffFacts → SecondDiffBound → CutSecond := by
  intro cf sdb
  obtain ⟨C, hC⟩ := cf
  have hC0 : 0 ≤ C := by
    obtain ⟨_, _, _, χ', χ'', _, _, hb⟩ := hC 1 le_rfl
    have := (abs_nonneg _).trans (hb 0).1
    simpa using this
  refine ⟨128 * C + 192, fun L hL s z hs hz hr => ?_⟩
  obtain ⟨range, -, -, χ', χ'', d1, d2, bd⟩ := hC L (le_trans (by norm_num) hL)
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
  set a : ℝ → ℝ := fun t => (s : ℝ) + t with ha
  set q : ℝ → ℝ := fun t => a t ^ 2 + (z : ℝ) ^ 2 with hq
  set ρ : ℝ → ℝ := fun t => Real.sqrt (q t) with hρ
  have qpos : ∀ t, 0 < q t := fun t => by
    have : (0 : ℝ) < (z : ℝ) ^ 2 := by positivity
    have := sq_nonneg (a t)
    simp only [hq]; linarith
  have ρpos : ∀ t, 0 < ρ t := fun t => Real.sqrt_pos.2 (qpos t)
  have ρsq : ∀ t, ρ t ^ 2 = q t := fun t => Real.sq_sqrt (qpos t).le
  have q4 : ∀ t, q t = ρ t ^ 2 := fun t => (ρsq t).symm
  -- the radius stays at least `L / 2`
  have far : ∀ t : ℝ, |t| ≤ 1 → (L : ℝ) / 2 ≤ ρ t := by
    intro t ht
    set r : ℝ := Real.sqrt ((s : ℝ) ^ 2 + (z : ℝ) ^ 2) with hrdef
    have r2 : r ^ 2 = (s : ℝ) ^ 2 + (z : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
    have r0 : 0 ≤ r := Real.sqrt_nonneg _
    have rL : (L : ℝ) - 1 < r := by
      have : ((L : ℝ) - 1) ^ 2 < r ^ 2 := by rw [r2]; exact hr
      exact lt_of_pow_lt_pow_left₀ 2 r0 this
    have sr : (s : ℝ) ≤ r := by
      have : (s : ℝ) ^ 2 ≤ r ^ 2 := by rw [r2]; nlinarith
      exact le_of_pow_le_pow_left₀ two_ne_zero r0 this
    have key : (r - |t|) ^ 2 ≤ q t := by
      have h1 : -(s : ℝ) * |t| ≤ s * t := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le t) (by linarith : (0 : ℝ) ≤ s)
        linarith
      have h2 : (s : ℝ) * |t| ≤ r * |t| := mul_le_mul_of_nonneg_right sr (abs_nonneg t)
      have h3 := sq_abs t
      simp only [hq, ha]
      nlinarith
    have : abs (r - |t|) ≤ ρ t := Real.abs_le_sqrt key
    have := (le_abs_self _).trans this
    linarith
  set k : ℝ → ℝ := fun t => a t * z / q t ^ 2 with hk
  set k1 : ℝ → ℝ := fun t => (z : ℝ) * ((z : ℝ) ^ 2 - 3 * a t ^ 2) / q t ^ 3 with hk1
  set k2 : ℝ → ℝ := fun t => 12 * a t * z * (a t ^ 2 - (z : ℝ) ^ 2) / q t ^ 4 with hk2
  have da : ∀ t, HasDerivAt a 1 t := fun t => (hasDerivAt_id t).const_add (s : ℝ)
  have dq : ∀ t, HasDerivAt q (2 * a t) t := fun t =>
    (((da t).pow 2).add_const ((z : ℝ) ^ 2)).congr_deriv (by push_cast; ring)
  have dρ : ∀ t, HasDerivAt ρ (a t / ρ t) t := fun t => by
    refine ((dq t).sqrt (qpos t).ne').congr_deriv ?_
    show 2 * a t / (2 * ρ t) = a t / ρ t
    rw [mul_div_mul_left _ _ (two_ne_zero)]
  have dρ' : ∀ t, HasDerivAt (fun x => a x / ρ x) ((z : ℝ) ^ 2 / ρ t ^ 3) t := fun t => by
    refine ((da t).div (dρ t) (ρpos t).ne').congr_deriv ?_
    have h := (ρpos t).ne'
    have e : (z : ℝ) ^ 2 = ρ t ^ 2 - a t ^ 2 := by rw [ρsq]; simp only [hq]; ring
    rw [e]; field_simp
  have dk : ∀ t, HasDerivAt k (k1 t) t := fun t => by
    have hne := (qpos t).ne'
    refine (((da t).mul_const (z : ℝ)).div ((dq t).pow 2) (pow_ne_zero 2 hne)).congr_deriv ?_
    have e : q t = a t ^ 2 + (z : ℝ) ^ 2 := rfl
    simp only [hk1, Pi.pow_apply]
    field_simp
    rw [e]; push_cast; ring
  have dk1 : ∀ t, HasDerivAt k1 (k2 t) t := fun t => by
    have hne := (qpos t).ne'
    have hn : HasDerivAt (fun x => (z : ℝ) * ((z : ℝ) ^ 2 - 3 * a x ^ 2))
        ((z : ℝ) * -(3 * (2 * a t))) t := by
      have := ((((da t).pow 2).const_mul 3).const_sub ((z : ℝ) ^ 2)).const_mul (z : ℝ)
      exact this.congr_deriv (by push_cast; ring)
    refine (hn.div ((dq t).pow 3) (pow_ne_zero 3 hne)).congr_deriv ?_
    have e : q t = a t ^ 2 + (z : ℝ) ^ 2 := rfl
    simp only [hk2, Pi.pow_apply]
    field_simp
    rw [e]; push_cast; ring
  set f : ℝ → ℝ := fun t => chi L (ρ t) * k t with hf
  set f' : ℝ → ℝ := fun t => χ' (ρ t) * (a t / ρ t) * k t + chi L (ρ t) * k1 t with hf'
  set f'' : ℝ → ℝ := fun t =>
    (χ'' (ρ t) * (a t / ρ t) * (a t / ρ t) + χ' (ρ t) * ((z : ℝ) ^ 2 / ρ t ^ 3)) * k t
      + χ' (ρ t) * (a t / ρ t) * k1 t
      + (χ' (ρ t) * (a t / ρ t) * k1 t + chi L (ρ t) * k2 t) with hf''
  have df : ∀ t, HasDerivAt f (f' t) t := fun t =>
    ((d1 (ρ t)).comp t (dρ t)).mul (dk t)
  have df' : ∀ t, HasDerivAt f' (f'' t) t := fun t => by
    have A := (((d2 (ρ t)).comp t (dρ t)).mul (dρ' t)).mul (dk t)
    have B := ((d1 (ρ t)).comp t (dρ t)).mul (dk1 t)
    exact A.add B
  have bound : ∀ t : ℝ, |t| ≤ 1 → |f'' t| ≤ (128 * C + 192) / (L : ℝ) ^ 4 := by
    intro t ht
    have hρ0 := ρpos t
    set D : ℝ := 2 / (L : ℝ) with hD
    have D0 : 0 ≤ D := by positivity
    have invρ : 1 / ρ t ≤ D := by
      rw [hD, div_le_div_iff₀ hρ0 hL0]
      have := far t ht
      linarith
    have pw : ∀ n : ℕ, 1 / ρ t ^ n ≤ D ^ n := fun n => by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ρ t) invρ n
      rwa [div_pow, one_pow] at this
    have aρ : |a t| ≤ ρ t := Real.abs_le_sqrt (by
      simp only [hq]; have := sq_nonneg (z : ℝ); linarith)
    have zρ : |(z : ℝ)| ≤ ρ t := Real.abs_le_sqrt (by
      simp only [hq]; have := sq_nonneg (a t); linarith)
    have a2 : a t ^ 2 ≤ ρ t ^ 2 := by
      rw [ρsq]; simp only [hq]; have := sq_nonneg (z : ℝ); linarith
    have z2 : (z : ℝ) ^ 2 ≤ ρ t ^ 2 := by
      rw [ρsq]; simp only [hq]; have := sq_nonneg (a t); linarith
    have az : |a t| * |(z : ℝ)| ≤ ρ t ^ 2 := by
      rw [sq]; exact mul_le_mul aρ zρ (abs_nonneg _) hρ0.le
    have b1 : |a t / ρ t| ≤ 1 := by
      rw [abs_div, abs_of_pos hρ0, div_le_one hρ0]; exact aρ
    have b2 : |(z : ℝ) ^ 2 / ρ t ^ 3| ≤ D := by
      rw [abs_of_nonneg (by positivity)]
      refine le_trans ?_ invρ
      rw [div_le_div_iff₀ (by positivity) hρ0]
      have := mul_le_mul_of_nonneg_right z2 hρ0.le
      nlinarith
    have bk : |k t| ≤ D ^ 2 := by
      refine le_trans ?_ (pw 2)
      simp only [hk]
      rw [q4, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (ρ t ^ 2) ^ 2),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right az (by positivity : (0 : ℝ) ≤ ρ t ^ 2)
      nlinarith
    have bk1 : |k1 t| ≤ 3 * D ^ 3 := by
      have h : |k1 t| ≤ 3 * (1 / ρ t ^ 3) := by
        have m : |(z : ℝ) ^ 2 - 3 * a t ^ 2| ≤ 3 * ρ t ^ 2 := by
          rw [abs_le]
          have := sq_nonneg (a t)
          have := sq_nonneg (z : ℝ)
          constructor <;> linarith
        have n : |(z : ℝ) * ((z : ℝ) ^ 2 - 3 * a t ^ 2)| ≤ ρ t * (3 * ρ t ^ 2) := by
          rw [abs_mul]; exact mul_le_mul zρ m (abs_nonneg _) hρ0.le
        simp only [hk1]
        rw [q4, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (ρ t ^ 2) ^ 3), mul_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_right n (by positivity : (0 : ℝ) ≤ ρ t ^ 3)
        nlinarith
      exact h.trans (mul_le_mul_of_nonneg_left (pw 3) (by norm_num))
    have bk2 : |k2 t| ≤ 12 * D ^ 4 := by
      have h : |k2 t| ≤ 12 * (1 / ρ t ^ 4) := by
        have m : |a t ^ 2 - (z : ℝ) ^ 2| ≤ ρ t ^ 2 := by
          rw [abs_le]
          have := sq_nonneg (a t)
          have := sq_nonneg (z : ℝ)
          constructor <;> linarith
        have n : |12 * a t * (z : ℝ) * (a t ^ 2 - (z : ℝ) ^ 2)| ≤ 12 * ρ t ^ 2 * ρ t ^ 2 := by
          have e : |12 * a t * (z : ℝ) * (a t ^ 2 - (z : ℝ) ^ 2)|
              = 12 * (|a t| * |(z : ℝ)|) * |a t ^ 2 - (z : ℝ) ^ 2| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
            ring
          rw [e]
          exact mul_le_mul (mul_le_mul_of_nonneg_left az (by norm_num)) m (abs_nonneg _)
            (by positivity)
        simp only [hk2]
        rw [q4, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (ρ t ^ 2) ^ 4), mul_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_right n (by positivity : (0 : ℝ) ≤ ρ t ^ 4)
        nlinarith
      exact h.trans (mul_le_mul_of_nonneg_left (pw 4) (by norm_num))
    have c0 : |chi L (ρ t)| ≤ 1 := by
      rw [abs_of_nonneg (range _).1]; exact (range _).2
    have c1 : |χ' (ρ t)| ≤ C * D := by
      refine (bd _).1.trans ?_
      rw [hD, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (by gcongr; norm_num) hC0
    have c2 : |χ'' (ρ t)| ≤ C * D ^ 2 := by
      refine (bd _).2.trans ?_
      rw [hD, div_pow, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (by gcongr; norm_num) hC0
    have mul_le : ∀ x y X Y : ℝ, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := fun x y X Y h h' => by
      rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
    have T1 := mul_le _ _ _ _ (mul_le _ _ _ _ c2 b1) b1
    have T2 := mul_le _ _ _ _ c1 b2
    have T12 := mul_le _ _ _ _ ((abs_add_le _ _).trans (add_le_add T1 T2)) bk
    have T3 := mul_le _ _ _ _ (mul_le _ _ _ _ c1 b1) bk1
    have T4 := mul_le _ _ _ _ c0 bk2
    have total := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add T12 T3))
      ((abs_add_le _ _).trans (add_le_add T3 T4)))
    refine le_trans total (le_of_eq ?_)
    rw [hD]; field_simp; ring
  have val : ∀ (m : ℤ) (t : ℝ), (m : ℝ) = a t → cutK L m z = f t := by
    intro m t hm
    simp only [cutK, kern, hf, hk, hρ, hq, ← hm]
  have e1 := val (s + 1) 1 (by simp [ha])
  have e2 := val (s - 1) (-1) (by simp [ha, sub_eq_add_neg])
  have e0 := val s 0 (by simp [ha])
  rw [e1, e2, e0]
  exact sdb f f' f'' _ (fun t _ => df t) (fun t _ => df' t) bound

theorem cutSecond_closed : CutSecond :=
  cutSecond_holds cutoffFacts_holds secondDiffBound_holds

end DimRed.Later
