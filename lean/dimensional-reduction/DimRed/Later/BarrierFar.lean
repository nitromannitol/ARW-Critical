/-
The lower bound for the discrete Laplacian of the barrier away from the centre.
-/
module

public import DimRed.Later.Pieces

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

/-- A second difference with unit step is at most any bound for the second derivative. -/
theorem secondDiff_le_of_deriv2_le {f f' f'' : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f (f' t) t)
    (h2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, f'' t ≤ M) :
    f 1 + f (-1) - 2 * f 0 ≤ M := by
  have hd1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun s => M / 2 * s ^ 2 - f s) (M * t - f' t) t := by
    intro t ht
    have h := ((hasDerivAt_pow 2 t).const_mul (M / 2)).sub (h1 t ht)
    refine h.congr_deriv ?_
    push_cast; ring
  have hd2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun s => M * s - f' s) (M - f'' t) t := by
    intro t ht
    have h := ((hasDerivAt_id t).const_mul M).sub (h2 t ht)
    refine h.congr_deriv ?_
    ring
  have hconv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun s => M / 2 * s ^ 2 - f s) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => M * t - f' t)
      (f'' := fun t => M - f'' t) (convex_Icc _ _) ?_ ?_ ?_ ?_
    · exact fun t ht => (hd1 t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd1 t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => (hd2 t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => sub_nonneg.mpr (hM t (interior_subset ht))
  have hmid := hconv.2 (show (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by
    simp only [smul_eq_mul]; ring
  rw [e] at hmid
  simp only [smul_eq_mul] at hmid
  nlinarith [hmid]

/-- `G(X, Y) = (X² - Y²) log r`, with `log r = log(r²) / 2`. -/
noncomputable def barG (X Y : ℝ) : ℝ := (X ^ 2 - Y ^ 2) * (Real.log (X ^ 2 + Y ^ 2) / 2)

/-- The second difference of `G` in the first variable. -/
theorem barG_diff_fst (X Y M : ℝ) (hpos : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < (X + t) ^ 2 + Y ^ 2)
    (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, Real.log ((X + t) ^ 2 + Y ^ 2) ≤ M) :
    barG (X + 1) Y + barG (X - 1) Y - 2 * barG X Y ≤ M + 5 := by
  have key := secondDiff_le_of_deriv2_le (M := M + 5) (f := fun t => barG (X + t) Y)
    (f' := fun t => (X + t) * Real.log ((X + t) ^ 2 + Y ^ 2)
      + (X + t) * ((X + t) ^ 2 - Y ^ 2) / ((X + t) ^ 2 + Y ^ 2))
    (f'' := fun t => Real.log ((X + t) ^ 2 + Y ^ 2)
      + 2 * (X + t) ^ 2 / ((X + t) ^ 2 + Y ^ 2)
      + ((3 * (X + t) ^ 2 - Y ^ 2) * ((X + t) ^ 2 + Y ^ 2)
          - (X + t) * ((X + t) ^ 2 - Y ^ 2) * (2 * (X + t))) / ((X + t) ^ 2 + Y ^ 2) ^ 2)
    ?_ ?_ ?_
  · have e1 : X + (-1 : ℝ) = X - 1 := by ring
    have e0 : X + (0 : ℝ) = X := by ring
    simpa only [e1, e0] using key
  · intro t ht
    have hp := hpos t ht
    have hx : HasDerivAt (fun s : ℝ => X + s) 1 t := (hasDerivAt_id t).const_add X
    have hq : HasDerivAt (fun s : ℝ => (X + s) ^ 2 + Y ^ 2) (2 * (X + t)) t := by
      refine ((hx.pow 2).add_const (Y ^ 2)).congr_deriv ?_
      push_cast; ring
    have ha : HasDerivAt (fun s : ℝ => (X + s) ^ 2 - Y ^ 2) (2 * (X + t)) t := by
      refine ((hx.pow 2).sub_const (Y ^ 2)).congr_deriv ?_
      push_cast; ring
    have h := ha.mul ((hq.log hp.ne').div_const 2)
    refine h.congr_deriv ?_
    field_simp
    try ring
  · intro t ht
    have hp := hpos t ht
    have hx : HasDerivAt (fun s : ℝ => X + s) 1 t := (hasDerivAt_id t).const_add X
    have hq : HasDerivAt (fun s : ℝ => (X + s) ^ 2 + Y ^ 2) (2 * (X + t)) t := by
      refine ((hx.pow 2).add_const (Y ^ 2)).congr_deriv ?_
      push_cast; ring
    have ha : HasDerivAt (fun s : ℝ => (X + s) * ((X + s) ^ 2 - Y ^ 2))
        (3 * (X + t) ^ 2 - Y ^ 2) t := by
      refine (hx.mul ((hx.pow 2).sub_const (Y ^ 2))).congr_deriv ?_
      simp only [Pi.pow_apply]
      push_cast; ring
    have h := (hx.mul (hq.log hp.ne')).add (ha.div hq hp.ne')
    refine h.congr_deriv ?_
    field_simp
    try ring
  · intro t ht
    have hp := hpos t ht
    have hlog := hM t ht
    set u := X + t with hu
    have h1 : 2 * u ^ 2 / (u ^ 2 + Y ^ 2)
        + ((3 * u ^ 2 - Y ^ 2) * (u ^ 2 + Y ^ 2) - u * (u ^ 2 - Y ^ 2) * (2 * u))
          / (u ^ 2 + Y ^ 2) ^ 2 ≤ 5 := by
      have e : 2 * u ^ 2 / (u ^ 2 + Y ^ 2)
        + ((3 * u ^ 2 - Y ^ 2) * (u ^ 2 + Y ^ 2) - u * (u ^ 2 - Y ^ 2) * (2 * u))
          / (u ^ 2 + Y ^ 2) ^ 2
          = (3 * u ^ 4 + 6 * u ^ 2 * Y ^ 2 - Y ^ 4) / (u ^ 2 + Y ^ 2) ^ 2 := by
        field_simp
        ring
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (u ^ 2), sq_nonneg (Y ^ 2), mul_nonneg (sq_nonneg u) (sq_nonneg Y)]
    linarith

/-- The second difference of `G` in the second variable, by interchanging the variables. -/
theorem barG_diff_snd (X Y m : ℝ) (hpos : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < X ^ 2 + (Y + t) ^ 2)
    (hm : ∀ t ∈ Set.Icc (-1 : ℝ) 1, m ≤ Real.log (X ^ 2 + (Y + t) ^ 2)) :
    barG X (Y + 1) + barG X (Y - 1) - 2 * barG X Y ≤ -m + 5 := by
  have hswap : ∀ a b : ℝ, barG a b = -barG b a := by
    intro a b
    unfold barG
    rw [add_comm (a ^ 2)]
    ring
  have key := secondDiff_le_of_deriv2_le (M := -m + 5) (f := fun t => barG X (Y + t))
    (f' := fun t => -((Y + t) * Real.log ((Y + t) ^ 2 + X ^ 2)
      + (Y + t) * ((Y + t) ^ 2 - X ^ 2) / ((Y + t) ^ 2 + X ^ 2)))
    (f'' := fun t => -(Real.log ((Y + t) ^ 2 + X ^ 2)
      + 2 * (Y + t) ^ 2 / ((Y + t) ^ 2 + X ^ 2)
      + ((3 * (Y + t) ^ 2 - X ^ 2) * ((Y + t) ^ 2 + X ^ 2)
          - (Y + t) * ((Y + t) ^ 2 - X ^ 2) * (2 * (Y + t))) / ((Y + t) ^ 2 + X ^ 2) ^ 2))
    ?_ ?_ ?_
  · have e1 : Y + (-1 : ℝ) = Y - 1 := by ring
    have e0 : Y + (0 : ℝ) = Y := by ring
    simpa only [e1, e0] using key
  · intro t ht
    have hp : 0 < (Y + t) ^ 2 + X ^ 2 := by rw [add_comm]; exact hpos t ht
    have hy : HasDerivAt (fun s : ℝ => Y + s) 1 t := (hasDerivAt_id t).const_add Y
    have hq : HasDerivAt (fun s : ℝ => (Y + s) ^ 2 + X ^ 2) (2 * (Y + t)) t := by
      refine ((hy.pow 2).add_const (X ^ 2)).congr_deriv ?_
      push_cast; ring
    have ha : HasDerivAt (fun s : ℝ => (Y + s) ^ 2 - X ^ 2) (2 * (Y + t)) t := by
      refine ((hy.pow 2).sub_const (X ^ 2)).congr_deriv ?_
      push_cast; ring
    have h := (ha.mul ((hq.log hp.ne').div_const 2)).neg
    have e : (fun s => barG X (Y + s))
        = -((fun s : ℝ => (Y + s) ^ 2 - X ^ 2)
            * fun s : ℝ => Real.log ((Y + s) ^ 2 + X ^ 2) / 2) := by
      funext s
      rw [hswap]
      rfl
    rw [e]
    refine h.congr_deriv ?_
    field_simp
    try ring
  · intro t ht
    have hp : 0 < (Y + t) ^ 2 + X ^ 2 := by rw [add_comm]; exact hpos t ht
    have hy : HasDerivAt (fun s : ℝ => Y + s) 1 t := (hasDerivAt_id t).const_add Y
    have hq : HasDerivAt (fun s : ℝ => (Y + s) ^ 2 + X ^ 2) (2 * (Y + t)) t := by
      refine ((hy.pow 2).add_const (X ^ 2)).congr_deriv ?_
      push_cast; ring
    have ha : HasDerivAt (fun s : ℝ => (Y + s) * ((Y + s) ^ 2 - X ^ 2))
        (3 * (Y + t) ^ 2 - X ^ 2) t := by
      refine (hy.mul ((hy.pow 2).sub_const (X ^ 2))).congr_deriv ?_
      simp only [Pi.pow_apply]
      push_cast; ring
    have h := ((hy.mul (hq.log hp.ne')).add (ha.div hq hp.ne')).neg
    refine h.congr_deriv ?_
    field_simp
    try ring
  · intro t ht
    have hp : 0 < (Y + t) ^ 2 + X ^ 2 := by rw [add_comm]; exact hpos t ht
    have hlog : m ≤ Real.log ((Y + t) ^ 2 + X ^ 2) := by rw [add_comm]; exact hm t ht
    set u := Y + t with hu
    have h1 : -5 ≤ 2 * u ^ 2 / (u ^ 2 + X ^ 2)
        + ((3 * u ^ 2 - X ^ 2) * (u ^ 2 + X ^ 2) - u * (u ^ 2 - X ^ 2) * (2 * u))
          / (u ^ 2 + X ^ 2) ^ 2 := by
      have e : 2 * u ^ 2 / (u ^ 2 + X ^ 2)
        + ((3 * u ^ 2 - X ^ 2) * (u ^ 2 + X ^ 2) - u * (u ^ 2 - X ^ 2) * (2 * u))
          / (u ^ 2 + X ^ 2) ^ 2
          = (3 * u ^ 4 + 6 * u ^ 2 * X ^ 2 - X ^ 4) / (u ^ 2 + X ^ 2) ^ 2 := by
        field_simp
        ring
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (u ^ 2), sq_nonneg (X ^ 2), mul_nonneg (sq_nonneg u) (sq_nonneg X)]
    linarith

/-- The factor of `log L` is discrete harmonic, so only `G` remains. -/
theorem barF_eq (L : ℕ) (hL : 1 ≤ L) (z : Site 2) :
    barF L z = (((z 0 : ℝ)) ^ 2 - (z 1 : ℝ) ^ 2) * Real.log L
      - barG (z 0 : ℝ) (z 1 : ℝ) := by
  unfold barF barG
  push_cast
  by_cases h : (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 = 0
  · have h0 : (z 0 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (z 0 : ℝ), sq_nonneg (z 1 : ℝ)]
    have h1 : (z 1 : ℝ) ^ 2 = 0 := by linarith
    rw [h0, h1]
    ring
  · have hpos : 0 < (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    rw [Real.log_div hL0 (Real.sqrt_ne_zero'.mpr hpos), Real.log_sqrt hpos.le]
    ring

/-- The discrete Laplacian of the barrier, written with the second differences of `G`. -/
theorem barF_lap (L : ℕ) (hL : 1 ≤ L) (z : Site 2) :
    nbrSumR (barF L) z - 4 * barF L z
      = -((barG ((z 0 : ℝ) + 1) (z 1) + barG ((z 0 : ℝ) - 1) (z 1) - 2 * barG (z 0) (z 1))
        + (barG (z 0) ((z 1 : ℝ) + 1) + barG (z 0) ((z 1 : ℝ) - 1) - 2 * barG (z 0) (z 1))) := by
  have h00 : (z + unit (0 : Fin 2)) 0 = z 0 + 1 := by simp [unit]
  have h01 : (z + unit (0 : Fin 2)) 1 = z 1 := by simp [unit]
  have h10 : (z - unit (0 : Fin 2)) 0 = z 0 - 1 := by simp [unit]
  have h11 : (z - unit (0 : Fin 2)) 1 = z 1 := by simp [unit]
  have h20 : (z + unit (1 : Fin 2)) 0 = z 0 := by simp [unit]
  have h21 : (z + unit (1 : Fin 2)) 1 = z 1 + 1 := by simp [unit]
  have h30 : (z - unit (1 : Fin 2)) 0 = z 0 := by simp [unit]
  have h31 : (z - unit (1 : Fin 2)) 1 = z 1 - 1 := by simp [unit]
  unfold nbrSumR
  rw [Fin.sum_univ_two]
  simp only [barF_eq L hL, h00, h01, h10, h11, h20, h21, h30, h31]
  push_cast
  ring

theorem barrierFar_holds : BarrierFar := by
  intro L hL z hz h2
  rw [barF_lap L hL z]
  set X : ℝ := (z 0 : ℝ) with hX
  set Y : ℝ := (z 1 : ℝ) with hY
  have hX2 : (2 : ℝ) ≤ X := by rw [hX]; exact_mod_cast h2
  set r : ℝ := Real.sqrt (X ^ 2 + Y ^ 2) with hr
  have hr2 : r ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : (0 : ℝ) ≤ r := Real.sqrt_nonneg _
  have h2r : (2 : ℝ) ≤ r := by nlinarith [sq_nonneg Y]
  have hXr : X ≤ r := by nlinarith [sq_nonneg Y]
  have hYr : |Y| ≤ r := by
    rw [hr, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg X])
  have hYr' := abs_le.mp hYr
  have hr2pos : (0 : ℝ) < r ^ 2 := by positivity
  -- on the unit segments the radius stays between `r / 2` and `3 r / 2`
  have hfst : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < (X + t) ^ 2 + Y ^ 2 ∧
      Real.log ((X + t) ^ 2 + Y ^ 2) ≤ Real.log (9 / 4 * r ^ 2) := by
    intro t ht
    have h1 : 0 < X + t := by linarith [ht.1]
    have hp : 0 < (X + t) ^ 2 + Y ^ 2 := by positivity
    refine ⟨hp, Real.log_le_log hp ?_⟩
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hXt : X * t ≤ r := by nlinarith [ht.2, ht.1]
    nlinarith
  have hsnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < X ^ 2 + (Y + t) ^ 2 ∧
      Real.log (r ^ 2 / 4) ≤ Real.log (X ^ 2 + (Y + t) ^ 2) := by
    intro t ht
    have hp : 0 < X ^ 2 + (Y + t) ^ 2 := by
      have : (0 : ℝ) < X := by linarith
      positivity
    refine ⟨hp, Real.log_le_log (by positivity) ?_⟩
    have hYt : -r ≤ Y * t := by
      have h1 : |Y * t| ≤ r := by
        rw [abs_mul]
        have : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
        calc |Y| * |t| ≤ r * 1 := mul_le_mul hYr this (abs_nonneg _) hr0
          _ = r := mul_one r
      exact (abs_le.mp h1).1
    nlinarith [sq_nonneg t]
  have h1 := barG_diff_fst X Y _ (fun t ht => (hfst t ht).1) (fun t ht => (hfst t ht).2)
  have h2' := barG_diff_snd X Y _ (fun t ht => (hsnd t ht).1) (fun t ht => (hsnd t ht).2)
  have hlogs : Real.log (9 / 4 * r ^ 2) - Real.log (r ^ 2 / 4) = Real.log 9 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    try ring
  have h9 : Real.log 9 ≤ 4 := by
    have h16 : Real.log 9 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
    have e : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_lt_d9
    linarith
  linarith

end DimRed.Later
