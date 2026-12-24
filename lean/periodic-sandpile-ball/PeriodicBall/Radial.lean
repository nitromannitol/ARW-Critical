/- Row 3: the Laplacian of the radial comparison function `gam`, its bounds near and inside the
sphere of radius `rn d n`, and its quadratic size on the inner ball. -/
import PeriodicBall.Root
import LaplacianGrowth.Potential.BallExit
import LaplacianGrowth.Potential.PolynomialGrowth
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

/-! ## The volume of the unit ball and the radius -/

/-- The unit ball has positive volume. -/
private theorem vol_pos (d : ℕ) : 0 < unitBallVolume d := by
  unfold unitBallVolume
  exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
    (MeasureTheory.measure_ball_lt_top).ne

/-- The unit disc has area `π`. -/
private theorem vol_two : unitBallVolume 2 = Real.pi := by
  unfold unitBallVolume
  rw [EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_pos.le]

private theorem bigK_pos {d : ℕ} (hd : 1 ≤ d) : (0 : ℝ) < bigK d := by
  have : 0 < bigK d := by
    unfold bigK
    exact add_pos_of_nonneg_of_pos (Nat.zero_le _) (by omega)
  exact_mod_cast this

/-- The mass `n / K` is `ω_d R^d` for the radius `R = rn d n`. -/
private theorem mass_eq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (n : ℝ) / bigK d = unitBallVolume d * rn d n ^ d := by
  have hω := vol_pos d
  have hK := bigK_pos hd
  unfold rn
  rw [one_div, Real.rpow_inv_natCast_pow (div_nonneg (by positivity) hω.le) (by omega)]
  field_simp

/-- The radius tends to infinity with `n`. -/
private theorem rn_large {d : ℕ} (hd : 1 ≤ d) (R₀ : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, R₀ ≤ rn d n := by
  have hω := vol_pos d
  have hK := bigK_pos hd
  refine ⟨⌈(bigK d : ℝ) * unitBallVolume d * |R₀| ^ d⌉₊, fun n hn => ?_⟩
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have h0 : 0 ≤ rn d n := by unfold rn unitBallVolume; positivity
  have hpow : rn d n ^ d < |R₀| ^ d :=
    pow_lt_pow_left₀ (hlt.trans_le (le_abs_self _)) h0 (by omega)
  have hn' : (bigK d : ℝ) * unitBallVolume d * |R₀| ^ d ≤ n := Nat.ceil_le.1 hn
  have hm := mass_eq hd n
  have he : (n : ℝ) = bigK d * (unitBallVolume d * rn d n ^ d) := by
    rw [← hm]
    field_simp
  have hlt' : (bigK d : ℝ) * (unitBallVolume d * rn d n ^ d) <
      bigK d * (unitBallVolume d * |R₀| ^ d) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hpow hω) hK
  nlinarith

/-! ## Lengths of cells -/

private theorem normSq_eq_nsq {d : ℕ} (y : Cell d) : ‖cellPoint y‖ ^ 2 = BallExit.nsq y := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [cellPoint, BallExit.nsq]

private theorem norm_cellPoint_eq_zdNorm {d : ℕ} (y : Cell d) : ‖cellPoint y‖ = zdNorm y := by
  rw [← Real.sqrt_sq (norm_nonneg (cellPoint y)), normSq_eq_nsq]
  rfl

private theorem norm_cellPoint_zero {d : ℕ} : ‖cellPoint (0 : Cell d)‖ = 0 := by
  have h := normSq_eq_nsq (0 : Cell d)
  have h0 : BallExit.nsq (0 : Cell d) = 0 := by simp [BallExit.nsq]
  rw [h0] at h
  exact (pow_eq_zero_iff two_ne_zero).1 h

private theorem norm_cellPoint_pos {d : ℕ} {x : Cell d} (hx : x ≠ 0) : 0 < ‖cellPoint x‖ := by
  refine norm_pos_iff.2 fun h => hx (funext fun i => ?_)
  have := congrArg (fun v : Space d => v i) h
  simpa [cellPoint] using this

/-- The cell `s e_0` has length `|s|`. -/
private theorem norm_axisCell {d : ℕ} (hd : 1 ≤ d) (s : ℤ) :
    ‖cellPoint (axisCell d s)‖ = |(s : ℝ)| := by
  rw [← Real.sqrt_sq (norm_nonneg _), normSq_eq_nsq, ← Real.sqrt_sq_eq_abs]
  congr 1
  unfold BallExit.nsq axisCell
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d) (fun b _ hb => ?_)
    (fun h => absurd (Finset.mem_univ _) h)]
  · simp
  · have hb' : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [hb']

private theorem cellPoint_add' {d : ℕ} (x y : Cell d) :
    cellPoint (x + y) = cellPoint x + cellPoint y := by
  ext j
  simp [cellPoint]

private theorem cellPoint_sub' {d : ℕ} (x y : Cell d) :
    cellPoint (x - y) = cellPoint x - cellPoint y := by
  ext j
  simp [cellPoint]

private theorem norm_cellPoint_single {d : ℕ} (j : Fin d) :
    ‖cellPoint (Pi.single j (1 : ℤ) : Cell d)‖ = 1 := by
  have h : cellPoint (Pi.single j (1 : ℤ) : Cell d) = EuclideanSpace.single j (1 : ℝ) := by
    ext k
    by_cases hk : k = j
    · subst hk
      simp [cellPoint]
    · simp [cellPoint, hk]
  rw [h]
  simp

/-- A neighbour is at most one farther from the origin. -/
private theorem norm_head_le {d : ℕ} (z : Cell d) (k : Fin ((zd d).deg z)) :
    ‖cellPoint ((zd d).head z k)‖ ≤ ‖cellPoint z‖ + 1 := by
  dsimp only [zd]
  split
  · rw [cellPoint_add']
    exact (norm_add_le _ _).trans (le_of_eq (by rw [norm_cellPoint_single]))
  · rw [cellPoint_sub']
    exact (norm_sub_le _ _).trans (le_of_eq (by rw [norm_cellPoint_single]))

/-! ## The Laplacian -/

/-- The Laplacian of `|x|²` is `2d`. -/
private theorem lap_normSq (d : ℕ) (x : Cell d) :
    (zd d).laplacian (fun y => ‖cellPoint y‖ ^ 2) x = 2 * d := by
  simp_rw [normSq_eq_nsq]
  unfold Digraph.laplacian
  exact BallExit.sum_head_nsq d x

/-- The Laplacian of `gam` is `2d (1 - m δ₀)`. -/
private theorem lap_gam (h6 : Row06) {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (x : Cell d) :
    (zd d).laplacian (gam d n) x =
      2 * d * (1 - (n : ℝ) / bigK d * (if x = 0 then 1 else 0)) := by
  have hlin : (zd d).laplacian (gam d n) x =
      (zd d).laplacian (fun y => ‖cellPoint y‖ ^ 2) x +
        (n : ℝ) / bigK d * (zd d).laplacian (gfun d) x := by
    simp only [Digraph.laplacian, gam]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hlin, lap_normSq, h6.1 d hd x]
  split_ifs <;> ring

/-! ## The expansion of the Green function -/

/-- Away from the origin, `|x|² + m g(x)` is the radial profile at `|x|` plus a constant times `m`,
with an error at most a constant times `R^d / |x|^d`. -/
private theorem expand (h6 : Row06) (d : ℕ) (hd : 2 ≤ d) :
    ∃ C₁ c₀ : ℝ, ∀ n : ℕ, ∀ x : Cell d, x ≠ 0 →
      |‖cellPoint x‖ ^ 2 + (n : ℝ) / bigK d * gfun d x - profile d (rn d n) ‖cellPoint x‖ -
          (n : ℝ) / bigK d * c₀| ≤ C₁ * (rn d n ^ d * (‖cellPoint x‖ ^ d)⁻¹) := by
  rcases eq_or_lt_of_le hd with h | h
  · subst h
    obtain ⟨c, C, hC⟩ := h6.2.1
    refine ⟨C * Real.pi, c, fun n x hx => ?_⟩
    have hs := norm_cellPoint_pos hx
    have hm := mass_eq (d := 2) (by norm_num) n
    rw [vol_two] at hm
    have hb := hC x hx
    rw [Real.rpow_neg hs.le, Real.rpow_two] at hb
    have heq : ‖cellPoint x‖ ^ 2 + (n : ℝ) / bigK 2 * gfun 2 x -
        profile 2 (rn 2 n) ‖cellPoint x‖ - (n : ℝ) / bigK 2 * c =
        (n : ℝ) / bigK 2 * (gfun 2 x + 2 / Real.pi * Real.log ‖cellPoint x‖ - c) := by
      rw [profile, if_pos rfl, hm]
      field_simp
      ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity), hm]
    calc Real.pi * rn 2 n ^ 2 * |gfun 2 x + 2 / Real.pi * Real.log ‖cellPoint x‖ - c|
        ≤ Real.pi * rn 2 n ^ 2 * (C * (‖cellPoint x‖ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C * Real.pi * (rn 2 n ^ 2 * (‖cellPoint x‖ ^ 2)⁻¹) := by ring
  · obtain ⟨C, hC⟩ := h6.2.2.1 d h
    refine ⟨C * unitBallVolume d, 0, fun n x hx => ?_⟩
    have hs := norm_cellPoint_pos hx
    have hm := mass_eq (d := d) (by omega) n
    have hω := vol_pos d
    have hω0 : unitBallVolume d ≠ 0 := hω.ne'
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast h
    have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
    have hR0 : 0 ≤ rn d n := by unfold rn unitBallVolume; positivity
    have hb := hC x hx
    rw [Real.rpow_neg hs.le, Real.rpow_natCast] at hb
    have heq : ‖cellPoint x‖ ^ 2 + (n : ℝ) / bigK d * gfun d x -
        profile d (rn d n) ‖cellPoint x‖ - (n : ℝ) / bigK d * 0 =
        (n : ℝ) / bigK d * (gfun d x - 2 * ‖cellPoint x‖ ^ (2 - (d : ℝ)) /
          (((d : ℝ) - 2) * unitBallVolume d)) := by
      rw [profile, if_neg (by omega), hm]
      field_simp
      ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity), hm]
    calc unitBallVolume d * rn d n ^ d * |gfun d x - 2 * ‖cellPoint x‖ ^ (2 - (d : ℝ)) /
          (((d : ℝ) - 2) * unitBallVolume d)|
        ≤ unitBallVolume d * rn d n ^ d * (C * (‖cellPoint x‖ ^ d)⁻¹) :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg hω.le (pow_nonneg hR0 _))
      _ = C * unitBallVolume d * (rn d n ^ d * (‖cellPoint x‖ ^ d)⁻¹) := by ring

/-! ## The bounds outside the inner ball -/

private theorem mul_le_abs_of_le_one {C q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : C * q ≤ |C| :=
  calc C * q ≤ |C| * q := mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |C| := mul_one _

/-- For `|x| ≥ R / 3` the function is at least `(|x| - R)² - C`, and at most `C` within distance
one of the sphere. -/
private theorem outer_bounds {d : ℕ} (hd : 2 ≤ d) {R m C₁ c₀ C₂ : ℝ} (G : Cell d → ℝ)
    (hG : ∀ x, G x = ‖cellPoint x‖ ^ 2 + m * gfun d x -
      (‖cellPoint (axisCell d ⌊R⌋)‖ ^ 2 + m * gfun d (axisCell d ⌊R⌋)))
    (hE : ∀ x : Cell d, x ≠ 0 → |‖cellPoint x‖ ^ 2 + m * gfun d x - profile d R ‖cellPoint x‖ -
      m * c₀| ≤ C₁ * (R ^ d * (‖cellPoint x‖ ^ d)⁻¹))
    (hP1 : ∀ s : ℝ, 0 < s → (s - R) ^ 2 ≤ profile d R s - profile d R R)
    (hP2 : ∀ s ∈ Set.Icc (R - 1) (R + 1), profile d R s - profile d R R ≤ C₂ * (s - R) ^ 2)
    (hR : 2 ≤ R) (x : Cell d) (hx : R / 3 ≤ ‖cellPoint x‖) :
    (‖cellPoint x‖ - R) ^ 2 - (|C₂| + 2 * (|C₁| * 3 ^ d)) ≤ G x ∧
      (|‖cellPoint x‖ - R| ≤ 1 → G x ≤ |C₂| + 2 * (|C₁| * 3 ^ d)) := by
  have hfl1 : (⌊R⌋ : ℝ) ≤ R := Int.floor_le R
  have hfl2 : R - 1 < (⌊R⌋ : ℝ) := Int.sub_one_lt_floor R
  have hx0n : ‖cellPoint (axisCell d ⌊R⌋)‖ = (⌊R⌋ : ℝ) := by
    rw [norm_axisCell (by omega), abs_of_nonneg (by linarith)]
  have hbound : ∀ y : Cell d, R / 3 ≤ ‖cellPoint y‖ →
      C₁ * (R ^ d * (‖cellPoint y‖ ^ d)⁻¹) ≤ |C₁| * 3 ^ d := by
    intro y hy
    have hy0 : 0 < ‖cellPoint y‖ := by linarith
    have hq : R ^ d * (‖cellPoint y‖ ^ d)⁻¹ = (R / ‖cellPoint y‖) ^ d := by
      rw [div_pow]
      ring
    have hq0 : 0 ≤ R / ‖cellPoint y‖ := div_nonneg (by linarith) hy0.le
    have h3 : R / ‖cellPoint y‖ ≤ 3 := by
      rw [div_le_iff₀ hy0]
      linarith
    rw [hq]
    calc C₁ * (R / ‖cellPoint y‖) ^ d ≤ |C₁| * (R / ‖cellPoint y‖) ^ d :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hq0 _)
      _ ≤ |C₁| * 3 ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 h3 d) (abs_nonneg _)
  have hxne : x ≠ 0 := by
    rintro rfl
    rw [norm_cellPoint_zero] at hx
    linarith
  have hx0ne : axisCell d ⌊R⌋ ≠ 0 := by
    intro h
    have h' := hx0n
    rw [h, norm_cellPoint_zero] at h'
    linarith
  have e1 := abs_le.1 (hE x hxne)
  have e2 := abs_le.1 (hE _ hx0ne)
  have b1 := hbound x hx
  have b2 := hbound _ (by rw [hx0n]; linarith)
  rw [hx0n] at e2 b2
  have hGx := hG x
  rw [hx0n] at hGx
  have hs0 : 0 < ‖cellPoint x‖ := by linarith
  have p1 := hP1 _ hs0
  have p2 := hP2 (⌊R⌋ : ℝ) ⟨by linarith, by linarith⟩
  have p3 := hP1 (⌊R⌋ : ℝ) (by linarith)
  have hq1 : ((⌊R⌋ : ℝ) - R) ^ 2 ≤ 1 := by nlinarith
  have p4 := mul_le_abs_of_le_one (C := C₂) (sq_nonneg ((⌊R⌋ : ℝ) - R)) hq1
  refine ⟨by rw [hGx]; linarith, fun h1 => ?_⟩
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  have p5 := hP2 (‖cellPoint x‖) ⟨by linarith, by linarith⟩
  have hq2 : (‖cellPoint x‖ - R) ^ 2 ≤ 1 := by nlinarith
  have p6 := mul_le_abs_of_le_one (C := C₂) (sq_nonneg (‖cellPoint x‖ - R)) hq2
  rw [hGx]
  linarith [sq_nonneg ((⌊R⌋ : ℝ) - R)]

/-! ## The inner ball -/

/-- On `|x| < R / 3` the minimum principle for the superharmonic function `G - |x|²`, with the
outer bound on the outer boundary, gives `G ≥ R² / 4`. -/
private theorem inner_bound (h18 : Row18) {d : ℕ} (hd : 2 ≤ d) {R m C₀ : ℝ} (G : Cell d → ℝ)
    (hlap : ∀ x, (zd d).laplacian G x = 2 * d * (1 - m * (if x = 0 then 1 else 0)))
    (hm : 0 ≤ m)
    (hout : ∀ x : Cell d, R / 3 ≤ ‖cellPoint x‖ → (‖cellPoint x‖ - R) ^ 2 - C₀ ≤ G x)
    (hC₀ : 0 ≤ C₀) (hR : 26 + 12 * C₀ ≤ R) (x : Cell d) (hx : ‖cellPoint x‖ < R / 3) :
    R ^ 2 / 4 ≤ G x := by
  have hfin : {y : Cell d | ‖cellPoint y‖ < R / 3}.Finite :=
    (PolynomialGrowth.finite_zdBall (d := d) (R / 3)).subset fun y hy => by
      show zdNorm y < R / 3
      rw [← norm_cellPoint_eq_zdNorm]
      exact hy
  have hf : ∀ y ∈ {y : Cell d | ‖cellPoint y‖ < R / 3},
      (zd d).laplacian (fun z => G z - ‖cellPoint z‖ ^ 2) y ≤ 0 := by
    intro y _
    have hsub : (zd d).laplacian (fun z => G z - ‖cellPoint z‖ ^ 2) y =
        (zd d).laplacian G y - (zd d).laplacian (fun z => ‖cellPoint z‖ ^ 2) y := by
      simp only [Digraph.laplacian]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsub, hlap, lap_normSq]
    split_ifs <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hm]
  obtain ⟨y, hyb, hy⟩ := h18 d (by omega) _ hfin ⟨x, hx⟩ _ hf x hx
  obtain ⟨hyA, z, hzA, hadj⟩ := hyb
  obtain ⟨i, rfl⟩ := hadj
  have hy' : G ((zd d).head z i) - ‖cellPoint ((zd d).head z i)‖ ^ 2 ≤
      G x - ‖cellPoint x‖ ^ 2 := hy
  have hz : ‖cellPoint z‖ < R / 3 := hzA
  have hy1 : R / 3 ≤ ‖cellPoint ((zd d).head z i)‖ := not_lt.1 hyA
  have hy2 : ‖cellPoint ((zd d).head z i)‖ < R / 3 + 1 :=
    (norm_head_le z i).trans_lt (by linarith)
  have hG1 := hout _ hy1
  have hR0 : 0 ≤ R := by linarith
  have h1 := mul_le_mul_of_nonneg_left hy2.le (by linarith : (0 : ℝ) ≤ 2 * R)
  have h2 := mul_le_mul_of_nonneg_left hR hR0
  have h3 : C₀ ≤ C₀ * R := le_mul_of_one_le_right hC₀ (by linarith)
  nlinarith [sq_nonneg ‖cellPoint x‖]

/-- **Row 3.** The comparison function `gam d n` has Laplacian `2d (1 - m δ₀)`, is bounded below,
bounded within distance one of the sphere of radius `R = rn d n`, at least `(R - |x|)² / 4` up to a
constant inside the sphere, and at least `R² / 4` on the ball of radius `R / 3`. -/
theorem row03_of (h2 : Row02) (h6 : Row06) (h18 : Row18) : Row03 := by
  intro d hd
  obtain ⟨C₁, c₀, hE⟩ := expand h6 d hd
  obtain ⟨C₂, hP⟩ := h2 d hd
  obtain ⟨n₀, hn₀⟩ := rn_large (d := d) (by omega) (26 + 12 * (|C₂| + 2 * (|C₁| * 3 ^ d)))
  have hC₀ : 0 ≤ |C₂| + 2 * (|C₁| * 3 ^ d) := by positivity
  refine ⟨|C₂| + 2 * (|C₁| * 3 ^ d), 1 / 4, n₀, by norm_num, fun n hn x => ?_⟩
  have hR := hn₀ n hn
  have hR2 : 2 ≤ rn d n := by linarith
  have hout := outer_bounds hd (gam d n) (fun _ => rfl) (hE n) (hP _ hR2).1 (hP _ hR2).2 hR2
  have hin := inner_bound h18 hd (gam d n) (lap_gam h6 hd n) (by positivity)
    (fun y hy => (hout y hy).1) hC₀ hR
  have hs := norm_nonneg (cellPoint x)
  refine ⟨lap_gam h6 hd n x, ?_, fun h1 => ?_, fun h1 => ?_, hin x⟩
  · rcases le_or_gt (rn d n / 3) ‖cellPoint x‖ with hx | hx
    · linarith [(hout x hx).1, sq_nonneg (‖cellPoint x‖ - rn d n)]
    · linarith [hin x hx, sq_nonneg (rn d n)]
  · have hx : rn d n / 3 ≤ ‖cellPoint x‖ := by linarith [(abs_le.1 h1).1]
    exact abs_le.2 ⟨by linarith [(hout x hx).1, sq_nonneg (‖cellPoint x‖ - rn d n)],
      (hout x hx).2 h1⟩
  · rcases le_or_gt (rn d n / 3) ‖cellPoint x‖ with hx | hx
    · nlinarith [(hout x hx).1, sq_nonneg (‖cellPoint x‖ - rn d n)]
    · nlinarith [hin x hx, mul_nonneg hs (by linarith : 0 ≤ 2 * rn d n - ‖cellPoint x‖)]

end LaplacianGrowth.PeriodicBall
