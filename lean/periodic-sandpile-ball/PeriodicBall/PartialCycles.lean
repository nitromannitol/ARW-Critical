/- Row 13: partial cycles. Every cell that has sent a particle lies within `C √R` of the ball of
radius `R`, given the crude bound on the number of full cycles near and beyond the sphere. -/
import PeriodicBall.Root
import LaplacianGrowth.Lattice.Properties
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

open MeasureTheory

/-! ## Points of cells -/

private lemma cellPoint_add {d : ℕ} (x y : Cell d) :
    cellPoint (x + y) = cellPoint x + cellPoint y := by
  ext j
  simp [cellPoint]

private lemma cellPoint_sub {d : ℕ} (x y : Cell d) :
    cellPoint (x - y) = cellPoint x - cellPoint y := by
  ext j
  simp [cellPoint]

private lemma cellPoint_neg {d : ℕ} (x : Cell d) : cellPoint (-x) = -cellPoint x := by
  ext j
  simp [cellPoint]

private lemma cellPoint_zero {d : ℕ} : cellPoint (0 : Cell d) = 0 := by
  ext j
  simp [cellPoint]

private lemma eq_zero_of_cellPoint {d : ℕ} {w : Cell d} (h : cellPoint w = 0) : w = 0 := by
  ext j
  have h1 := congrArg (fun v : Space d => v j) h
  simpa [cellPoint] using h1

/-- The reverse triangle inequality for the points of cells. -/
private lemma norm_sub_le_dist {d : ℕ} (x y : Cell d) :
    ‖cellPoint x‖ - ‖cellPoint y‖ ≤ ‖cellPoint (y - x)‖ := by
  rw [cellPoint_sub, norm_sub_rev]
  exact norm_sub_norm_le _ _

/-- A unit vector of the lattice has length one. -/
private lemma norm_single {d : ℕ} (i : Fin d) : ‖cellPoint (Pi.single i (1 : ℤ))‖ = 1 := by
  have h : cellPoint (Pi.single i (1 : ℤ)) = EuclideanSpace.single i (1 : ℝ) := by
    ext k
    by_cases hk : k = i
    · subst hk
      simp [cellPoint]
    · simp [cellPoint, hk]
  rw [h, PiLp.norm_single, norm_one]

/-- Neighbours in `ℤ^d` are at distance one. -/
private lemma norm_le_one_of_adj {d : ℕ} {z y : Cell d} (h : (zd d).Adj z y) :
    ‖cellPoint (y - z)‖ ≤ 1 := by
  obtain ⟨⟨k, hk⟩, rfl⟩ := h
  have hk' : k < 2 * d := hk
  apply le_of_eq
  by_cases h : k < d
  · rw [zdAux_head_lt z k hk' h, add_sub_cancel_left, norm_single]
  · rw [zdAux_head_ge z k hk' h, sub_sub_cancel_left, cellPoint_neg, norm_neg, norm_single]

/-- The cells in a closed ball about the origin form a finite set. -/
private lemma finite_ball {d : ℕ} (ℓ : ℕ) : {x : Cell d | ‖cellPoint x‖ ≤ ℓ}.Finite := by
  refine (Set.finite_Icc (fun _ : Fin d => -(ℓ : ℤ)) (fun _ => (ℓ : ℤ))).subset ?_
  intro x hx
  have hj : ∀ j, |x j| ≤ (ℓ : ℤ) := by
    intro j
    have h1 : ‖cellPoint x j‖ ≤ ‖cellPoint x‖ := PiLp.norm_apply_le _ j
    have h2 : ‖cellPoint x j‖ = ((|x j| : ℤ) : ℝ) := by
      simp [cellPoint, Real.norm_eq_abs]
    have h3 : ((|x j| : ℤ) : ℝ) ≤ (ℓ : ℝ) := by
      rw [← h2]
      exact h1.trans hx
    exact_mod_cast h3
  rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
  exact ⟨fun j => (abs_le.1 (hj j)).1, fun j => (abs_le.1 (hj j)).2⟩

/-! ## The Laplacian of the squared distance -/

private lemma lap_sub {d : ℕ} (g q : Cell d → ℝ) (y : Cell d) :
    (zd d).laplacian (fun w => g w - q w) y = (zd d).laplacian g y - (zd d).laplacian q y := by
  unfold Digraph.laplacian
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The Laplacian (sum over the `2d` neighbours) of `|y - x|²` is `2d`. -/
private lemma lap_sq {d : ℕ} (x y : Cell d) :
    (zd d).laplacian (fun w => ‖cellPoint (w - x)‖ ^ 2) y = 2 * d := by
  rw [zd_laplacian_apply]
  have h : ∀ i : Fin d, ‖cellPoint (y + Pi.single i 1 - x)‖ ^ 2 +
      ‖cellPoint (y - Pi.single i 1 - x)‖ ^ 2 - 2 * ‖cellPoint (y - x)‖ ^ 2 = 2 := by
    intro i
    have e1 : cellPoint (y + Pi.single i 1 - x) =
        cellPoint (y - x) + cellPoint (Pi.single i 1) := by
      simp only [cellPoint_sub, cellPoint_add]
      abel
    have e2 : cellPoint (y - Pi.single i 1 - x) =
        cellPoint (y - x) - cellPoint (Pi.single i 1) := by
      simp only [cellPoint_sub]
      abel
    rw [e1, e2, norm_add_sq_real, norm_sub_sq_real, norm_single]
    ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-! ## The comparison around a far site -/

/-- If `q` vanishes off a finite set `S`, is nonnegative at `x ∈ S`, and has Laplacian at least `2d`
at the sites of `S` within distance `s` of `x`, then there is a site `y` at distance between `s` and
`s + 1` from `x` with `|y - x|² ≤ q(y)`. This is the minimum principle for `|y - x|² - q`. -/
private lemma exists_far {d : ℕ} (hd : 1 ≤ d) (q : Cell d → ℝ) (S : Set (Cell d))
    (hS : S.Finite) (x : Cell d) (hx : x ∈ S) (s : ℝ) (hs : 0 < s) (hqx : 0 ≤ q x)
    (hout : ∀ y, y ∉ S → q y = 0)
    (hlap : ∀ y ∈ S, ‖cellPoint (y - x)‖ < s → 2 * (d : ℝ) ≤ (zd d).laplacian q y) :
    ∃ y, s ≤ ‖cellPoint (y - x)‖ ∧ ‖cellPoint (y - x)‖ < s + 1 ∧
      ‖cellPoint (y - x)‖ ^ 2 ≤ q y := by
  have h0 : ‖cellPoint (x - x)‖ = 0 := by rw [sub_self, cellPoint_zero, norm_zero]
  let U : Set (Cell d) := {y | y ∈ S ∧ ‖cellPoint (y - x)‖ < s}
  have hU : U.Finite := hS.subset fun y hy => hy.1
  have hxU : x ∈ U := ⟨hx, by rw [h0]; exact hs⟩
  have hf : ∀ y ∈ U, (zd d).laplacian (fun w => ‖cellPoint (w - x)‖ ^ 2 - q w) y ≤ 0 := by
    intro y hy
    rw [lap_sub (fun w => ‖cellPoint (w - x)‖ ^ 2) q y, lap_sq]
    linarith [hlap y hy.1 hy.2]
  obtain ⟨-, hmin⟩ := zd_discreteMP d hd U hU ⟨x, hxU⟩ _ hf
  obtain ⟨y, hyB, hfy⟩ := hmin x (Or.inl hxU)
  obtain ⟨hyU, z, hzU, hzy⟩ := hyB
  have hfy' : ‖cellPoint (y - x)‖ ^ 2 - q y ≤ ‖cellPoint (x - x)‖ ^ 2 - q x := hfy
  rw [h0] at hfy'
  have hyq : ‖cellPoint (y - x)‖ ^ 2 ≤ q y := by nlinarith
  have hfar : s ≤ ‖cellPoint (y - x)‖ := by
    by_contra hlt
    push Not at hlt
    have hyS : y ∉ S := fun h => hyU ⟨h, hlt⟩
    rw [hout y hyS] at hyq
    have hn0 : ‖cellPoint (y - x)‖ = 0 :=
      (pow_eq_zero_iff (n := 2) (by norm_num)).1 (le_antisymm hyq (sq_nonneg _))
    have hyx : y = x := sub_eq_zero.1 (eq_zero_of_cellPoint (norm_eq_zero.1 hn0))
    exact hyU (hyx ▸ hxU)
  refine ⟨y, hfar, ?_, hyq⟩
  have htri : ‖cellPoint (y - x)‖ ≤ ‖cellPoint (y - z)‖ + ‖cellPoint (z - x)‖ := by
    have e : cellPoint (y - x) = cellPoint (y - z) + cellPoint (z - x) := by
      rw [← cellPoint_add]
      congr 1
      abel
    rw [e]
    exact norm_add_le _ _
  linarith [hzU.2, norm_le_one_of_adj hzy]

/-! ## The logarithm against the square root of the radius -/

/-- `log n ≤ B √R` for all `n ≥ 1`, with `R = (n / (K ω_d))^(1/d)`, and `R > 0`. -/
private lemma log_le_sqrt_rn (d : ℕ) (hd : 1 ≤ d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n → 0 < rn d n ∧ Real.log n ≤ B * √(rn d n) := by
  have hω : 0 < unitBallVolume d := by
    unfold unitBallVolume
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
      measure_ball_lt_top.ne
  have hK : (0 : ℝ) < bigK d := by
    have h2 : 0 < 2 * d := by omega
    have : 0 < bigK d := Nat.lt_of_lt_of_le h2 (Nat.le_add_left _ _)
    exact_mod_cast this
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hε : (0 : ℝ) < 1 / (2 * d) := by positivity
  refine ⟨(bigK d * unitBallVolume d) ^ (1 / (2 * (d : ℝ))) / (1 / (2 * d)), by positivity,
    fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = (n : ℝ) / bigK d / unitBallVolume d := ⟨_, rfl⟩
  have ht : 0 < t := by rw [ht_def]; positivity
  have hrn : rn d n = t ^ (1 / (d : ℝ)) := by rw [ht_def]; rfl
  have hsq : √(rn d n) = t ^ (1 / (2 * (d : ℝ))) := by
    rw [hrn, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    congr 1
    ring
  have hn_eq : (n : ℝ) = (bigK d * unitBallVolume d) * t := by
    rw [ht_def]
    field_simp
  refine ⟨by rw [hrn]; exact Real.rpow_pos_of_pos ht _, ?_⟩
  calc Real.log n ≤ (n : ℝ) ^ (1 / (2 * (d : ℝ))) / (1 / (2 * d)) := Real.log_le_rpow_div hn'.le hε
    _ = (bigK d * unitBallVolume d) ^ (1 / (2 * (d : ℝ))) / (1 / (2 * d)) *
        t ^ (1 / (2 * (d : ℝ))) := by
      rw [hn_eq, Real.mul_rpow (by positivity) ht.le]
      ring
    _ = _ := by rw [hsq]

/-! ## Row 13 -/

/-- **Row 13 (partial cycles).** For a finished run of the auxiliary rule from `n δ₀ + p` with a
signed perturbation `p` near the origin, if the number of full cycles is at most `C₁ R` on and beyond
the sphere of radius `R - 1`, then every cell that has sent a particle lies in the ball of radius
`R + C √R`. Around a far sender `x` the function `q(y) - |y - x|²` is subharmonic on the senders
within distance `s = (|x| - R)/2`, so it is nonnegative at a sender `y` at distance about `s`, which
lies beyond the sphere; there `s² ≤ q(y) ≤ C₁ R`. -/
theorem row13_of (h8 : Row08) : Row13 := by
  intro d hd A C₁
  obtain ⟨B, hB0, hB⟩ := log_le_sqrt_rn d (by omega)
  refine ⟨2 * (|C₁| + 1 + |A| * B), 1, fun n hn ℓ p hp F hF hshell x hx => ?_⟩
  obtain ⟨hR, hlog⟩ := hB n hn
  have hsR : 0 ≤ √(rn d n) := Real.sqrt_nonneg _
  have hsRpos : 0 < √(rn d n) := Real.sqrt_pos.2 hR
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hAB : 0 ≤ |A| * B * √(rn d n) := mul_nonneg (mul_nonneg (abs_nonneg A) hB0) hsR
  have hC1 : 0 ≤ (|C₁| + 1) * √(rn d n) := mul_nonneg (by positivity) hsR
  have hℓ : (ℓ : ℝ) ≤ |A| * B * √(rn d n) := by
    calc (ℓ : ℝ) ≤ A * Real.log n := hp.2.1
      _ ≤ |A| * Real.log n := mul_le_mul_of_nonneg_right (le_abs_self A) hlogn
      _ ≤ |A| * (B * √(rn d n)) := mul_le_mul_of_nonneg_left hlog (abs_nonneg A)
      _ = _ := by ring
  -- The input vanishes outside the closed ball of radius `ℓ`.
  have ha : ∀ y, (ℓ : ℝ) < ‖cellPoint y‖ → (point (d := d) n + p) y = 0 := by
    intro y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [cellPoint_zero, norm_zero] at hy
      have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
      linarith
    have hp0 : p y = 0 := by
      have h1 := hp.2.2 y
      have hob : onBall ℓ ((bigD d : ℤ) + 1) y = 0 := by
        unfold onBall
        rw [if_neg (not_le.2 hy)]
      rw [hob] at h1
      exact abs_nonpos_iff.1 h1
    simp [point, hy0, hp0]
  have hsupp : (Function.support (point (d := d) n + p)).Finite := by
    refine (finite_ball (d := d) ℓ).subset fun y hy => ?_
    by_contra h
    simp only [Set.mem_setOf_eq, not_le] at h
    exact hy (ha y h)
  obtain ⟨hnn, hrun, hlapF⟩ := h8 d hd
  obtain ⟨hK, hS, -⟩ := (hrun _ hsupp).2 F hF.run
  by_contra hfar
  push Not at hfar
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = (‖cellPoint x‖ - rn d n) / 2 := ⟨_, rfl⟩
  have hs : (|C₁| + 1 + |A| * B) * √(rn d n) ≤ s := by rw [hs_def]; linarith
  have hspos : 0 < s := by linarith [mul_nonneg (abs_nonneg C₁) hsR]
  have hqx : (0 : ℝ) ≤ full F x := by
    have h1 : 0 ≤ full F x := Int.ediv_nonneg (hnn _ _ hF.run x) (by positivity)
    exact_mod_cast h1
  have hout : ∀ y, y ∉ {y | 0 < F y} → (fun w => (full F w : ℝ)) y = 0 := by
    intro y hy
    have hy' : ¬ 0 < F y := hy
    have h0 : F y = 0 := le_antisymm (not_lt.1 hy') (hnn _ _ hF.run y)
    show ((full F y : ℤ) : ℝ) = 0
    simp [full, h0]
  have hlap : ∀ y ∈ {y | 0 < F y}, ‖cellPoint (y - x)‖ < s →
      2 * (d : ℝ) ≤ (zd d).laplacian (fun w => (full F w : ℝ)) y := by
    intro y hy hyx
    have hyl : (ℓ : ℝ) < ‖cellPoint y‖ := by
      have h1 := norm_sub_le_dist x y
      linarith
    have hhy : height (point n + p) F y = bigK d := le_antisymm (hF.stop y) (hK y hy)
    have hE := (abs_le.1 (hlapF (point n + p) F y).2).1
    rw [(hlapF (point n + p) F y).1, hhy, ha y hyl]
    have hKd : ((bigK d : ℕ) : ℤ) = 12 * (d : ℤ) ^ 2 + 2 * d := by
      simp [bigK]
    have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
    have h2 : (2 * d : ℤ) ≤ (bigK d : ℤ) - 0 + errE F y := by
      rw [hKd]
      nlinarith
    exact_mod_cast h2
  obtain ⟨y, hy1, hy2, hy3⟩ :=
    exists_far (by omega : 1 ≤ d) (fun w => (full F w : ℝ)) {y | 0 < F y} hS x hx s hspos hqx
      hout hlap
  have hy3' : ‖cellPoint (y - x)‖ ^ 2 ≤ (full F y : ℝ) := hy3
  have hyR : rn d n - 1 ≤ ‖cellPoint y‖ := by
    have h1 := norm_sub_le_dist x y
    linarith
  have hqy := hshell y hyR
  have h1 : (|C₁| + 1) * √(rn d n) ≤ s := by linarith
  have h2 : ((|C₁| + 1) * √(rn d n)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hC1 h1 2
  have h3 : s ^ 2 ≤ ‖cellPoint (y - x)‖ ^ 2 := pow_le_pow_left₀ hspos.le hy1 2
  have h4 : ((|C₁| + 1) * √(rn d n)) ^ 2 = (|C₁| + 1) ^ 2 * rn d n := by
    rw [mul_pow, Real.sq_sqrt hR.le]
  have h5 : C₁ * rn d n < (|C₁| + 1) ^ 2 * rn d n :=
    mul_lt_mul_of_pos_right (by nlinarith [abs_nonneg C₁, le_abs_self C₁]) hR
  linarith

end LaplacianGrowth.PeriodicBall
