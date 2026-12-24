/-
A crude bound on the number of full cycles near the boundary of the ball: for a signed input, the
number of full cycles of a finished configuration is at most a constant times `R` on the unit shell
around the sphere of radius `R` and everywhere beyond it.
-/
import PeriodicBall.Root
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

open Filter Asymptotics MeasureTheory

variable {d : ℕ}

/-! ## Points of cells -/

private lemma cp_sub (x y : Cell d) : cellPoint (x - y) = cellPoint x - cellPoint y := by
  ext j
  simp [cellPoint]

private lemma cp_zero : cellPoint (0 : Cell d) = 0 := by
  ext j
  simp [cellPoint]

private lemma norm_cp_single (j : Fin d) (c : ℤ) :
    ‖cellPoint (Pi.single j c : Cell d)‖ = |(c : ℝ)| := by
  have h : cellPoint (Pi.single j c : Cell d) = EuclideanSpace.single j (c : ℝ) := by
    ext k
    by_cases hk : k = j
    · subst hk
      simp [cellPoint]
    · simp [cellPoint, hk]
  rw [h]
  simp

/-- Neighbouring cells have norms that differ by at most one. -/
private lemma norm_le_of_adj {x y : Cell d} (h : (zd d).Adj x y) :
    ‖cellPoint y‖ ≤ ‖cellPoint x‖ + 1 ∧ ‖cellPoint x‖ ≤ ‖cellPoint y‖ + 1 := by
  have hs : ‖cellPoint y - cellPoint x‖ ≤ 1 := by
    rw [← cp_sub]
    obtain ⟨k, rfl⟩ := h
    dsimp only [zd]
    split_ifs
    · rw [add_sub_cancel_left, norm_cp_single]
      simp
    · rw [sub_sub_cancel_left, ← Pi.single_neg, norm_cp_single]
      simp
  have h1 := norm_sub_norm_le (cellPoint y) (cellPoint x)
  have h2 := norm_sub_norm_le (cellPoint x) (cellPoint y)
  rw [norm_sub_rev] at h2
  constructor <;> linarith

/-! ## The box around the input -/

/-- The cells whose coordinates are at most `ℓ` in absolute value. -/
private noncomputable def box (d ℓ : ℕ) : Finset (Cell d) :=
  Finset.Icc (fun _ => -(ℓ : ℤ)) (fun _ => (ℓ : ℤ))

private lemma card_box (ℓ : ℕ) : (box d ℓ).card = (2 * ℓ + 1) ^ d := by
  have h : ((ℓ : ℤ) + 1 - -(ℓ : ℤ)).toNat = 2 * ℓ + 1 := by omega
  simp only [box, Pi.card_Icc, Int.card_Icc, h, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma mem_box {x : Cell d} {ℓ : ℕ} (h : ‖cellPoint x‖ ≤ ℓ) : x ∈ box d ℓ := by
  have hj : ∀ j, |x j| ≤ (ℓ : ℤ) := by
    intro j
    have h1 : ‖cellPoint x j‖ ≤ ‖cellPoint x‖ := PiLp.norm_apply_le _ j
    have h2 : ‖cellPoint x j‖ = ((|x j| : ℤ) : ℝ) := by
      simp [cellPoint, Real.norm_eq_abs]
    have h3 : ((|x j| : ℤ) : ℝ) ≤ (ℓ : ℝ) := by
      rw [← h2]
      exact h1.trans h
    exact_mod_cast h3
  unfold box
  rw [Finset.mem_Icc, Pi.le_def, Pi.le_def]
  exact ⟨fun j => (abs_le.1 (hj j)).1, fun j => (abs_le.1 (hj j)).2⟩

/-- A signed input vanishes outside the ball of radius `ℓ`. -/
private lemma input_eq_zero {n ℓ : ℕ} {p : Cell d → ℤ}
    (hp : ∀ x, |p x| ≤ onBall ℓ ((bigD d : ℤ) + 1) x) {x : Cell d} (hx : ¬ ‖cellPoint x‖ ≤ ℓ) :
    (point (d := d) n + p) x = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hx
    rw [cp_zero, norm_zero]
    positivity
  have hpx : p x = 0 := by
    have := hp x
    simp only [onBall, if_neg hx] at this
    exact abs_nonpos_iff.1 this
  simp [point, hpx, hx0]

/-- The positive mass of a signed input is at most `n + (D + 1) (2ℓ + 1)^d`. -/
private lemma sum_input_le {n ℓ : ℕ} {p : Cell d → ℤ}
    (hp : ∀ x, |p x| ≤ onBall ℓ ((bigD d : ℤ) + 1) x) :
    ∑ᶠ x, max ((point (d := d) n + p) x) 0 ≤
      (n : ℤ) + ((bigD d : ℤ) + 1) * (((2 * ℓ + 1) ^ d : ℕ) : ℤ) := by
  have hsub : (Function.support fun x => max ((point (d := d) n + p) x) 0) ⊆
      (box d ℓ : Set (Cell d)) := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hxB
    apply hx
    have hx' : ¬ ‖cellPoint x‖ ≤ ℓ := fun h => hxB (Finset.mem_coe.2 (mem_box h))
    simp only [input_eq_zero hp hx', max_self]
  rw [finsum_eq_sum_of_support_subset _ hsub]
  have hD0 : (0 : ℤ) ≤ bigD d := Nat.cast_nonneg _
  have hterm : ∀ x, max ((point (d := d) n + p) x) 0 ≤ point n x + ((bigD d : ℤ) + 1) := by
    intro x
    have h0 : 0 ≤ point (d := d) n x := by
      unfold point
      by_cases hx : x = 0
      · subst hx
        simp
      · simp [hx]
    have h1 : p x ≤ (bigD d : ℤ) + 1 := by
      have h2 : onBall ℓ ((bigD d : ℤ) + 1) x ≤ (bigD d : ℤ) + 1 := by
        unfold onBall
        split_ifs
        · exact le_rfl
        · positivity
      exact (le_abs_self _).trans ((hp x).trans h2)
    rw [Pi.add_apply]
    exact max_le (by linarith) (by linarith)
  have h0mem : (0 : Cell d) ∈ box d ℓ := mem_box (by rw [cp_zero, norm_zero]; positivity)
  calc ∑ x ∈ box d ℓ, max ((point (d := d) n + p) x) 0
      ≤ ∑ x ∈ box d ℓ, (point n x + ((bigD d : ℤ) + 1)) := Finset.sum_le_sum fun x _ => hterm x
    _ = (n : ℤ) + ((bigD d : ℤ) + 1) * (((2 * ℓ + 1) ^ d : ℕ) : ℤ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, card_box, nsmul_eq_mul, point,
        Finset.sum_pi_single', if_pos h0mem]
      ring

/-! ## Linearity of the Laplacian -/

private lemma lap_comb (f g u v : Cell d → ℝ) (a b : ℝ) (x : Cell d) :
    (zd d).laplacian (fun y => f y - (a * g y + u y - v y) / b) x =
      (zd d).laplacian f x -
        (a * (zd d).laplacian g x + (zd d).laplacian u x - (zd d).laplacian v x) / b := by
  unfold Digraph.laplacian
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma lap_neg (f : Cell d → ℝ) (x : Cell d) :
    (zd d).laplacian (fun y => -f y) x = -(zd d).laplacian f x := by
  unfold Digraph.laplacian
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- If the Laplacians of `γ`, `q`, `u`, `v` balance as they do for the radial function, the full
cycles and the two convolutions, then `γ - (2d q + u - v) / K` is superharmonic at `z`. -/
private lemma lap_balance {γ q u v : Cell d → ℝ} {K N a b e : ℝ} {z : Cell d} (hK : K ≠ 0)
    (hγ : (zd d).laplacian γ z = 2 * d * (1 - N / K * e))
    (hq : (zd d).laplacian q z = K - (N * e + a) + b)
    (hu : (zd d).laplacian u z = -(2 * d * b))
    (hv : (zd d).laplacian v z = -(2 * d * a)) :
    (zd d).laplacian (fun y => γ y - (2 * d * q y + u y - v y) / K) z ≤ 0 := by
  rw [lap_comb γ q u v (2 * d) K z, hγ, hq, hu, hv]
  have hKinv : K * K⁻¹ = 1 := mul_inv_cancel₀ hK
  apply le_of_eq
  linear_combination (-2 * (d : ℝ)) * hKinv

/-- The arithmetic of the comparison on the shell. -/
private lemma shell_arith {q qy γx γy uX uY vX vY K C₁ C₃ R e : ℝ} (hK : 0 < K) (hR : 1 ≤ R)
    (hC₃ : 0 ≤ C₃) (he : 2 ≤ e) (hq : 0 ≤ q) (hqy : qy = 0)
    (hfy : γy - (2 * e * qy + uY - vY) / K ≤ γx - (2 * e * q + uX - vX) / K)
    (huX : |uX| ≤ C₁ * R) (huY : |uY| ≤ C₁ * R) (hvX : |vX| ≤ C₁ * R) (hvY : |vY| ≤ C₁ * R)
    (hγx : γx ≤ C₃) (hγy : -C₃ ≤ γy) :
    q ≤ (2 * K * C₃ + 4 * C₁) * R := by
  subst hqy
  have key : (2 * e * q + uX - vX) / K - (2 * e * 0 + uY - vY) / K ≤ γx - γy := by linarith
  rw [← sub_div, div_le_iff₀ hK] at key
  have hγK : (γx - γy) * K ≤ 2 * C₃ * K := mul_le_mul_of_nonneg_right (by linarith) hK.le
  have hqx : 1 * q ≤ 2 * e * q := mul_le_mul_of_nonneg_right (by linarith) hq
  have hKC : 2 * K * C₃ * 1 ≤ 2 * K * C₃ * R :=
    mul_le_mul_of_nonneg_left hR (mul_nonneg (mul_nonneg zero_le_two hK.le) hC₃)
  have h1 := abs_le.1 huX
  have h2 := abs_le.1 huY
  have h3 := abs_le.1 hvX
  have h4 := abs_le.1 hvY
  linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-! ## The scale -/

private lemma unitBallVolume_pos' (d : ℕ) : 0 < unitBallVolume d := by
  unfold unitBallVolume
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Space d) one_pos).ne'
    measure_ball_lt_top.ne

/-- `n^(1/d)` is a fixed multiple of `R`. -/
private lemma exists_scale (hd : 1 ≤ d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, (n : ℝ) ^ (1 / (d : ℝ)) = κ * rn d n := by
  have hK : (0 : ℝ) < bigK d := by
    have h2 : 2 * d ≤ bigK d := by unfold bigK; exact Nat.le_add_left _ _
    have : (1 : ℝ) ≤ bigK d := by exact_mod_cast (by omega : 1 ≤ bigK d)
    linarith
  have hω := unitBallVolume_pos' d
  refine ⟨(bigK d : ℝ) ^ (1 / (d : ℝ)) * unitBallVolume d ^ (1 / (d : ℝ)),
    mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos hω _), fun n => ?_⟩
  have h1 : (bigK d : ℝ) ^ (1 / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hK _).ne'
  have h2 : unitBallVolume d ^ (1 / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hω _).ne'
  rw [rn, Real.div_rpow (x := (n : ℝ) / bigK d) (by positivity) hω.le,
    Real.div_rpow (Nat.cast_nonneg n) hK.le]
  field_simp

/-- A power of the logarithm is eventually small against `n^(1/d)`. -/
private lemma eventually_log (hd : 1 ≤ d) (M : ℝ) (hM : 0 < M) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ≤ (n : ℝ) ∧ 1 ≤ Real.log n ∧
      M * Real.log n ^ (d + 1) ≤ (n : ℝ) ^ (1 / (d : ℝ)) := by
  have hs : (0 : ℝ) < 1 / (d : ℝ) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    exact div_pos one_pos this
  have ho := (isLittleO_log_rpow_rpow_atTop ((d : ℝ) + 1) hs).def (inv_pos.2 hM)
  have hev := (ho.and (Real.tendsto_log_atTop.eventually_ge_atTop 1)).and
    (eventually_ge_atTop (2 : ℝ))
  obtain ⟨X, hX⟩ := eventually_atTop.1 hev
  refine ⟨⌈X⌉₊, fun n hn => ?_⟩
  have hnX : X ≤ n := (Nat.le_ceil X).trans (by exact_mod_cast hn)
  obtain ⟨⟨h1, h2⟩, h3⟩ := hX n hnX
  refine ⟨h3, h2, ?_⟩
  have hL : 0 ≤ Real.log n := by linarith
  have hpow : Real.log n ^ ((d : ℝ) + 1) = Real.log n ^ (d + 1) := by
    exact_mod_cast Real.rpow_natCast (Real.log n) (d + 1)
  simp only [Real.norm_eq_abs] at h1
  rw [abs_of_nonneg (Real.rpow_nonneg hL _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) _), hpow] at h1
  calc M * Real.log n ^ (d + 1) ≤ M * (M⁻¹ * (n : ℝ) ^ (1 / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 hM.le
    _ = (n : ℝ) ^ (1 / (d : ℝ)) := by rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]

/-- For large `n`, every radius `1 ≤ ℓ ≤ A log n` is small against `R`, the ball of radius `ℓ`
carries far fewer than `n` particles, and `ℓ^d log (2 + n)` is at most `R`. -/
private lemma large_n (hd : 2 ≤ d) (A : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ ℓ : ℕ, 1 ≤ ℓ →
    (ℓ : ℝ) ≤ A * Real.log n →
    2 ≤ (n : ℝ) ∧ 0 ≤ Real.log n ∧ 1 ≤ rn d n ∧ (ℓ : ℝ) ≤ rn d n ∧
      (ℓ : ℝ) ^ d * Real.log (2 + n) ≤ rn d n ∧
      ((bigD d : ℝ) + 1) * (2 * (ℓ : ℝ) + 1) ^ d ≤ n ∧ (ℓ : ℝ) ≤ n := by
  obtain ⟨κ, hκ, hκeq⟩ := exists_scale (d := d) (by omega)
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = max A 1 := ⟨_, rfl⟩
  have hA'1 : 1 ≤ A' := by rw [hA']; exact le_max_right _ _
  have hAA' : A ≤ A' := by rw [hA']; exact le_max_left _ _
  have hA'0 : 0 < A' := by linarith
  have hAd0 : 0 < A' ^ d := pow_pos hA'0 d
  have hD0 : (0 : ℝ) < (bigD d : ℝ) + 1 := by positivity
  have h3d0 : (0 : ℝ) < 3 ^ d := by positivity
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm1 : 0 < 2 * A' ^ d * κ := mul_pos (mul_pos two_pos hAd0) hκ
  have hm2 : 0 < ((bigD d : ℝ) + 1) * 3 ^ d * A' ^ d := mul_pos (mul_pos hD0 h3d0) hAd0
  have hm3 : 0 < A' * κ := mul_pos hA'0 hκ
  obtain ⟨N, hN⟩ := eventually_log (d := d) (by omega)
    (2 * A' ^ d * κ + ((bigD d : ℝ) + 1) * 3 ^ d * A' ^ d + A' * κ + κ + 1) (by linarith)
  refine ⟨N, fun n hnN ℓ hℓ1 hℓA => ?_⟩
  obtain ⟨hn2, hL1, hML⟩ := hN n hnN
  have hℓ1r : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have hL0 : 0 ≤ Real.log n := by linarith
  have hLpow : 1 ≤ Real.log n ^ (d + 1) := one_le_pow₀ hL1
  have hLpow0 : 0 ≤ Real.log n ^ (d + 1) := by linarith
  have hterm : ∀ T : ℝ, T ≤ 2 * A' ^ d * κ + ((bigD d : ℝ) + 1) * 3 ^ d * A' ^ d + A' * κ + κ + 1 →
      T * Real.log n ^ (d + 1) ≤ κ * rn d n := fun T hT => by
    rw [← hκeq n]
    exact (mul_le_mul_of_nonneg_right hT hLpow0).trans hML
  have hℓL : (ℓ : ℝ) ≤ A' * Real.log n := hℓA.trans (mul_le_mul_of_nonneg_right hAA' hL0)
  have hLd : Real.log n ^ d ≤ Real.log n ^ (d + 1) := pow_le_pow_right₀ hL1 (Nat.le_succ d)
  have hLL : Real.log n ≤ Real.log n ^ (d + 1) := le_self_pow₀ hL1 (by omega)
  have hrn1 : 1 ≤ rn d n := by
    have := le_of_mul_le_mul_left (hterm κ (by linarith)) hκ
    linarith
  have hℓrn : (ℓ : ℝ) ≤ rn d n := by
    have h1 := hterm (A' * κ) (by linarith)
    have h' : κ * (A' * Real.log n ^ (d + 1)) ≤ κ * rn d n := by linarith
    have h2 := le_of_mul_le_mul_left h' hκ
    have h3 : A' * Real.log n ≤ A' * Real.log n ^ (d + 1) := mul_le_mul_of_nonneg_left hLL hA'0.le
    linarith
  have hlog2 : Real.log (2 + n) ≤ 2 * Real.log n := by
    have h2n : (2 : ℝ) + n ≤ (n : ℝ) ^ 2 := by nlinarith
    calc Real.log (2 + n) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) h2n
      _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
  have hlog20 : 0 ≤ Real.log (2 + n) := Real.log_nonneg (by linarith)
  have hℓd : (ℓ : ℝ) ^ d ≤ A' ^ d * Real.log n ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hℓL d
  have hcpbound : (ℓ : ℝ) ^ d * Real.log (2 + n) ≤ rn d n := by
    have h' : (ℓ : ℝ) ^ d * Real.log (2 + n) ≤ (A' ^ d * Real.log n ^ d) * (2 * Real.log n) :=
      mul_le_mul hℓd hlog2 hlog20 (mul_pos hAd0 (pow_pos (by linarith) d)).le
    have h'' : (A' ^ d * Real.log n ^ d) * (2 * Real.log n) =
        2 * A' ^ d * Real.log n ^ (d + 1) := by ring
    have h1 := hterm (2 * A' ^ d * κ) (by linarith)
    have h3 : κ * (2 * A' ^ d * Real.log n ^ (d + 1)) ≤ κ * rn d n := by linarith
    have h4 := le_of_mul_le_mul_left h3 hκ
    linarith
  have hXn : κ * rn d n ≤ n := by
    rw [← hκeq n]
    have h1d : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc (n : ℝ) ^ (1 / (d : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) h1d
      _ = n := Real.rpow_one _
  have hD : ((bigD d : ℝ) + 1) * (2 * (ℓ : ℝ) + 1) ^ d ≤ n := by
    have hAL : 1 ≤ A' * Real.log n := one_le_mul_of_one_le_of_one_le hA'1 hL1
    have h2l : 2 * (ℓ : ℝ) + 1 ≤ 3 * A' * Real.log n := by linarith
    have hpow : (2 * (ℓ : ℝ) + 1) ^ d ≤ 3 ^ d * A' ^ d * Real.log n ^ (d + 1) :=
      calc (2 * (ℓ : ℝ) + 1) ^ d ≤ (3 * A' * Real.log n) ^ d :=
            pow_le_pow_left₀ (by linarith) h2l d
        _ = 3 ^ d * A' ^ d * Real.log n ^ d := by rw [mul_pow, mul_pow]
        _ ≤ 3 ^ d * A' ^ d * Real.log n ^ (d + 1) :=
            mul_le_mul_of_nonneg_left hLd (mul_pos h3d0 hAd0).le
    have h1 := hterm (((bigD d : ℝ) + 1) * 3 ^ d * A' ^ d) (by linarith)
    calc ((bigD d : ℝ) + 1) * (2 * (ℓ : ℝ) + 1) ^ d
        ≤ ((bigD d : ℝ) + 1) * (3 ^ d * A' ^ d * Real.log n ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left hpow hD0.le
      _ = ((bigD d : ℝ) + 1) * 3 ^ d * A' ^ d * Real.log n ^ (d + 1) := by ring
      _ ≤ κ * rn d n := h1
      _ ≤ n := hXn
  have hℓn : (ℓ : ℝ) ≤ n := by
    have h1' : 2 * (ℓ : ℝ) + 1 ≤ (2 * (ℓ : ℝ) + 1) ^ d := le_self_pow₀ (by linarith) (by omega)
    have h2' : (2 * (ℓ : ℝ) + 1) ^ d ≤ ((bigD d : ℝ) + 1) * (2 * (ℓ : ℝ) + 1) ^ d :=
      le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    linarith
  exact ⟨hn2, hL0, hrn1, hℓrn, hcpbound, hD, hℓn⟩

/-! ## The theorem -/

set_option maxHeartbeats 400000 in
/-- For a signed input `n δ₀ + p`, the full cycles `q` of a finished configuration satisfy
`q ≤ C R` on the unit shell `|x| ≥ R - 1` and beyond. The function
`P = (2d q + g * E - g * p) / K` minus the radial function `γ` is harmonic on the sending set, and
the maximum principle bounds `q` on the shell; beyond it `q` is subharmonic and the maximum principle
carries the bound outwards. -/
theorem row12_of (h1 : Row01) (h3 : Row03) (h8 : Row08) (h18 : Row18) : Row12 := by
  intro d hd A
  obtain ⟨C₁, n₁, h₁⟩ := h1 d hd (max A 3)
  obtain ⟨C₃, _, n₃, _, h₃⟩ := h3 d hd
  obtain ⟨N, hN⟩ := large_n hd A
  obtain ⟨C₁', hC₁'⟩ : ∃ c : ℝ, c = max C₁ 0 := ⟨_, rfl⟩
  obtain ⟨C₃', hC₃'⟩ : ∃ c : ℝ, c = max C₃ 0 := ⟨_, rfl⟩
  have hC₁le : C₁ ≤ C₁' := by rw [hC₁']; exact le_max_left _ _
  have hC₁0 : 0 ≤ C₁' := by rw [hC₁']; exact le_max_right _ _
  have hC₃le : C₃ ≤ C₃' := by rw [hC₃']; exact le_max_left _ _
  have hC₃0 : 0 ≤ C₃' := by rw [hC₃']; exact le_max_right _ _
  have hK2 : 2 * d ≤ bigK d := by unfold bigK; exact Nat.le_add_left _ _
  have hK2r : 2 * (d : ℝ) ≤ bigK d := by exact_mod_cast hK2
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : (0 : ℝ) < bigK d := by linarith
  have hKC0 : 0 ≤ 2 * (bigK d : ℝ) * C₃' := mul_nonneg (mul_nonneg zero_le_two hK.le) hC₃0
  have hC0 : 0 ≤ 2 * (bigK d : ℝ) * C₃' + 4 * C₁' := by linarith
  refine ⟨2 * (bigK d : ℝ) * C₃' + 4 * C₁', max (max n₁ n₃) N, ?_⟩
  intro n hn ℓ p hsig F hF x hx
  have hn₁ : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₃ : n₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnN : N ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hℓ1, hℓA, hp⟩ := hsig
  obtain ⟨hn2, hL0, hrn1, hℓrn, hcpbound, hD, hℓn⟩ := hN n hnN ℓ hℓ1 hℓA
  have hrn0 : 0 ≤ rn d n := by linarith
  have hlog20 : 0 ≤ Real.log (2 + n) := Real.log_nonneg (by linarith)
  /- The facts about finished runs. -/
  have h8d := h8 d hd
  have hsupp : (Function.support (point (d := d) n + p)).Finite := by
    refine (box d ℓ).finite_toSet.subset fun y hy => ?_
    rw [Function.mem_support] at hy
    by_contra hyB
    exact hy (input_eq_zero hp fun h => hyB (Finset.mem_coe.2 (mem_box h)))
  obtain ⟨hKh, hSfin, hcard, hpos⟩ := (h8d.2.1 _ hsupp).2 F hF.run
  have hF0 : ∀ y, 0 ≤ F y := h8d.1 _ _ hF.run
  have hq0 : ∀ y, (0 : ℝ) ≤ full F y := fun y => by
    have : 0 ≤ full F y := by
      unfold full
      exact Int.ediv_nonneg (hF0 y) (by positivity)
    exact_mod_cast this
  have hq_out : ∀ y, ¬ 0 < F y → full F y = 0 := fun y hy => by
    have : F y = 0 := by have := hF0 y; omega
    simp [full, this]
  have hheight : ∀ y, 0 < F y → height (point (d := d) n + p) F y = bigK d := fun y hy =>
    le_antisymm (hF.stop y) (hKh y hy)
  have hlq : ∀ y, (zd d).laplacian (fun z => (full F z : ℝ)) y =
      ((height (point (d := d) n + p) F y - (point (d := d) n + p) y + errE F y : ℤ) : ℝ) :=
    fun y => (h8d.2.2 _ F y).1
  have hEb : ∀ y, |errE F y| ≤ 2 * d := fun y => (h8d.2.2 (point (d := d) n + p) F y).2
  /- The size of the sending set. -/
  have hcardZ : (bigK d : ℤ) * {x | 0 < F x}.ncard ≤ 2 * n := by
    have hsum := sum_input_le (n := n) hp
    have hDZ : ((bigD d : ℤ) + 1) * (((2 * ℓ + 1) ^ d : ℕ) : ℤ) ≤ n := by exact_mod_cast hD
    linarith
  have hcardR : (bigK d : ℝ) * {x | 0 < F x}.ncard ≤ 2 * n := by exact_mod_cast hcardZ
  have hcardn : ({x | 0 < F x}.ncard : ℝ) ≤ n := by
    have hK2' : (2 : ℝ) ≤ bigK d := by linarith
    have := mul_le_mul_of_nonneg_right hK2' (Nat.cast_nonneg (α := ℝ) {x | 0 < F x}.ncard)
    linarith
  have hsuppF : Function.support F = {x | 0 < F x} := by
    ext y
    simp only [Function.mem_support, Set.mem_setOf_eq]
    have := hF0 y
    constructor <;> intro h <;> omega
  have hcardF : ((Function.support F).ncard : ℝ) ≤ max A 3 * ((n : ℝ) / bigK d) := by
    rw [hsuppF]
    have h' : ({x | 0 < F x}.ncard : ℝ) ≤ 2 * n / bigK d := by
      rw [le_div_iff₀ hK]
      linarith
    calc ({x | 0 < F x}.ncard : ℝ) ≤ 2 * n / bigK d := h'
      _ = 2 * ((n : ℝ) / bigK d) := by ring
      _ ≤ max A 3 * ((n : ℝ) / bigK d) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_right A 3]) (by positivity)
  have hFfin : (Function.support F).Finite := by rw [hsuppF]; exact hSfin
  have hE := (h₁ n hn₁).1 F hFfin hcardF
  have hsig' : Signed (max A 3) n ℓ p :=
    ⟨hℓ1, hℓA.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0), hp⟩
  have hP := (h₁ n hn₁).2 ℓ p hsig'
  have hγ := h₃ n hn₃
  have hloc : ∀ y, 0 < F y → ‖cellPoint y‖ ≤ ℓ + n := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := hpos y hy
    have hzℓ : ‖cellPoint z‖ ≤ ℓ := by
      by_contra h
      rw [input_eq_zero hp h] at hz
      exact lt_irrefl _ hz
    rw [cp_sub] at hyz
    have := norm_sub_norm_le (cellPoint y) (cellPoint z)
    linarith
  have hcp : ∀ y, ‖cellPoint y‖ ≤ ℓ + n + 1 → |conv p y| ≤ C₁' * rn d n := by
    intro y hy
    have hpos3 : ‖cellPoint y‖ ≤ max A 3 * n := by
      have : (3 : ℝ) * n ≤ max A 3 * n :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      linarith
    calc |conv p y| ≤ C₁ * (ℓ : ℝ) ^ d * Real.log (2 + n) := (hP y).2 hpos3
      _ ≤ C₁' * ((ℓ : ℝ) ^ d * Real.log (2 + n)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hC₁le (mul_nonneg (by positivity) hlog20)
      _ ≤ C₁' * rn d n := mul_le_mul_of_nonneg_left hcpbound hC₁0
  have hce : ∀ y, |conv (errE F) y| ≤ C₁' * rn d n := fun y =>
    ((hE y).1).trans (mul_le_mul_of_nonneg_right hC₁le hrn0)
  /- The shell: the maximum principle for `γ - P` on the sending set. -/
  have step1 : ∀ x, 0 < F x → |‖cellPoint x‖ - rn d n| ≤ 1 →
      (full F x : ℝ) ≤ (2 * (bigK d : ℝ) * C₃' + 4 * C₁') * rn d n := by
    intro x hxS hxr
    have hf : ∀ z ∈ {y | 0 < F y}, (zd d).laplacian (fun y => gam d n y -
        (2 * d * (full F y : ℝ) + conv (errE F) y - conv p y) / bigK d) z ≤ 0 := by
      intro z hz
      have hz' : 0 < F z := hz
      have hpt : ((point (d := d) n z : ℤ) : ℝ) = (n : ℝ) * (if z = 0 then 1 else 0) := by
        by_cases hz0 : z = 0
        · subst hz0
          simp [point]
        · simp [point, hz0]
      have hqz : (zd d).laplacian (fun y => (full F y : ℝ)) z =
          (bigK d : ℝ) - ((n : ℝ) * (if z = 0 then 1 else 0) + (p z : ℝ)) + (errE F z : ℝ) := by
        rw [hlq z, hheight z hz', Pi.add_apply, ← hpt, Int.cast_add, Int.cast_sub, Int.cast_add,
          Int.cast_natCast]
      exact lap_balance hK.ne' (hγ z).1 hqz (hE z).2 (hP z).1
    obtain ⟨y, ⟨hyS, s, hsS, hsy⟩, hfy⟩ :=
      h18 d (by omega) {y | 0 < F y} hSfin ⟨x, hxS⟩ _ hf x hxS
    have hfy' : gam d n y - (2 * d * (full F y : ℝ) + conv (errE F) y - conv p y) / bigK d ≤
        gam d n x - (2 * d * (full F x : ℝ) + conv (errE F) x - conv p x) / bigK d := hfy
    have hyS' : ¬ 0 < F y := hyS
    have hqy : (full F y : ℝ) = 0 := by rw [hq_out y hyS', Int.cast_zero]
    have hys := (norm_le_of_adj hsy).1
    have hsl := hloc s hsS
    have hxl := hloc x hxS
    exact shell_arith hK hrn1 hC₃0 hdr (hq0 x) hqy hfy' (hce x) (hce y)
      (hcp x (by linarith)) (hcp y (by linarith))
      ((abs_le.1 ((hγ x).2.2.1 hxr)).2.trans hC₃le) ((neg_le_neg hC₃le).trans (hγ y).2.1)
  /- Beyond the shell: the maximum principle for `-q`. -/
  by_cases hxS : 0 < F x
  · by_cases hxr : ‖cellPoint x‖ ≤ rn d n
    · exact step1 x hxS (abs_le.2 ⟨by linarith, by linarith⟩)
    · push Not at hxr
      have hU : ∀ z ∈ {y | 0 < F y ∧ rn d n < ‖cellPoint y‖},
          (zd d).laplacian (fun y => -(full F y : ℝ)) z ≤ 0 := by
        intro z hz
        have hz' : 0 < F z ∧ rn d n < ‖cellPoint z‖ := hz
        have hzℓ : ¬ ‖cellPoint z‖ ≤ ℓ := by
          have := hz'.2
          linarith
        rw [lap_neg (fun y => (full F y : ℝ)) z, hlq z, hheight z hz'.1, input_eq_zero hp hzℓ]
        have hEz := (abs_le.1 (hEb z)).1
        have hint : (0 : ℤ) ≤ (bigK d : ℤ) - 0 + errE F z := by omega
        have : (0 : ℝ) ≤ (((bigK d : ℤ) - 0 + errE F z : ℤ) : ℝ) := by exact_mod_cast hint
        linarith
      have hxU : x ∈ {y | 0 < F y ∧ rn d n < ‖cellPoint y‖} := ⟨hxS, hxr⟩
      obtain ⟨y, ⟨hyU, z, hzU, hzy⟩, hfy⟩ := h18 d (by omega)
        {y | 0 < F y ∧ rn d n < ‖cellPoint y‖} (hSfin.subset fun z hz => hz.1)
        ⟨x, hxU⟩ _ hU x hxU
      have hfy' : -(full F y : ℝ) ≤ -(full F x : ℝ) := hfy
      have hqy : (full F y : ℝ) ≤ (2 * (bigK d : ℝ) * C₃' + 4 * C₁') * rn d n := by
        by_cases hyS : 0 < F y
        · have hyr : ‖cellPoint y‖ ≤ rn d n := by
            by_contra h
            exact hyU ⟨hyS, not_le.1 h⟩
          have hzy' := (norm_le_of_adj hzy).2
          have hz2 : rn d n < ‖cellPoint z‖ := hzU.2
          exact step1 y hyS (abs_le.2 ⟨by linarith, by linarith⟩)
        · rw [hq_out y hyS, Int.cast_zero]
          exact mul_nonneg hC0 hrn0
      linarith
  · rw [hq_out x hxS, Int.cast_zero]
    exact mul_nonneg hC0 hrn0

end LaplacianGrowth.PeriodicBall
