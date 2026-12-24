/-
`LowHighSplit` of `GoodScaleCut.lean`: the splitting of a periodic function into low and high
frequencies (l.559-563).

A frequency is low at scale `i` when the sum `σ` of the squares of the sines which gives the symbol
of the Laplacian is at most `4^(-i)`. The third differences of a character cost `(4σ)^3` and the
Laplacian costs `(2σ/d)^2`, so for one frequency both sums over the scales are geometric.
-/
import ArwStacks.GoodScaleCut

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwStacks

open GoodScaleCut

variable {d : ℕ}

private lemma low_sum (σ : ℝ) (_hσ : 0 ≤ σ) (I : ℕ) :
    ∑ i ∈ Finset.range I, (if σ * 4 ^ i ≤ 1 then (4 : ℝ) ^ i * σ else 0)
      ≤ min ((4 : ℝ) ^ I * σ / 3) (4 / 3) := by
  induction I with
  | zero => simpa using le_min (by positivity : (0 : ℝ) ≤ σ / 3) (by norm_num : (0 : ℝ) ≤ 4 / 3)
  | succ I ih =>
    have h1 := ih.trans (min_le_left _ _)
    have h2 := ih.trans (min_le_right _ _)
    have h3 : 0 ≤ (4 : ℝ) ^ I * σ := by positivity
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs with h
    · rw [mul_comm] at h
      exact le_min (by linarith) (by linarith)
    · exact le_min (by linarith) (by linarith)

private lemma high_sum (σ : ℝ) (_hσ : 0 ≤ σ) (I : ℕ) :
    ∑ i ∈ Finset.range I, (if σ * 4 ^ i ≤ 1 then 0 else ((16 : ℝ) ^ i)⁻¹)
      + 16 / 15 * min (σ ^ 2) ((16 : ℝ) ^ I)⁻¹ ≤ 16 / 15 * σ ^ 2 := by
  induction I with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  | succ I ih =>
    have h16 : ((16 : ℝ) ^ (I + 1))⁻¹ = ((16 : ℝ) ^ I)⁻¹ / 16 := by
      rw [pow_succ, mul_inv, div_eq_mul_inv]
    have h0 : 0 ≤ ((16 : ℝ) ^ I)⁻¹ := by positivity
    rw [Finset.sum_range_succ]
    split_ifs with h
    · have : min (σ ^ 2) ((16 : ℝ) ^ (I + 1))⁻¹ ≤ min (σ ^ 2) ((16 : ℝ) ^ I)⁻¹ :=
        min_le_min le_rfl (by rw [h16]; linarith)
      linarith
    · have h1 : ((16 : ℝ) ^ I)⁻¹ ≤ σ ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have h2 : (σ * 4 ^ I) ^ 2 = σ ^ 2 * 16 ^ I := by
          rw [mul_pow, ← pow_mul, mul_comm I, pow_mul]
          norm_num
        rw [← h2]
        exact one_le_pow₀ (not_le.1 h).le
      rw [min_eq_right h1] at ih
      have := min_le_right (σ ^ 2) ((16 : ℝ) ^ (I + 1))⁻¹
      rw [h16] at this ⊢
      linarith

/-- For one frequency the sum over the scales is at most `90 σ^2`. -/
private lemma weight_sum (σ : ℝ) (hσ : 0 ≤ σ) (I : ℕ) :
    ∑ i ∈ Finset.range I,
        (if σ * 4 ^ i ≤ 1 then (4 : ℝ) ^ i * (4 * σ) ^ 3 else ((16 : ℝ) ^ i)⁻¹) ≤ 90 * σ ^ 2 := by
  have h : ∀ i : ℕ, (if σ * 4 ^ i ≤ 1 then (4 : ℝ) ^ i * (4 * σ) ^ 3 else ((16 : ℝ) ^ i)⁻¹)
      = 64 * σ ^ 2 * (if σ * 4 ^ i ≤ 1 then (4 : ℝ) ^ i * σ else 0)
        + (if σ * 4 ^ i ≤ 1 then 0 else ((16 : ℝ) ^ i)⁻¹) := by
    intro i
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left ((low_sum σ hσ I).trans (min_le_right _ _))
    (show (0 : ℝ) ≤ 64 * σ ^ 2 by positivity)
  have h2 := high_sum σ hσ I
  have h3 : 0 ≤ min (σ ^ 2) ((16 : ℝ) ^ I)⁻¹ := le_min (sq_nonneg _) (by positivity)
  nlinarith [sq_nonneg σ]

/-- The sum of the squares of the sines at the frequency `m`. -/
private noncomputable def sig (L : ℕ) (m : Site d) : ℝ :=
  ∑ k, Real.sin (Real.pi * m k / L) ^ 2

/-- The trigonometric series with coefficients `w`. -/
private noncomputable def Z (L : ℕ) (w : Site d → ℂ) (x : Site d) : ℂ :=
  ∑ m ∈ cube d L, w m * wave L m x

private lemma wave_add (L : ℕ) (m x y : Site d) :
    wave L m (x + y) = wave L m x * wave L m y := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast [Pi.add_apply]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

private lemma wave_single (L : ℕ) (m : Site d) (k : Fin d) (j : ℤ) :
    wave L m (Pi.single k j)
      = Complex.exp (Complex.I * ((j * (2 * Real.pi * m k / L) : ℝ) : ℂ)) := by
  unfold wave
  have h : ∑ l, m l * (Pi.single k j : Site d) l = m k * j := by
    simp [Pi.single_apply]
  rw [h]
  congr 1
  push_cast
  ring

private lemma Z_shift (L : ℕ) (w : Site d → ℂ) (x e : Site d) :
    Z L w (x + e) = Z L (fun m => w m * wave L m e) x := by
  unfold Z
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [wave_add]
  ring

/-- A difference of a series is the series with multiplied coefficients. -/
private lemma re_diff (L : ℕ) (w : Site d → ℂ) (k : Fin d) :
    (fun x => (Z L w (x + Pi.single k 1)).re - (Z L w x).re)
      = fun x => (Z L (fun m => w m * (wave L m (Pi.single k 1) - 1)) x).re := by
  funext x
  rw [← Complex.sub_re, Z_shift]
  congr 1
  unfold Z
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

private lemma norm_diff (L : ℕ) (m : Site d) (k : Fin d) :
    ‖wave L m (Pi.single k 1) - 1‖ ^ 2 = 4 * Real.sin (Real.pi * m k / L) ^ 2 := by
  rw [wave_single, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs, mul_pow]
  have : ((1 : ℤ) : ℝ) * (2 * Real.pi * m k / L) / 2 = Real.pi * m k / L := by
    push_cast; ring
  rw [this]
  norm_num

/-- The symbol of the Laplacian. -/
private lemma symbol [NeZero d] (L : ℕ) (m : Site d) :
    (1 : ℂ) - (∑ p : Fin d × Bool, wave L m (Pi.single p.1 (if p.2 then 1 else -1))) / (2 * d)
      = ((2 / d * sig L m : ℝ) : ℂ) := by
  have h1 : ∀ k : Fin d,
      ∑ s : Bool, wave L m (Pi.single k (if s then 1 else -1))
        = ((2 - 4 * Real.sin (Real.pi * m k / L) ^ 2 : ℝ) : ℂ) := by
    intro k
    have h2 : (2 - 4 * Real.sin (Real.pi * m k / L) ^ 2 : ℝ)
        = 2 * Real.cos (2 * Real.pi * m k / L) := by
      have : 2 * Real.pi * m k / L = 2 * (Real.pi * m k / L) := by ring
      rw [this, Real.cos_two_mul, Real.cos_sq']
      ring
    rw [h2, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [wave_single, wave_single]
    push_cast
    rw [Complex.two_cos]
    congr 2 <;> ring
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun k _ => h1 k]
  unfold sig
  push_cast
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

theorem LowHighSplit_of : TorusFourier → LowHighSplit := by
  intro hT d hd
  have : NeZero d := ⟨by omega⟩
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  refine ⟨25 * (d : ℝ) ^ 2, by positivity, fun L hL F hF => ?_⟩
  obtain ⟨hex, hpar⟩ := hT d L hL
  obtain ⟨c, hc⟩ := hex F hF
  have hFZ : ∀ x, (F x : ℂ) = Z L c x := hc
  set lw : ℕ → Site d → ℂ := fun i m => if sig L m * 4 ^ i ≤ 1 then c m else 0 with hlw
  set hw : ℕ → Site d → ℂ := fun i m => if sig L m * 4 ^ i ≤ 1 then 0 else c m with hhw
  refine ⟨fun i x => (Z L (lw i) x).re, fun i x => (Z L (hw i) x).re, fun i => ?_, fun I => ?_⟩
  · funext x
    have h : Z L (lw i) x + Z L (hw i) x = Z L c x := by
      unfold Z
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hlw, hhw]
      split_ifs <;> ring
    rw [Pi.add_apply, ← Complex.add_re, h, ← hFZ, Complex.ofReal_re]
  -- Parseval bounds the square sum of the real part of a series
  have hre : ∀ w : Site d → ℂ, ∑ x ∈ cube d L, (Z L w x).re ^ 2
      ≤ (L : ℝ) ^ d * ∑ m ∈ cube d L, ‖w m‖ ^ 2 := by
    intro w
    rw [← hpar w]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hhi : ∀ i, ∑ x ∈ cube d L, (Z L (hw i) x).re ^ 2
      ≤ (L : ℝ) ^ d * ∑ m ∈ cube d L, ‖c m‖ ^ 2 * (if sig L m * 4 ^ i ≤ 1 then 0 else 1) := by
    intro i
    refine (hre _).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hhw]
    split_ifs <;> simp
  have hlo : ∀ i, thirdEnergyT L (fun x => (Z L (lw i) x).re)
      ≤ (L : ℝ) ^ d * ∑ m ∈ cube d L,
          ‖c m‖ ^ 2 * (if sig L m * 4 ^ i ≤ 1 then (4 * sig L m) ^ 3 else 0) := by
    intro i
    set μ : Site d → Fin d → ℂ := fun m k => wave L m (Pi.single k 1) - 1 with hμ
    have h1 : ∀ a b e : Fin d, ∑ x ∈ cube d L, fdiff [a, b, e] (fun x => (Z L (lw i) x).re) x ^ 2
        ≤ (L : ℝ) ^ d * ∑ m ∈ cube d L,
            ‖lw i m‖ ^ 2 * (‖μ m a‖ ^ 2 * ‖μ m b‖ ^ 2 * ‖μ m e‖ ^ 2) := by
      intro a b e
      have hstep : ∀ (w : Site d → ℂ) (k : Fin d) (ks : List (Fin d)),
          fdiff (k :: ks) (fun x => (Z L w x).re)
            = fdiff ks (fun x => (Z L (fun m => w m * μ m k) x).re) :=
        fun w k ks => congrArg (fdiff ks) (re_diff L w k)
      have h2 : fdiff [a, b, e] (fun x => (Z L (lw i) x).re)
          = fun x => (Z L (fun m => lw i m * μ m a * μ m b * μ m e) x).re := by
        rw [hstep, hstep, hstep]
        rfl
      rw [h2]
      refine (hre _).trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [norm_mul]
      ring
    have h3 : ∀ m : Site d, ∑ a, ∑ b, ∑ e, ‖μ m a‖ ^ 2 * ‖μ m b‖ ^ 2 * ‖μ m e‖ ^ 2
        = (4 * sig L m) ^ 3 := by
      intro m
      have h4 : ∑ k, ‖μ m k‖ ^ 2 = 4 * sig L m := by
        unfold sig
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => norm_diff L m k
      rw [← h4, pow_succ, sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    have h5 : ∀ g : Site d → Fin d → Fin d → Fin d → ℝ,
        ∑ a, ∑ b, ∑ e, (L : ℝ) ^ d * ∑ m ∈ cube d L, g m a b e
          = (L : ℝ) ^ d * ∑ m ∈ cube d L, ∑ a, ∑ b, ∑ e, g m a b e := by
      intro g
      simp only [Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := cube d L)]
    unfold thirdEnergyT
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun e _ => h1 a b e).trans_eq ((h5 _).trans ?_)
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show ∑ a, ∑ b, ∑ e, ‖lw i m‖ ^ 2 * (‖μ m a‖ ^ 2 * ‖μ m b‖ ^ 2 * ‖μ m e‖ ^ 2)
        = ‖lw i m‖ ^ 2 * ∑ a, ∑ b, ∑ e, ‖μ m a‖ ^ 2 * ‖μ m b‖ ^ 2 * ‖μ m e‖ ^ 2 by
      simp only [Finset.mul_sum], h3]
    simp only [hlw]
    split_ifs <;> simp
  -- the Laplacian
  have hlap : ∀ x, (lap F x : ℂ) = Z L (fun m => c m * ((2 / d * sig L m : ℝ) : ℂ)) x := by
    intro x
    have hnbr : ∀ p : Fin d × Bool,
        nbr x p = x + Pi.single p.1 (if p.2 then 1 else -1) := by
      intro p
      funext l
      by_cases h : l = p.1
      · subst h
        cases hp : p.2 <;> simp [nbr, hp]
      · simp [nbr, h]
    unfold lap nbrAvg
    push_cast
    rw [hFZ, Finset.sum_congr rfl fun p _ => by rw [hFZ, hnbr p, Z_shift]]
    unfold Z
    rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h : (1 : ℂ) - (∑ p : Fin d × Bool,
          wave L m (Pi.single p.1 (if p.2 then 1 else -1))) / (2 * d)
        = 2 / d * (sig L m : ℂ) := by
      rw [symbol L m]; push_cast; ring
    beta_reduce
    rw [← h, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hR : ∑ x ∈ cube d L, lap F x ^ 2
      = (L : ℝ) ^ d * ∑ m ∈ cube d L, ‖c m‖ ^ 2 * (2 / d * sig L m) ^ 2 := by
    have h1 : ∀ x, lap F x ^ 2
        = ‖Z L (fun m => c m * ((2 / d * sig L m : ℝ) : ℂ)) x‖ ^ 2 := by
      intro x
      rw [← hlap, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl fun x _ => h1 x]
    refine (hpar _).trans ?_
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsig : ∀ m : Site d, 0 ≤ sig L m := fun m => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hterm : ∀ i : ℕ, (∑ x ∈ cube d L, (Z L (hw i) x).re ^ 2) / ((2 : ℝ) ^ i) ^ 4
        + ((2 : ℝ) ^ i) ^ 2 * thirdEnergyT L (fun x => (Z L (lw i) x).re)
      ≤ (L : ℝ) ^ d * ∑ m ∈ cube d L, ‖c m‖ ^ 2 *
          (if sig L m * 4 ^ i ≤ 1 then (4 : ℝ) ^ i * (4 * sig L m) ^ 3 else ((16 : ℝ) ^ i)⁻¹) := by
    intro i
    have e4 : ((2 : ℝ) ^ i) ^ 4 = 16 ^ i := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e2 : ((2 : ℝ) ^ i) ^ 2 = 4 ^ i := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e4, e2]
    refine (add_le_add (div_le_div_of_nonneg_right (hhi i) (by positivity))
      (mul_le_mul_of_nonneg_left (hlo i) (by positivity))).trans_eq ?_
    rw [mul_div_assoc, mul_left_comm, ← mul_add, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, hR, mul_left_comm, Finset.mul_sum _ _ (25 * (d : ℝ) ^ 2)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (weight_sum _ (hsig m) I) (sq_nonneg _)).trans ?_
  have h : 25 * (d : ℝ) ^ 2 * (‖c m‖ ^ 2 * (2 / d * sig L m) ^ 2)
      = ‖c m‖ ^ 2 * (100 * sig L m ^ 2) := by
    field_simp
    ring
  rw [h]
  exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (sig L m)]) (sq_nonneg _)

end ArwStacks
