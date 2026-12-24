-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
W04: the variance and covariance bounds behind eq:edge (l.612-629 of the text),
for a difference of a spatial and a time change.
-/
import D4.Pieces.Walk
import D4.Pieces.Scales
import D4.Proofs.Shared.ScaleFacts

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The difference of two values of the kernel, for scales at least one. -/
theorem W04_edge_Kdiff {χ : ℝ → ℝ} (hχ : ∀ t, 0 ≤ χ t) {C6 t : ℝ} (ht : 1 ≤ t)
    (h0 : 0 < Klat χ t 0) (h1 : Klat χ t 0 ≤ 1 + C6) (_hC6 : 0 ≤ C6)
    (hdec : ∀ z : Z4, Klat χ t 0 - Klat χ t z ≤ C6 * (‖toE z‖ ^ 2 / t ^ 2)) (u v : Z4) :
    |Klat χ t u - Klat χ t v| ≤ (C6 + (1 + C6) / 2) * ‖toE (u - v)‖ / t := by
  have ht0 : 0 < t := by linarith
  rcases eq_or_ne u v with huv | huv
  · subst huv
    simp [W04_edge_toE_zero]
  have hw : 1 ≤ ‖toE (u - v)‖ := W04_edge_one_le (sub_ne_zero.2 huv)
  set lm : ℝ := ‖toE (u - v)‖ / t with hlm
  have hlm0 : 0 < lm := div_pos (by linarith) ht0
  set c : ℝ := ((2 * Real.pi) ^ 4)⁻¹ with hcdef
  have hc0 : 0 < c := by positivity
  have hK : ∀ z : Z4, Klat χ t z =
      c * ∫ ξ in torusBox, Real.cos (inner ℝ (toE z) ξ) * Khat χ t ξ := fun _ => rfl
  have hint0 : Integrable (fun ξ => Khat χ t ξ) (volume.restrict torusBox) := by
    refine Integrable.of_integral_ne_zero fun h => ?_
    have h' : Klat χ t 0 = 0 := by
      rw [hK]
      simp [W04_edge_toE_zero, h]
    exact h0.ne' h'
  have hint : ∀ z : Z4, Integrable (fun ξ => Real.cos (inner ℝ (toE z) ξ) * Khat χ t ξ)
      (volume.restrict torusBox) := fun z =>
    hint0.bdd_mul (c := 1)
      (Real.continuous_cos.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  set J : Z4 → ℝ := fun z => ∫ ξ in torusBox, Real.cos (inner ℝ (toE z) ξ) * Khat χ t ξ
    with hJ
  have hJ0 : J 0 = ∫ ξ in torusBox, Khat χ t ξ := by
    simp [hJ, W04_edge_toE_zero]
  have hbound : |J u - J v| ≤ lm⁻¹ * (J 0 - J (u - v)) + lm / 2 * J 0 := by
    have hR : Integrable (fun ξ => lm⁻¹ * (Khat χ t ξ -
        Real.cos (inner ℝ (toE (u - v)) ξ) * Khat χ t ξ) + lm / 2 * Khat χ t ξ)
        (volume.restrict torusBox) :=
      ((hint0.sub (hint (u - v))).const_mul _).add (hint0.const_mul _)
    have hle : ‖∫ ξ in torusBox, (Real.cos (inner ℝ (toE u) ξ) * Khat χ t ξ -
        Real.cos (inner ℝ (toE v) ξ) * Khat χ t ξ)‖ ≤
        ∫ ξ in torusBox, (lm⁻¹ * (Khat χ t ξ -
          Real.cos (inner ℝ (toE (u - v)) ξ) * Khat χ t ξ) + lm / 2 * Khat χ t ξ) := by
      refine norm_integral_le_of_norm_le hR (ae_of_all _ fun ξ => ?_)
      have hK0 := W04_edge_Khat_nonneg hχ t ξ
      set α : ℝ := inner ℝ (toE u) ξ with hα
      set β : ℝ := inner ℝ (toE v) ξ with hβ
      have hαβ : inner ℝ (toE (u - v)) ξ = α - β := by
        rw [W04_edge_toE_sub, inner_sub_left]
      rw [hαβ, ← sub_mul, norm_mul, Real.norm_of_nonneg hK0, Real.norm_eq_abs]
      have hsq : (Real.cos α - Real.cos β) ^ 2 ≤ 2 * (1 - Real.cos (α - β)) := by
        rw [Real.cos_sub]
        nlinarith [Real.sin_sq_add_cos_sq α, Real.sin_sq_add_cos_sq β,
          sq_nonneg (Real.sin α - Real.sin β)]
      have hamgm : |Real.cos α - Real.cos β| ≤
          lm⁻¹ * (1 - Real.cos (α - β)) + lm / 2 := by
        have h2 : 2 * lm * |Real.cos α - Real.cos β| ≤
            (Real.cos α - Real.cos β) ^ 2 + lm ^ 2 := by
          nlinarith [sq_nonneg (|Real.cos α - Real.cos β| - lm),
            sq_abs (Real.cos α - Real.cos β)]
        have h3 : lm⁻¹ * (1 - Real.cos (α - β)) + lm / 2 =
            (2 * (1 - Real.cos (α - β)) + lm ^ 2) / (2 * lm) := by
          field_simp
        rw [h3, le_div_iff₀ (by positivity)]
        linarith
      calc |Real.cos α - Real.cos β| * Khat χ t ξ
          ≤ (lm⁻¹ * (1 - Real.cos (α - β)) + lm / 2) * Khat χ t ξ :=
            mul_le_mul_of_nonneg_right hamgm hK0
        _ = _ := by ring
    rw [integral_sub (hint u) (hint v), Real.norm_eq_abs] at hle
    have hA : Integrable (fun ξ => lm⁻¹ * (Khat χ t ξ -
        Real.cos (inner ℝ (toE (u - v)) ξ) * Khat χ t ξ)) (volume.restrict torusBox) :=
      (hint0.sub (hint (u - v))).const_mul _
    have hB : Integrable (fun ξ => lm / 2 * Khat χ t ξ) (volume.restrict torusBox) :=
      hint0.const_mul _
    rw [integral_add hA hB, integral_const_mul, integral_const_mul,
      integral_sub hint0 (hint (u - v)), ← hJ0] at hle
    exact hle
  have hmain : |Klat χ t u - Klat χ t v| ≤
      lm⁻¹ * (Klat χ t 0 - Klat χ t (u - v)) + lm / 2 * Klat χ t 0 := by
    have hKJ : ∀ z, Klat χ t z = c * J z := hK
    rw [hKJ u, hKJ v, hKJ 0, hKJ (u - v), ← mul_sub, abs_mul, abs_of_pos hc0]
    calc c * |J u - J v| ≤ c * (lm⁻¹ * (J 0 - J (u - v)) + lm / 2 * J 0) :=
          mul_le_mul_of_nonneg_left hbound hc0.le
      _ = _ := by ring
  have h2 : lm⁻¹ * (Klat χ t 0 - Klat χ t (u - v)) ≤ C6 * lm := by
    have h := hdec (u - v)
    have e : C6 * (‖toE (u - v)‖ ^ 2 / t ^ 2) = lm * (C6 * lm) := by
      rw [hlm]; ring
    rw [inv_mul_le_iff₀ hlm0]
    linarith
  have h3 : lm / 2 * Klat χ t 0 ≤ lm / 2 * (1 + C6) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have e : (C6 + (1 + C6) / 2) * ‖toE (u - v)‖ / t = C6 * lm + lm / 2 * (1 + C6) := by
    rw [hlm]; ring
  rw [e]
  linarith

/-! ### Integrals over scale intervals -/

namespace W04_edge_Facts

variable {χ : ℝ → ℝ} {B C6 c4 : ℝ}

/-- `∫_b^N (f_u - f_v)` when `t |K_t u - K_t v| ≤ A` beyond one, with a power. -/
theorem tail_le (_F : W04_edge_Facts χ B C6 c4) {N b A : ℝ} {u v : Z4} {k : ℕ}
    (hk : 1 ≤ k) (_hb : 0 ≤ b) (hbN : b ≤ N) (hN : 1 ≤ N) (hA : 0 ≤ A)
    (hbound : ∀ t : ℝ, 1 ≤ t → |Klat χ t u - Klat χ t v| ≤ A / t ^ k) :
    |∫ t in max 1 b..N, (W04_edge_f χ u t - W04_edge_f χ v t)| ≤ A * ((max 1 b) ^ k)⁻¹ := by
  set d : ℝ := max 1 b with hd
  have hd1 : 1 ≤ d := le_max_left _ _
  have hd0 : (0 : ℝ) < d := by linarith
  have hdN : d ≤ N := max_le hN hbN
  have hpos : ∀ q ∈ Set.uIcc d N, 0 < q := fun q hq => by
    rw [Set.uIcc_of_le hdN] at hq
    linarith [hq.1]
  have hcont : IntervalIntegrable (fun q : ℝ => A * (q ^ (k + 1))⁻¹) volume d N := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_pow _) fun q hq =>
      (pow_pos (hpos q hq) _).ne')
  have h1 : ‖∫ t in d..N, (W04_edge_f χ u t - W04_edge_f χ v t)‖ ≤
      ∫ t in d..N, A * (t ^ (k + 1))⁻¹ := by
    refine intervalIntegral.norm_integral_le_of_norm_le hdN (ae_of_all _ fun t ht => ?_) hcont
    have ht1 : 1 ≤ t := hd1.trans ht.1.le
    have ht0 : (0 : ℝ) < t := by linarith
    rw [W04_edge_f, W04_edge_f, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos ht0]
    calc |Klat χ t u - Klat χ t v| / t ≤ A / t ^ k / t :=
          div_le_div_of_nonneg_right (hbound t ht1) ht0.le
      _ = A * (t ^ (k + 1))⁻¹ := by rw [div_div, ← pow_succ, div_eq_mul_inv]
  have h2 : ∫ t in d..N, A * (t ^ (k + 1))⁻¹ = A / k * ((d ^ k)⁻¹ - (N ^ k)⁻¹) := by
    have hderiv : ∀ q ∈ Set.uIcc d N,
        HasDerivAt (fun q => -(A / k) * (q ^ k)⁻¹) (A * (q ^ (k + 1))⁻¹) q := by
      intro q hq
      have hq0 := hpos q hq
      have h := ((hasDerivAt_pow k q).inv (pow_pos hq0 k).ne').const_mul (-(A / k))
      refine h.congr_deriv ?_
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hq' : q ≠ 0 := hq0.ne'
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    ring
  rw [Real.norm_eq_abs, h2] at h1
  refine h1.trans ?_
  have hN0 : (0 : ℝ) ≤ (N ^ k)⁻¹ := by
    have : (0 : ℝ) < N := by linarith
    positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hAk : A / k ≤ A := div_le_self hA hk1
  have hAk0 : 0 ≤ A / k := by positivity
  calc A / k * ((d ^ k)⁻¹ - (N ^ k)⁻¹) ≤ A / k * (d ^ k)⁻¹ :=
        mul_le_mul_of_nonneg_left (by linarith) hAk0
    _ ≤ A * (d ^ k)⁻¹ := mul_le_mul_of_nonneg_right hAk (by positivity)

/-- The part of `∫_b^N (f_u - f_v)` below one. -/
theorem head_le (F : W04_edge_Facts χ B C6 c4) {b : ℝ} (u v : Z4) (hb : 0 ≤ b) :
    |∫ t in b..max 1 b, (W04_edge_f χ u t - W04_edge_f χ v t)| ≤ 2 * B := by
  have hB0 : 0 ≤ B := by linarith [F.le_B]
  rcases le_total b 1 with h | h
  · rw [max_eq_left h]
    have h1 : ‖∫ t in b..(1 : ℝ), (W04_edge_f χ u t - W04_edge_f χ v t)‖ ≤
        ∫ _ in b..(1 : ℝ), 2 * B := by
      refine intervalIntegral.norm_integral_le_of_norm_le h (ae_of_all _ fun t ht => ?_)
        intervalIntegrable_const
      have ht0 : 0 < t := lt_of_le_of_lt hb ht.1
      rw [Real.norm_eq_abs, two_mul]
      exact (abs_sub _ _).trans (add_le_add (F.f_le u ht0) (F.f_le v ht0))
    rw [intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_of_le_one_left (by positivity) (by linarith))
  · rw [max_eq_right h, intervalIntegral.integral_same, abs_zero]
    positivity

/-- A bound for `∫_{τ m}^N (f_u - f_v)`, given the decay beyond scale one. -/
theorem int_le (F : W04_edge_Facts χ B C6 c4) {N b A : ℝ} {u v : Z4} {k : ℕ}
    (hk : 1 ≤ k) (hb : 0 ≤ b) (hbN : b ≤ N) (hN : 1 ≤ N) (hA : 0 ≤ A) (huv : u ≠ v)
    (hbound : ∀ t : ℝ, 1 ≤ t →
      |Klat χ t u - Klat χ t v| ≤ A * ‖toE (u - v)‖ ^ k / t ^ k) :
    |∫ t in b..N, (W04_edge_f χ u t - W04_edge_f χ v t)| ≤
      (2 * B + A) * Real.exp (B + C6 / 2) ^ k * ‖toE (u - v)‖ ^ k *
        Real.exp (-Vsc χ b) ^ k := by
  set w : ℝ := ‖toE (u - v)‖ with hw
  have hw1 : 1 ≤ w := W04_edge_one_le (sub_ne_zero.2 huv)
  set d : ℝ := max 1 b with hd
  have hd1 : 1 ≤ d := le_max_left _ _
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hfi : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
      IntervalIntegrable (fun t => W04_edge_f χ u t - W04_edge_f χ v t) volume p q :=
    fun p q hp hq => (F.intervalIntegrable u hp hq).sub (F.intervalIntegrable v hp hq)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hfi b d hb hd0) (hfi d N hd0 (by linarith))
  have h1 := F.tail_le (u := u) (v := v) hk hb hbN hN
    (mul_nonneg hA (pow_nonneg (by linarith : (0 : ℝ) ≤ w) k)) hbound
  have h2 := F.head_le u v hb
  have hinv := F.inv_max_le hb
  set e : ℝ := Real.exp (B + C6 / 2) * Real.exp (-Vsc χ b) with he
  have hek : (d ^ k)⁻¹ ≤ e ^ k := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hinv k
  have hwk : 1 ≤ w ^ k := one_le_pow₀ hw1
  have hek0 : 0 ≤ e ^ k := pow_nonneg (by positivity) k
  have hhead : |∫ t in b..d, (W04_edge_f χ u t - W04_edge_f χ v t)| ≤ 2 * B * (w ^ k * e ^ k) := by
    have hB0 : 0 ≤ B := by linarith [F.le_B]
    rcases le_total b 1 with h | h
    · have hd' : d = 1 := max_eq_left h
      have h1e : 1 ≤ e ^ k := by
        rw [hd', one_pow, inv_one] at hek
        exact hek
      exact h2.trans (le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le hwk h1e))
    · have hd' : d = b := max_eq_right h
      rw [hd', intervalIntegral.integral_same, abs_zero]
      positivity
  have htail : |∫ t in d..N, (W04_edge_f χ u t - W04_edge_f χ v t)| ≤ A * (w ^ k * e ^ k) := by
    refine h1.trans ?_
    calc A * w ^ k * (d ^ k)⁻¹ ≤ A * w ^ k * e ^ k :=
          mul_le_mul_of_nonneg_left hek (mul_nonneg hA (by positivity))
      _ = _ := by ring
  have h3 := abs_add_le (∫ t in b..d, (W04_edge_f χ u t - W04_edge_f χ v t))
    (∫ t in d..N, (W04_edge_f χ u t - W04_edge_f χ v t))
  rw [hsplit] at h3
  refine h3.trans ((add_le_add hhead htail).trans (le_of_eq ?_))
  rw [he, mul_pow]
  ring

end W04_edge_Facts

/-! ### The two bounds on differences -/

/-- `D(b, w) = ∫_b^N (K_t 0 - K_t w) dt/t`. -/
noncomputable def W04_edge_D (χ : ℝ → ℝ) (N b : ℝ) (w : Z4) : ℝ :=
  ∫ t in b..N, (W04_edge_f χ 0 t - W04_edge_f χ w t)

theorem W04_edge_D_zero (χ : ℝ → ℝ) (N b : ℝ) : W04_edge_D χ N b 0 = 0 := by
  simp [W04_edge_D]

namespace W04_edge_Facts

variable {χ : ℝ → ℝ} {B C6 c4 : ℝ}

theorem diff_nonneg (F : W04_edge_Facts χ B C6 c4) (w : Z4) {t : ℝ} (ht : 0 < t) :
    0 ≤ W04_edge_f χ 0 t - W04_edge_f χ w t := by
  rw [W04_edge_f, W04_edge_f, ← sub_div]
  exact div_nonneg (sub_nonneg.2 ((le_abs_self _).trans (F.abs_le t ht w))) ht.le

theorem D_nonneg (F : W04_edge_Facts χ B C6 c4) {N b : ℝ} (w : Z4) (hb : 0 ≤ b)
    (hbN : b ≤ N) : 0 ≤ W04_edge_D χ N b w := by
  unfold W04_edge_D
  rw [intervalIntegral.integral_of_le hbN]
  exact setIntegral_nonneg measurableSet_Ioc fun t ht => F.diff_nonneg w (lt_of_le_of_lt hb ht.1)

/-- The constant in the variance bound. -/
theorem D_le (F : W04_edge_Facts χ B C6 c4) {N b : ℝ} (w : Z4) (hb : 0 ≤ b)
    (hbN : b ≤ N) (hN : 1 ≤ N) :
    W04_edge_D χ N b w ≤ (2 * B + C6) * Real.exp (B + C6 / 2) ^ 2 * ‖toE w‖ ^ 2 *
      Real.exp (-Vsc χ b) ^ 2 := by
  rcases eq_or_ne w 0 with h | h
  · rw [h, W04_edge_D_zero]
    have hB0 : 0 ≤ B := by linarith [F.le_B]
    have := F.C6_nonneg
    positivity
  have hsub : toE (0 - w) = -toE w := by
    rw [W04_edge_toE_sub, W04_edge_toE_zero, zero_sub]
  have h' := F.int_le (u := 0) (v := w) (k := 2) (A := C6) one_le_two hb hbN hN F.C6_nonneg
    (Ne.symm h) (fun t ht => by
      have ht0 : (0 : ℝ) < t := by linarith
      rw [hsub, norm_neg, abs_of_nonneg
        (sub_nonneg.2 ((le_abs_self _).trans (F.abs_le t ht0 w))), mul_div_assoc]
      exact F.decay t ht w)
  rw [hsub, norm_neg] at h'
  exact (le_abs_self _).trans h'

/-- The increment of `D` over a time change: at most its size times `m' - m`. -/
theorem D_time (F : W04_edge_Facts χ B C6 c4) {N m m' : ℝ} (w : Z4) (hN : 1 ≤ N)
    (hm : 0 ≤ m) (hmm : m ≤ m') (hm' : m' ≤ Vsc χ N) :
    W04_edge_D χ N (tau χ (Vsc χ N - m')) w - W04_edge_D χ N (tau χ (Vsc χ N - m)) w ≤
      (max C6 2 / min c4 1 + (2 * B + C6)) * Real.exp (B + C6 / 2) ^ 2 * ‖toE w‖ ^ 2 *
        (Real.exp (-(Vsc χ N - m')) ^ 2 * min 1 (m' - m)) := by
  set n : ℝ := Vsc χ N with hn
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hB0 : 0 ≤ B := by linarith [F.le_B]
  have hC6 := F.C6_nonneg
  set D0 : ℝ := Real.exp (B + C6 / 2) with hD0
  have hD01 : 1 ≤ D0 := Real.one_le_exp (by positivity)
  set c : ℝ := min c4 1 with hc
  have hc0 : 0 < c := lt_min F.c4_pos one_pos
  set M1 : ℝ := max C6 2 / c with hM1
  have hM10 : 0 ≤ M1 := div_nonneg (hC6.trans (le_max_left _ _)) hc0.le
  obtain ⟨ha0, haN, haV⟩ := F.tau_spec (N := N) (m := n - m) hN0 (by linarith) (by linarith)
  obtain ⟨ha0', haN', haV'⟩ := F.tau_spec (N := N) (m := n - m') hN0 (by linarith) (by linarith)
  set a : ℝ := tau χ (n - m) with ha
  set a' : ℝ := tau χ (n - m') with ha'
  have haa : a' ≤ a := F.tau_mono (N := N) hN0 (by linarith) (by linarith) (by linarith)
  set E : ℝ := Real.exp (-(n - m')) ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hW0 : 0 ≤ ‖toE w‖ ^ 2 := by positivity
  rcases eq_or_ne w 0 with hw | hw
  · simp [hw, W04_edge_D_zero, W04_edge_toE_zero]
  have hw1 : 1 ≤ ‖toE w‖ := W04_edge_one_le hw
  rcases le_total (m' - m) 1 with hΔ | hΔ
  swap
  · rw [min_eq_left hΔ, mul_one]
    have h1 := F.D_le (N := N) w ha0' haN' hN
    rw [haV', ← hD0, ← hE] at h1
    have h2 := F.D_nonneg (N := N) w ha0 haN
    have h3 : (2 * B + C6) * D0 ^ 2 * ‖toE w‖ ^ 2 * E ≤
        (M1 + (2 * B + C6)) * D0 ^ 2 * ‖toE w‖ ^ 2 * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hM10) (sq_nonneg D0)) hW0) hE0
    linarith
  rw [min_eq_right hΔ]
  have hfi : ∀ (u : Z4) (p q : ℝ), 0 ≤ p → 0 ≤ q →
      IntervalIntegrable (W04_edge_f χ u) volume p q := fun u p q hp hq =>
    F.intervalIntegrable u hp hq
  have hsplit : W04_edge_D χ N a' w - W04_edge_D χ N a w =
      ∫ t in a'..a, (W04_edge_f χ 0 t - W04_edge_f χ w t) := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      ((hfi 0 a' a ha0' ha0).sub (hfi w a' a ha0' ha0))
      ((hfi 0 a N ha0 hN0).sub (hfi w a N ha0 hN0))
    unfold W04_edge_D
    linarith
  have hpt : ∀ t ∈ Set.Ioo a' a, W04_edge_f χ 0 t - W04_edge_f χ w t ≤
      (M1 * D0 ^ 2 * ‖toE w‖ ^ 2 * E) * W04_edge_f χ 0 t := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt ha0' ht.1
    have hVt : n - m' ≤ Vsc χ t := haV' ▸ F.Vsc_mono ha0' ht.1.le
    have hkey : Klat χ t 0 - Klat χ t w ≤ (M1 * D0 ^ 2 * ‖toE w‖ ^ 2 * E) * Klat χ t 0 := by
      have hK0 := F.pos t ht0
      rcases le_total 1 t with h1t | h1t
      · have hdec := F.decay t h1t w
        have hinv : t⁻¹ ≤ D0 * Real.exp (-(n - m')) := by
          have h := F.inv_max_le ht0.le
          rw [max_eq_right h1t] at h
          refine h.trans ?_
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
        have hinv2 : (t ^ 2)⁻¹ ≤ D0 ^ 2 * E := by
          rw [← inv_pow, hE, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hinv 2
        have h3 : C6 * (‖toE w‖ ^ 2 / t ^ 2) ≤ C6 * ‖toE w‖ ^ 2 * (D0 ^ 2 * E) := by
          rw [div_eq_mul_inv, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hinv2 (mul_nonneg hC6 hW0)
        have h4 : C6 ≤ M1 * Klat χ t 0 := by
          have h5 : c ≤ Klat χ t 0 := (min_le_left _ _).trans (F.lower t h1t)
          calc C6 ≤ max C6 2 := le_max_left _ _
            _ = M1 * c := by rw [hM1, div_mul_cancel₀ _ hc0.ne']
            _ ≤ M1 * Klat χ t 0 := mul_le_mul_of_nonneg_left h5 hM10
        have h6 := mul_le_mul_of_nonneg_right h4
          (show 0 ≤ ‖toE w‖ ^ 2 * (D0 ^ 2 * E) by positivity)
        have e1 : C6 * (‖toE w‖ ^ 2 * (D0 ^ 2 * E)) = C6 * ‖toE w‖ ^ 2 * (D0 ^ 2 * E) := by ring
        have e2 : M1 * Klat χ t 0 * (‖toE w‖ ^ 2 * (D0 ^ 2 * E)) =
            (M1 * D0 ^ 2 * ‖toE w‖ ^ 2 * E) * Klat χ t 0 := by ring
        linarith
      · have h2 : Klat χ t 0 - Klat χ t w ≤ 2 * Klat χ t 0 := by
          have := F.abs_le t ht0 w
          have := neg_abs_le (Klat χ t w)
          linarith
        have h1 : 1 ≤ D0 ^ 2 * E := by
          have h := F.inv_max_le ht0.le
          rw [max_eq_left h1t, inv_one] at h
          have h' : 1 ≤ D0 * Real.exp (-(n - m')) :=
            h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
              (by positivity))
          rw [hE, ← mul_pow]
          exact one_le_pow₀ h'
        have h3 : 2 ≤ M1 := by
          rw [hM1, le_div_iff₀ hc0]
          calc 2 * c ≤ 2 * 1 := by
                have : c ≤ 1 := min_le_right _ _
                linarith
            _ ≤ max C6 2 := by simp
        have h4 : 2 ≤ M1 * D0 ^ 2 * ‖toE w‖ ^ 2 * E := by
          have h5 : 1 ≤ ‖toE w‖ ^ 2 := one_le_pow₀ hw1
          calc (2 : ℝ) = 2 * 1 * 1 := by ring
            _ ≤ M1 * (D0 ^ 2 * E) * ‖toE w‖ ^ 2 := by gcongr
            _ = _ := by ring
        exact h2.trans (mul_le_mul_of_nonneg_right h4 hK0.le)
    rw [W04_edge_f, W04_edge_f, ← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hkey ht0.le
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) haa
    ((hfi 0 a' a ha0' ha0).sub (hfi w a' a ha0' ha0))
    ((hfi 0 a' a ha0' ha0).const_mul (M1 * D0 ^ 2 * ‖toE w‖ ^ 2 * E)) hpt
  have hV : ∫ t in a'..a, W04_edge_f χ 0 t = m' - m := by
    rw [← F.Vsc_sub ha0' ha0, haV, haV']
    ring
  rw [intervalIntegral.integral_const_mul, hV] at hmono
  rw [hsplit]
  refine hmono.trans ?_
  have h1 : M1 * D0 ^ 2 * ‖toE w‖ ^ 2 * E ≤ (M1 + (2 * B + C6)) * D0 ^ 2 * ‖toE w‖ ^ 2 * E := by
    gcongr
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ m' - m)
  refine h2.trans (le_of_eq ?_)
  ring

end W04_edge_Facts

theorem W04_edge_min_exp {d : ℝ} (hd : 0 ≤ d) :
    min 1 d ≤ 3 / 2 * (1 - Real.exp (-(2 * d))) := by
  have h1 : Real.exp (-(2 * d)) ≤ (1 + 2 * d)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * d)])
  have h2 : 2 * d / (1 + 2 * d) ≤ 1 - Real.exp (-(2 * d)) := by
    have e : 2 * d / (1 + 2 * d) = 1 - (1 + 2 * d)⁻¹ := by
      have : (1 : ℝ) + 2 * d ≠ 0 := by positivity
      field_simp
      ring
    rw [e]
    linarith
  have h3 : min 1 d ≤ 3 / 2 * (2 * d / (1 + 2 * d)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 1 + 2 * d)]
    rcases le_total d 1 with h | h
    · rw [min_eq_right h]; nlinarith
    · rw [min_eq_left h]; nlinarith
  linarith

/-! ### Covariances -/

theorem W04_edge_cov {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {χ : ℝ → ℝ}
    {N : ℝ} {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ} (hL : IsLatticeInput χ N P h Fl)
    (s : ℝ) (x : Z4) : MemLp (h s x) 2 P :=
  (hL.gaussian.hasGaussianLaw_eval (Sum.inl (s, x))).memLp_two

theorem W04_edge_holds (h3 : S03_origin) (h6 : S06_scalebounds) (h4 : S04_lower)
    (h7 : S07_kappa) : W04_edge := by
  intro χ hχ
  obtain ⟨B, C6, c4, F⟩ := W04_edge_facts h3 h6 h4 h7 χ hχ
  have hC60 := F.C6_nonneg
  have hc4 := F.c4_pos
  have hB1 := F.le_B
  set D0 : ℝ := Real.exp (B + C6 / 2) with hD0
  have hD01 : 1 ≤ D0 := Real.one_le_exp (by positivity)
  set E : ℝ := 1 + D0 * Real.exp 1 with hEdef
  have hE0 : 0 ≤ E := by positivity
  set M2 : ℝ := (2 * B + C6) * D0 ^ 2 with hM2
  set M3 : ℝ := (max C6 2 / min c4 1 + (2 * B + C6)) * D0 ^ 2 with hM3
  set M4 : ℝ := (2 * B + (C6 + (1 + C6) / 2)) * D0 with hM4
  have hM20 : 0 ≤ M2 := by positivity
  have hM30 : 0 ≤ M3 := by
    have : 0 ≤ max C6 2 / min c4 1 :=
      div_nonneg (hC60.trans (le_max_left _ _)) (lt_min hc4 one_pos).le
    positivity
  have hM40 : 0 ≤ M4 := by positivity
  set C : ℝ := 2 * M2 * E ^ 2 + 12 * M3 * E ^ 2 + M4 * E + 6 * M3 * E ^ 2 with hCdef
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
  intro Ω _ P _ h Fl hL k hk q x hx x' hx' y hy k' s hs s' hs' Y δ
  have hN0 : (0 : ℝ) ≤ N := by linarith
  set n : ℝ := Vsc χ N with hn
  have hk'n : k' ≤ n := min_le_right _ _
  have hk'k : k' ≤ k + 1 := min_le_left _ _
  have hkk' : (k : ℝ) ≤ k' := le_min (by linarith) hk
  have hsn : s ≤ n := hs.2.trans hk'n
  have hs'n : s' ≤ n := hs'.2.trans hk'n
  -- sizes
  set ℓ : ℕ := side N k with hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by
    rw [hℓ]
    exact_mod_cast le_max_left 1 _
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hℓE : (ℓ : ℝ) * Real.exp (-(n - k')) ≤ E := by
    have h1 : (ℓ : ℝ) ≤ 1 + N * Real.exp (-(k : ℝ)) := by
      have h0 : 0 ≤ N * Real.exp (-(k : ℝ)) := by positivity
      have h2 := (Nat.ceil_lt_add_one h0).le
      have h3 : ℓ ≤ ⌈N * Real.exp (-(k : ℝ))⌉₊ + 1 :=
        max_le (Nat.le_add_left 1 _) (Nat.le_succ _)
      have h4 : ℓ = max 1 ⌈N * Real.exp (-(k : ℝ))⌉₊ := rfl
      rcases le_total 1 ⌈N * Real.exp (-(k : ℝ))⌉₊ with h5 | h5
      · rw [h4, max_eq_right h5]; linarith
      · rw [h4, max_eq_left h5]
        push_cast
        linarith
    have h5 : Real.exp (-(n - k')) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h6 : N * Real.exp (-(k : ℝ)) * Real.exp (-(n - k')) ≤ D0 * Real.exp 1 := by
      have h7 : N * Real.exp (-n) ≤ D0 := by
        have h8 := F.log_le_Vsc hN
        calc N * Real.exp (-n) = Real.exp (Real.log N + -n) := by
              rw [Real.exp_add, Real.exp_log (by linarith)]
          _ ≤ D0 := Real.exp_le_exp.2 (by linarith)
      have h9 : Real.exp (-(k : ℝ)) * Real.exp (-(n - k')) ≤ Real.exp (-n) * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      calc N * Real.exp (-(k : ℝ)) * Real.exp (-(n - k'))
          = N * (Real.exp (-(k : ℝ)) * Real.exp (-(n - k'))) := by ring
        _ ≤ N * (Real.exp (-n) * Real.exp 1) := mul_le_mul_of_nonneg_left h9 hN0
        _ = N * Real.exp (-n) * Real.exp 1 := by ring
        _ ≤ D0 * Real.exp 1 := mul_le_mul_of_nonneg_right h7 (by positivity)
    calc (ℓ : ℝ) * Real.exp (-(n - k'))
        ≤ (1 + N * Real.exp (-(k : ℝ))) * Real.exp (-(n - k')) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.exp (-(n - k')) + N * Real.exp (-(k : ℝ)) * Real.exp (-(n - k')) := by ring
      _ ≤ E := add_le_add h5 h6
  have hδ : δ = ‖toE x - toE x'‖ / ℓ := rfl
  have hδ0 : 0 ≤ δ := by positivity
  have hxx : ‖toE (x - x')‖ = δ * ℓ := by
    rw [W04_edge_toE_sub, hδ, div_mul_cancel₀ _ hℓ0.ne']
  have hdiam : ∀ u ∈ boxAt ℓ q, ∀ v ∈ boxAt ℓ q, ‖toE (u - v)‖ ^ 2 ≤ 4 * (ℓ : ℝ) ^ 2 := by
    intro u hu v hv
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∀ i : Fin 4, ‖toE (u - v) i‖ ^ 2 ≤ (ℓ : ℝ) ^ 2 := by
      intro i
      have h2 : |u i - v i| ≤ (ℓ : ℤ) := by
        have h3 := hu i
        have h4 := hv i
        rw [abs_le]
        omega
      have h5 : ‖toE (u - v) i‖ ≤ (ℓ : ℝ) := by
        rw [W04_edge_toE_apply, Real.norm_eq_abs, ← Int.cast_abs]
        exact_mod_cast h2
      exact pow_le_pow_left₀ (norm_nonneg _) h5 2
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    simp
  -- covariances as integrals over scales
  have hT : ∀ m ∈ Set.Icc 0 n, 0 ≤ tau χ (n - m) ∧ tau χ (n - m) ≤ N ∧
      Vsc χ (tau χ (n - m)) = n - m := fun m hm =>
    F.tau_spec hN0 (by linarith [hm.2]) (by linarith [hm.1])
  have hcov : ∀ t ∈ Set.Icc 0 n, ∀ r ∈ Set.Icc 0 n, ∀ u v : Z4,
      ∫ ω, h t u ω * h r v ω ∂P =
        (∫ q in tau χ (n - min t r)..N, W04_edge_f χ 0 q) -
          W04_edge_D χ N (tau χ (n - min t r)) (u - v) := by
    intro t ht r hr u v
    have hm : min t r ∈ Set.Icc 0 n := ⟨le_min ht.1 hr.1, (min_le_left _ _).trans ht.2⟩
    obtain ⟨h0, h1, _⟩ := hT _ hm
    rw [hL.cov_h t ht r hr u v]
    unfold W04_edge_D
    rw [intervalIntegral.integral_sub (F.intervalIntegrable 0 h0 hN0)
      (F.intervalIntegrable (u - v) h0 hN0), sub_sub_cancel,
      intervalIntegral.integral_of_le h1]
    rfl
  have hDneg : ∀ b : ℝ, ∀ u v : Z4, W04_edge_D χ N b (u - v) = W04_edge_D χ N b (v - u) := by
    intro b u v
    unfold W04_edge_D W04_edge_f
    rw [← neg_sub u v]
    simp only [W04_edge_Klat_neg]
  have hint : ∀ t r : ℝ, ∀ u v : Z4, Integrable (fun ω => h t u ω * h r v ω) P :=
    fun t r u v => (W04_edge_cov hL t u).integrable_mul (W04_edge_cov hL r v)
  have hclock : ∀ t, clockv k' t = Real.exp (2 * (t - k')) := fun _ => rfl
  -- the time change
  have htime : ∀ m m' : ℝ, 0 ≤ m → m ≤ m' → m' ≤ k' → ∀ u ∈ boxAt ℓ q, ∀ v ∈ boxAt ℓ q,
      W04_edge_D χ N (tau χ (n - m')) (u - v) - W04_edge_D χ N (tau χ (n - m)) (u - v) ≤
        6 * M3 * E ^ 2 * (clockv k' m' - clockv k' m) := by
    intro m m' hm hmm hm' u hu v hv
    have h1 := F.D_time (N := N) (u - v) hN hm hmm (hm'.trans hk'n)
    rw [← hn, ← hD0, ← hM3] at h1
    refine h1.trans ?_
    have h2 := W04_edge_min_exp (sub_nonneg.2 hmm)
    have h3 : Real.exp (-(n - m')) ^ 2 * (1 - Real.exp (-(2 * (m' - m)))) =
        Real.exp (-(n - k')) ^ 2 * (clockv k' m' - clockv k' m) := by
      rw [hclock, hclock, sq, sq, ← Real.exp_add, ← Real.exp_add,
        mul_sub (Real.exp (-(n - m') + -(n - m'))), mul_one,
        mul_sub (Real.exp (-(n - k') + -(n - k'))), ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add]
      congr 1 <;> congr 1 <;> ring
    have h4 : 0 ≤ clockv k' m' - clockv k' m := by
      rw [sub_nonneg, hclock, hclock]
      exact Real.exp_le_exp.2 (by linarith)
    have h5 : ‖toE (u - v)‖ ^ 2 * Real.exp (-(n - k')) ^ 2 ≤ 4 * E ^ 2 := by
      calc ‖toE (u - v)‖ ^ 2 * Real.exp (-(n - k')) ^ 2
          ≤ 4 * (ℓ : ℝ) ^ 2 * Real.exp (-(n - k')) ^ 2 :=
            mul_le_mul_of_nonneg_right (hdiam u hu v hv) (by positivity)
        _ = 4 * ((ℓ : ℝ) * Real.exp (-(n - k'))) ^ 2 := by ring
        _ ≤ 4 * E ^ 2 := by gcongr
    calc M3 * ‖toE (u - v)‖ ^ 2 * (Real.exp (-(n - m')) ^ 2 * min 1 (m' - m))
        ≤ M3 * ‖toE (u - v)‖ ^ 2 *
            (Real.exp (-(n - m')) ^ 2 * (3 / 2 * (1 - Real.exp (-(2 * (m' - m)))))) := by
          gcongr
      _ = 3 / 2 * M3 * (‖toE (u - v)‖ ^ 2 * Real.exp (-(n - k')) ^ 2) *
            (clockv k' m' - clockv k' m) := by
          linear_combination (3 / 2 * M3 * ‖toE (u - v)‖ ^ 2) * h3
      _ ≤ 3 / 2 * M3 * (4 * E ^ 2) * (clockv k' m' - clockv k' m) := by
          gcongr
      _ = _ := by ring
  -- the spatial change in the variance
  have hspace : ∀ m : ℝ, 0 ≤ m → m ≤ k' → ∀ u u' : Z4, ‖toE (u - u')‖ = δ * ℓ →
      W04_edge_D χ N (tau χ (n - m)) (u - u') ≤ M2 * E ^ 2 * δ ^ 2 := by
    intro m hm hmk u u' huu
    obtain ⟨h0, h1, h2⟩ := hT m ⟨hm, hmk.trans hk'n⟩
    have h3 := F.D_le (N := N) (u - u') h0 h1 hN
    rw [h2, ← hD0, ← hM2, huu] at h3
    refine h3.trans ?_
    have h4 : (ℓ : ℝ) * Real.exp (-(n - m)) ≤ E :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hℓ0.le).trans hℓE
    calc M2 * (δ * ℓ) ^ 2 * Real.exp (-(n - m)) ^ 2
        = M2 * δ ^ 2 * ((ℓ : ℝ) * Real.exp (-(n - m))) ^ 2 := by ring
      _ ≤ M2 * δ ^ 2 * E ^ 2 := by gcongr
      _ = _ := by ring
  -- the variance and covariance for `s ≤ s'`
  have key : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ k' → ∀ x x' : Z4, x ∈ boxAt ℓ q →
      x' ∈ boxAt ℓ q → ‖toE (x - x')‖ = δ * ℓ →
      ∫ ω, ((h s x ω - h s y ω) - (h s' x' ω - h s' y ω)) ^ 2 ∂P ≤
        C * (δ ^ 2 + (clockv k' s' - clockv k' s)) ∧
      ∀ r ∈ Set.Icc (0 : ℝ) k,
        |∫ ω, ((h s x ω - h s y ω) - (h s' x' ω - h s' y ω)) * h r y ω ∂P| ≤
          C * (δ + (clockv k' s' - clockv k' s)) := by
    intro s s' hs0 hss hs'k x x' hx hx' hxx
    have hsI : s ∈ Set.Icc 0 n := ⟨hs0, (hss.trans hs'k).trans hk'n⟩
    have hs'I : s' ∈ Set.Icc 0 n := ⟨hs0.trans hss, hs'k.trans hk'n⟩
    have hv0 : 0 ≤ clockv k' s' - clockv k' s := by
      rw [sub_nonneg, hclock, hclock]
      exact Real.exp_le_exp.2 (by linarith)
    set tt : Fin 4 → ℝ := ![s, s, s', s'] with htt
    set zz : Fin 4 → Z4 := ![x, y, x', y] with hzz
    set cc : Fin 4 → ℝ := ![1, -1, -1, 1] with hcc
    have hY : ∀ ω, (h s x ω - h s y ω) - (h s' x' ω - h s' y ω) =
        ∑ i, cc i * h (tt i) (zz i) ω := by
      intro ω
      simp only [Fin.sum_univ_four, htt, hzz, hcc, Matrix.cons_val]
      ring
    have httI : ∀ i, tt i ∈ Set.Icc 0 n := by
      intro i
      fin_cases i <;> simp [htt, hsI.1, hsI.2, hs'I.1, hs'I.2]
    constructor
    · have hsq : ∫ ω, ((h s x ω - h s y ω) - (h s' x' ω - h s' y ω)) ^ 2 ∂P =
          ∑ i, ∑ j, cc i * cc j * ∫ ω, h (tt i) (zz i) ω * h (tt j) (zz j) ω ∂P := by
        have e : ∀ ω, ((h s x ω - h s y ω) - (h s' x' ω - h s' y ω)) ^ 2 =
            ∑ i, ∑ j, cc i * cc j * (h (tt i) (zz i) ω * h (tt j) (zz j) ω) := by
          intro ω
          rw [hY, sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        simp_rw [e]
        rw [integral_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun j _ => (hint _ _ _ _).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => (hint _ _ _ _).const_mul _]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      have hval : ∫ ω, ((h s x ω - h s y ω) - (h s' x' ω - h s' y ω)) ^ 2 ∂P =
          2 * W04_edge_D χ N (tau χ (n - s)) (x - x') +
            2 * (W04_edge_D χ N (tau χ (n - s')) (x' - y) -
              W04_edge_D χ N (tau χ (n - s)) (x' - y)) := by
        rw [hsq]
        simp only [hcov _ (httI _) _ (httI _)]
        simp only [Fin.sum_univ_four, htt, hzz, hcc, Matrix.cons_val, min_self,
          min_eq_left hss, min_eq_right hss, sub_self, W04_edge_D_zero]
        have n1 : ∀ b, W04_edge_D χ N b (y - x) = W04_edge_D χ N b (x - y) := fun b => hDneg b y x
        have n2 : ∀ b, W04_edge_D χ N b (x' - x) = W04_edge_D χ N b (x - x') :=
          fun b => hDneg b x' x
        have n3 : ∀ b, W04_edge_D χ N b (y - x') = W04_edge_D χ N b (x' - y) :=
          fun b => hDneg b y x'
        simp only [n1, n2, n3]
        ring
      rw [hval]
      have h1 := hspace s hs0 (hss.trans hs'k) x x' hxx
      have h2 := htime s s' hs0 hss hs'k x' hx' y hy
      have h3 : 2 * M2 * E ^ 2 ≤ C := by
        have : 0 ≤ 12 * M3 * E ^ 2 + M4 * E + 6 * M3 * E ^ 2 := by positivity
        rw [hCdef]; linarith
      have h4 : 12 * M3 * E ^ 2 ≤ C := by
        have : 0 ≤ 2 * M2 * E ^ 2 + M4 * E + 6 * M3 * E ^ 2 := by positivity
        rw [hCdef]; linarith
      have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg δ)
      have h6 := mul_le_mul_of_nonneg_right h4 hv0
      rw [mul_add]
      linarith
    · intro r hr
      have hrI : r ∈ Set.Icc 0 n := ⟨hr.1, hr.2.trans hk⟩
      have hprod : ∫ ω, ((h s x ω - h s y ω) - (h s' x' ω - h s' y ω)) * h r y ω ∂P =
          ∑ i, cc i * ∫ ω, h (tt i) (zz i) ω * h r y ω ∂P := by
        have e : ∀ ω, ((h s x ω - h s y ω) - (h s' x' ω - h s' y ω)) * h r y ω =
            ∑ i, cc i * (h (tt i) (zz i) ω * h r y ω) := by
          intro ω
          rw [hY, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        simp_rw [e]
        rw [integral_finsetSum _ fun i _ => (hint _ _ _ _).const_mul _]
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
      set m : ℝ := min s r with hm
      set m' : ℝ := min s' r with hm'
      have hm0 : 0 ≤ m := le_min hs0 hr.1
      have hmm : m ≤ m' := min_le_min hss le_rfl
      have hm'k : m' ≤ k' := (min_le_left _ _).trans hs'k
      have hval : ∫ ω, ((h s x ω - h s y ω) - (h s' x' ω - h s' y ω)) * h r y ω ∂P =
          (W04_edge_D χ N (tau χ (n - m')) (x' - y) -
              W04_edge_D χ N (tau χ (n - m)) (x' - y)) +
            (W04_edge_D χ N (tau χ (n - m)) (x' - y) -
              W04_edge_D χ N (tau χ (n - m)) (x - y)) := by
        rw [hprod]
        simp only [hcov _ (httI _) r hrI]
        simp only [Fin.sum_univ_four, htt, hzz, hcc, Matrix.cons_val, ← hm, ← hm', sub_self,
          W04_edge_D_zero]
        ring
      rw [hval]
      have hfirst : |W04_edge_D χ N (tau χ (n - m')) (x' - y) -
          W04_edge_D χ N (tau χ (n - m)) (x' - y)| ≤
          6 * M3 * E ^ 2 * (clockv k' s' - clockv k' s) := by
        have h1 := htime m m' hm0 hmm hm'k x' hx' y hy
        have h2 : 0 ≤ W04_edge_D χ N (tau χ (n - m')) (x' - y) -
            W04_edge_D χ N (tau χ (n - m)) (x' - y) := by
          obtain ⟨ha0, haN, _⟩ := hT m ⟨hm0, (hmm.trans hm'k).trans hk'n⟩
          obtain ⟨ha0', haN', _⟩ := hT m' ⟨hm0.trans hmm, hm'k.trans hk'n⟩
          have haa : tau χ (n - m') ≤ tau χ (n - m) :=
            F.tau_mono (N := N) hN0 (by linarith [(hmm.trans hm'k).trans hk'n])
              (by linarith) (by linarith)
          have h3 := intervalIntegral.integral_add_adjacent_intervals
            (a := tau χ (n - m')) (b := tau χ (n - m)) (c := N)
            (f := fun t => W04_edge_f χ 0 t - W04_edge_f χ (x' - y) t) (μ := volume)
            ((F.intervalIntegrable 0 ha0' ha0).sub (F.intervalIntegrable _ ha0' ha0))
            ((F.intervalIntegrable 0 ha0 hN0).sub (F.intervalIntegrable _ ha0 hN0))
          have h4 : 0 ≤ ∫ t in tau χ (n - m')..tau χ (n - m),
              (W04_edge_f χ 0 t - W04_edge_f χ (x' - y) t) := by
            rw [intervalIntegral.integral_of_le haa]
            exact setIntegral_nonneg measurableSet_Ioc fun t ht =>
              F.diff_nonneg _ (lt_of_le_of_lt ha0' ht.1)
          unfold W04_edge_D
          linarith
        have h5 : clockv k' m' - clockv k' m ≤ clockv k' s' - clockv k' s := by
          have hmono : ∀ a b : ℝ, a ≤ b → clockv k' a ≤ clockv k' b := fun a b hab => by
            rw [hclock, hclock]
            exact Real.exp_le_exp.2 (by linarith)
          rcases le_total r s with h | h
          · have e1 : m = r := min_eq_right h
            have e2 : m' = r := min_eq_right (h.trans hss)
            rw [e1, e2]
            linarith
          · have e1 : m = s := min_eq_left h
            have h6 : clockv k' m' ≤ clockv k' s' := hmono _ _ (min_le_left _ _)
            rw [e1]
            linarith
        rw [abs_of_nonneg h2]
        exact h1.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
      have hsecond : |W04_edge_D χ N (tau χ (n - m)) (x' - y) -
          W04_edge_D χ N (tau χ (n - m)) (x - y)| ≤ M4 * E * δ := by
        obtain ⟨ha0, haN, haV⟩ := hT m ⟨hm0, (hmm.trans hm'k).trans hk'n⟩
        set a : ℝ := tau χ (n - m) with ha
        have e : W04_edge_D χ N a (x' - y) - W04_edge_D χ N a (x - y) =
            ∫ t in a..N, (W04_edge_f χ (x - y) t - W04_edge_f χ (x' - y) t) := by
          unfold W04_edge_D
          rw [← intervalIntegral.integral_sub
            ((F.intervalIntegrable 0 ha0 hN0).sub (F.intervalIntegrable _ ha0 hN0))
            ((F.intervalIntegrable 0 ha0 hN0).sub (F.intervalIntegrable _ ha0 hN0))]
          exact intervalIntegral.integral_congr fun t _ => by ring
        rw [e]
        rcases eq_or_ne x x' with hxe | hxe
        · rw [hxe]
          simp only [sub_self, intervalIntegral.integral_zero, abs_zero]
          positivity
        have hsub : (x - y) - (x' - y) = x - x' := sub_sub_sub_cancel_right _ _ _
        have hne : x - y ≠ x' - y := fun h => hxe (sub_left_injective h)
        have h1 := F.int_le (N := N) (b := a) (u := x - y) (v := x' - y) (k := 1)
          (A := C6 + (1 + C6) / 2) le_rfl ha0 haN hN (by positivity) hne (fun t ht => by
            have ht0 : (0 : ℝ) < t := by linarith
            have h := W04_edge_Kdiff F.nonneg (C6 := C6) ht (F.pos t ht0) (F.upper' ht)
              hC60 (F.decay t ht) (x - y) (x' - y)
            simpa only [pow_one] using h)
        rw [hsub, haV, hxx] at h1
        simp only [pow_one] at h1
        rw [← hD0, ← hM4] at h1
        refine h1.trans ?_
        have h4 : (ℓ : ℝ) * Real.exp (-(n - m)) ≤ E :=
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
            linarith [hmm.trans hm'k])) hℓ0.le).trans hℓE
        calc M4 * (δ * ℓ) * Real.exp (-(n - m))
            = M4 * δ * ((ℓ : ℝ) * Real.exp (-(n - m))) := by ring
          _ ≤ M4 * δ * E := by gcongr
          _ = _ := by ring
      refine (abs_add_le _ _).trans ((add_le_add hfirst hsecond).trans ?_)
      have h3 : M4 * E ≤ C := by
        have : 0 ≤ 2 * M2 * E ^ 2 + 12 * M3 * E ^ 2 + 6 * M3 * E ^ 2 := by positivity
        rw [hCdef]; linarith
      have h4 : 6 * M3 * E ^ 2 ≤ C := by
        have : 0 ≤ 2 * M2 * E ^ 2 + 12 * M3 * E ^ 2 + M4 * E := by positivity
        rw [hCdef]; linarith
      have h5 := mul_le_mul_of_nonneg_right h3 hδ0
      have h6 := mul_le_mul_of_nonneg_right h4 hv0
      rw [mul_add]
      linarith
  -- both orders of `s` and `s'`
  rcases le_total s s' with hss | hss
  · have h := key s s' hs.1 hss hs'.2 x x' hx hx' hxx
    have e : |clockv k' s - clockv k' s'| = clockv k' s' - clockv k' s := by
      rw [abs_sub_comm, abs_of_nonneg]
      rw [sub_nonneg, hclock, hclock]
      exact Real.exp_le_exp.2 (by linarith)
    rw [e]
    exact h
  · have hxx' : ‖toE (x' - x)‖ = δ * ℓ := by
      rw [← hxx, W04_edge_toE_sub, W04_edge_toE_sub, norm_sub_rev]
    have hk2 := key s' s hs'.1 hss hs.2 x' x hx' hx hxx'
    have e : |clockv k' s - clockv k' s'| = clockv k' s - clockv k' s' := by
      rw [abs_of_nonneg]
      rw [sub_nonneg, hclock, hclock]
      exact Real.exp_le_exp.2 (by linarith)
    rw [e]
    have hneg : ∀ ω, (h s x ω - h s y ω) - (h s' x' ω - h s' y ω) =
        -((h s' x' ω - h s' y ω) - (h s x ω - h s y ω)) := fun ω => by ring
    refine ⟨?_, fun r hr => ?_⟩
    · have e2 : ∫ ω, Y ω ^ 2 ∂P =
          ∫ ω, ((h s' x' ω - h s' y ω) - (h s x ω - h s y ω)) ^ 2 ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => by
          change ((h s x ω - h s y ω) - (h s' x' ω - h s' y ω)) ^ 2 = _
          ring)
      rw [e2]
      exact hk2.1
    · have e2 : ∫ ω, Y ω * h r y ω ∂P =
          -∫ ω, ((h s' x' ω - h s' y ω) - (h s x ω - h s y ω)) * h r y ω ∂P := by
        rw [← integral_neg]
        exact integral_congr_ae (ae_of_all _ fun ω => by
          change ((h s x ω - h s y ω) - (h s' x' ω - h s' y ω)) * h r y ω = _
          ring)
      rw [e2, abs_neg]
      exact hk2.2 r hr

end D4
