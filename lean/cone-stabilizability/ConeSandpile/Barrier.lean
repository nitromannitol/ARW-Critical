/-
At the critical slope there is a supersolution.
-/
import ConeSandpile.Root

namespace ConeSandpile

namespace Barrier

/-- The square of the positive part. -/
noncomputable def q (t : ℝ) : ℝ := max t 0 ^ 2

private lemma q_of_nonneg {t : ℝ} (h : 0 ≤ t) : q t = t ^ 2 := by rw [q, max_eq_left h]

private lemma q_of_nonpos {t : ℝ} (h : t ≤ 0) : q t = 0 := by
  rw [q, max_eq_right h]
  ring

private lemma q_mono : Monotone q := fun _ _ h =>
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ h) 2

private lemma q_nonneg (t : ℝ) : 0 ≤ q t := sq_nonneg _

private lemma q_convex : ConvexOn ℝ Set.univ q :=
  ((convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)).pow
    (fun _ _ => le_max_right _ _) 2

/-- The second difference of `q` with step `h`. -/
noncomputable def D (h t : ℝ) : ℝ := q (t + h) + q (t - h) - 2 * q t

private lemma D_bounds {h : ℝ} (hh : 0 ≤ h) (t : ℝ) : 0 ≤ D h t ∧ D h t ≤ 2 * h ^ 2 := by
  unfold D
  rcases le_total (t + h) 0 with h1 | h1
  · rw [q_of_nonpos h1, q_of_nonpos (by linarith : t - h ≤ 0), q_of_nonpos (by linarith : t ≤ 0)]
    constructor
    · linarith
    · nlinarith
  rcases le_total (t - h) 0 with h2 | h2
  · rcases le_total t 0 with h3 | h3
    · rw [q_of_nonneg h1, q_of_nonpos h2, q_of_nonpos h3]
      constructor
      · nlinarith
      · nlinarith
    · rw [q_of_nonneg h1, q_of_nonpos h2, q_of_nonneg h3]
      constructor
      · nlinarith [mul_nonneg h3 (sub_nonneg.2 (by linarith : t ≤ h))]
      · nlinarith [sq_nonneg (t - h)]
  · rw [q_of_nonneg h1, q_of_nonneg h2, q_of_nonneg (by linarith : 0 ≤ t)]
    constructor
    · nlinarith
    · nlinarith

private lemma D_eq {h t : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) : D h t = 2 * h ^ 2 := by
  unfold D
  rw [q_of_nonneg (by linarith : 0 ≤ t + h), q_of_nonneg (by linarith : 0 ≤ t - h),
    q_of_nonneg (by linarith : 0 ≤ t)]
  ring

/-- The barrier. -/
noncomputable def U (a K : ℝ) (z : Site) : ℝ :=
  q (z.2 + K - |(z.1 : ℝ)|) / 4 - q (z.2 + K - a * |(z.1 : ℝ)|) / (4 * a)

private lemma U_nonneg {a : ℝ} (ha : 1 ≤ a) (K : ℝ) (z : Site) : 0 ≤ U a K z := by
  have h1 : q (z.2 + K - a * |(z.1 : ℝ)|) ≤ q (z.2 + K - |(z.1 : ℝ)|) := by
    refine q_mono ?_
    have := le_mul_of_one_le_left (abs_nonneg (z.1 : ℝ)) ha
    linarith
  have h2 : q (z.2 + K - a * |(z.1 : ℝ)|) / (4 * a) ≤ q (z.2 + K - a * |(z.1 : ℝ)|) / 4 :=
    div_le_div_of_nonneg_left (q_nonneg _) (by norm_num) (by linarith)
  unfold U
  linarith

/-- The Laplacian away from the axis. -/
private lemma lap_off (a K : ℝ) (z : Site) (hx : z.1 ≠ 0) :
    lap (U a K) z = D 1 (z.2 + K - |(z.1 : ℝ)|) / 2
      - (D 1 (z.2 + K - a * |(z.1 : ℝ)|) + D a (z.2 + K - a * |(z.1 : ℝ)|)) / (4 * a) := by
  have key : ∀ F : ℝ → ℝ, F |((z.1 + 1 : ℤ) : ℝ)| + F |((z.1 - 1 : ℤ) : ℝ)|
      = F (|(z.1 : ℝ)| + 1) + F (|(z.1 : ℝ)| - 1) := by
    intro F
    push_cast
    rcases lt_or_gt_of_ne hx with h | h
    · have h' : (z.1 : ℝ) ≤ -1 := by exact_mod_cast (show z.1 ≤ -1 by omega)
      rw [abs_of_nonpos (by linarith : (z.1 : ℝ) ≤ 0),
        abs_of_nonpos (by linarith : (z.1 : ℝ) + 1 ≤ 0),
        abs_of_nonpos (by linarith : (z.1 : ℝ) - 1 ≤ 0), add_comm]
      congr 2 <;> ring
    · have h' : (1 : ℝ) ≤ z.1 := by exact_mod_cast (show 1 ≤ z.1 by omega)
      rw [abs_of_nonneg (by linarith : 0 ≤ (z.1 : ℝ)),
        abs_of_nonneg (by linarith : 0 ≤ (z.1 : ℝ) + 1),
        abs_of_nonneg (by linarith : 0 ≤ (z.1 : ℝ) - 1)]
  have h1 := key fun r => q (z.2 + K - r)
  have h2 := key fun r => q (z.2 + K - a * r)
  have e1 : (z.2 : ℝ) + K - (|(z.1 : ℝ)| + 1) = z.2 + K - |(z.1 : ℝ)| - 1 := by ring
  have e2 : (z.2 : ℝ) + K - (|(z.1 : ℝ)| - 1) = z.2 + K - |(z.1 : ℝ)| + 1 := by ring
  have e3 : (z.2 : ℝ) + K - a * (|(z.1 : ℝ)| + 1) = z.2 + K - a * |(z.1 : ℝ)| - a := by ring
  have e4 : (z.2 : ℝ) + K - a * (|(z.1 : ℝ)| - 1) = z.2 + K - a * |(z.1 : ℝ)| + a := by ring
  have f : ∀ c : ℝ, ((z.2 + 1 : ℤ) : ℝ) + K - c = z.2 + K - c + 1 := fun c => by
    push_cast
    ring
  have g : ∀ c : ℝ, ((z.2 - 1 : ℤ) : ℝ) + K - c = z.2 + K - c - 1 := fun c => by
    push_cast
    ring
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  simp only [lap, U, D, f, g]
  linear_combination h1 / 4 - h2 / (4 * a)

/-- The Laplacian on the axis. -/
private lemma lap_on (a K : ℝ) (z : Site) (hx : z.1 = 0) :
    lap (U a K) z = (D 1 (z.2 + K) + 2 * (q (z.2 + K - 1) - q (z.2 + K))) / 4
      - (D 1 (z.2 + K) + 2 * (q (z.2 + K - a) - q (z.2 + K))) / (4 * a) := by
  have f : ((z.2 + 1 : ℤ) : ℝ) + K = z.2 + K + 1 := by
    push_cast
    ring
  have g : ((z.2 - 1 : ℤ) : ℝ) + K = z.2 + K - 1 := by
    push_cast
    ring
  simp only [lap, U, D, hx, f, g, zero_add, zero_sub, Int.cast_neg, Int.cast_one, Int.cast_zero,
    abs_neg, abs_one, abs_zero, mul_one, mul_zero, sub_zero]
  ring

end Barrier

open Barrier in
theorem barrierPiece : BarrierPiece := by
  intro m hm
  set a := m + Real.sqrt (m ^ 2 - 1) with ha
  have hs : Real.sqrt (m ^ 2 - 1) ^ 2 = m ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have ha1 : 1 ≤ a := by
    have := Real.sqrt_nonneg (m ^ 2 - 1)
    linarith
  have ha0 : 0 < a := by linarith
  have hroot : a ^ 2 + 1 = 2 * m * a := by
    rw [ha]
    linear_combination hs
  have hm' : (1 + a ^ 2) / (2 * a) = m := by
    rw [div_eq_iff (by positivity)]
    linear_combination hroot
  set K : ℝ := (⌈a⌉₊ : ℝ) with hK
  have haK : a ≤ K := Nat.le_ceil a
  refine ⟨U a K, U_nonneg ha1 K, fun z => ?_⟩
  by_cases hin : a * |(z.1 : ℝ)| ≤ z.2
  · have hc : coneConfig a m z = m := ite_eq_left hin
    have h2 : a ≤ z.2 + K - a * |(z.1 : ℝ)| := by linarith
    have h1 : a ≤ z.2 + K - |(z.1 : ℝ)| := by
      have := le_mul_of_one_le_left (abs_nonneg (z.1 : ℝ)) ha1
      linarith
    suffices h : lap (U a K) z = 1 - m by
      rw [hc, h]
      linarith
    by_cases hx : z.1 = 0
    · have h3 : a ≤ z.2 + K := by
        rw [hx] at h2
        simpa using h2
      rw [lap_on a K z hx, D_eq zero_le_one (ha1.trans h3),
        q_of_nonneg (by linarith : 0 ≤ (z.2 : ℝ) + K - 1),
        q_of_nonneg (by linarith : 0 ≤ (z.2 : ℝ) + K),
        q_of_nonneg (by linarith : 0 ≤ (z.2 : ℝ) + K - a), ← hm']
      field_simp
      ring
    · rw [lap_off a K z hx, D_eq zero_le_one (ha1.trans h1), D_eq zero_le_one (ha1.trans h2),
        D_eq ha0.le h2, ← hm']
      field_simp
      ring
  · have hc : coneConfig a m z = 0 := ite_eq_right hin
    rw [hc, zero_add]
    by_cases hx : z.1 = 0
    · rw [lap_on a K z hx]
      set T : ℝ := z.2 + K
      have hconv : q (T - 1) ≤ (1 / a) * q (T - a) + (1 - 1 / a) * q T := by
        have h1 : 0 ≤ 1 / a := by positivity
        have h2 : 0 ≤ 1 - 1 / a := sub_nonneg.2 ((div_le_one ha0).2 ha1)
        have h := q_convex.2 (Set.mem_univ (T - a)) (Set.mem_univ T) h1 h2 (by ring)
        have e : (1 / a) • (T - a) + (1 - 1 / a) • T = T - 1 := by
          simp only [smul_eq_mul]
          field_simp
          ring
        rwa [e] at h
      have hD := D_bounds zero_le_one T
      have hfrac : 0 ≤ 1 - 1 / a := sub_nonneg.2 ((div_le_one ha0).2 ha1)
      have hfrac1 : 1 - 1 / a ≤ 1 := by
        have : 0 ≤ 1 / a := by positivity
        linarith
      have h1 : D 1 T * (1 - 1 / a) ≤ 2 := by
        have := mul_le_mul hD.2 hfrac1 hfrac (by norm_num)
        linarith
      have e : (D 1 T + 2 * (q (T - 1) - q T)) / 4 - (D 1 T + 2 * (q (T - a) - q T)) / (4 * a)
          = D 1 T * (1 - 1 / a) / 4
            + (q (T - 1) - ((1 / a) * q (T - a) + (1 - 1 / a) * q T)) / 2 := by
        field_simp
        ring
      rw [e]
      linarith
    · rw [lap_off a K z hx]
      have h1 := (D_bounds zero_le_one (z.2 + K - |(z.1 : ℝ)|)).2
      have h2 := (D_bounds zero_le_one (z.2 + K - a * |(z.1 : ℝ)|)).1
      have h3 := (D_bounds ha0.le (z.2 + K - a * |(z.1 : ℝ)|)).1
      have h4 : 0 ≤ (D 1 (z.2 + K - a * |(z.1 : ℝ)|) + D a (z.2 + K - a * |(z.1 : ℝ)|)) / (4 * a) :=
        div_nonneg (add_nonneg h2 h3) (by positivity)
      linarith

end ConeSandpile
