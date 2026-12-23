import Sphere.Average

/-!
# Capped radial reciprocals in dimension four

The two functions have Laplacians on opposite sides of minus eight times
the indicator of the smoothing ball. No asymptotic Green kernel is used.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace Sphere

/-- Replace b²/u by its tangent at b on the left. -/
def cap (b u : ℝ) := if u ≤ b then 2*b-u else b^2/u
def radial (a b : ℝ) (x : X) := cap b (sq x + a)

lemma cap_left {u b : ℝ} (h : u ≤ b) : cap b u = 2*b-u := if_pos h
lemma cap_right {u b : ℝ} (h : b ≤ u) (hb : 0 < b) : cap b u = b^2/u := by
  rcases h.eq_or_lt with e | e
  · subst u
    rw [cap_left le_rfl]
    field_simp
    ring
  · exact if_neg e.not_ge

private lemma cap_low {b : ℝ} (hb : 0 < b) (v : ℝ) : 2*b-v ≤ cap b v := by
  by_cases h : v ≤ b
  · exact (cap_left h).ge
  · rw [cap_right (le_of_not_ge h) hb]
    apply (le_div_iff₀ (by linarith : 0 < v)).mpr
    nlinarith [sq_nonneg (v-b)]

private lemma cap_high (b : ℝ) {v : ℝ} (hv : 0 < v) : cap b v ≤ b^2/v := by
  unfold cap
  split
  · apply (le_div_iff₀ hv).mpr
    nlinarith [sq_nonneg (v-b)]
  · exact le_rfl

private lemma cap_lower_slope {b : ℝ} (hb : 0 < b) (u : ℝ) :
    ∃ m : ℝ, m ≤ 1 ∧ ∀ v, m * (u-v) ≤ cap b v - cap b u := by
  by_cases he : u ≤ b
  · refine ⟨1, le_rfl, ?_⟩
    intro v
    rw [cap_left he]
    linarith [cap_low hb v]
  · have hu : b < u := lt_of_not_ge he
    have hu0 : 0 < u := hb.trans hu
    refine ⟨b^2/u^2, (div_le_one (by positivity)).mpr (pow_le_pow_left₀ hb.le hu.le 2), ?_⟩
    intro v
    rw [cap_right hu.le hb]
    by_cases hv : v ≤ b
    · rw [cap_left hv]
      field_simp
      nlinarith only [mul_nonneg hb.le (sq_nonneg (u-b)),
        mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (pow_le_pow_left₀ hb.le hu.le 2))]
    · have hv' : 0 < v := by linarith
      rw [cap_right (le_of_not_ge hv) hb]
      field_simp
      nlinarith only [mul_nonneg (sq_nonneg b) (sq_nonneg (u-v)), sq_nonneg (u-v)]

private lemma cap_upper_slope {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ v, 0 < v → cap b v - cap b u ≤ m * (1/v-1/u) := by
  by_cases he : u ≤ b
  · refine ⟨u^2, sq_nonneg u, ?_⟩
    intro v hv
    rw [cap_left he]
    by_cases h : v ≤ b
    · rw [cap_left h]
      field_simp
      nlinarith [sq_nonneg (v-u)]
    · rw [cap_right (le_of_not_ge h) hb]
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 2*v-b-u by linarith)]
  · refine ⟨b^2, sq_nonneg b, ?_⟩
    intro v hv
    rw [cap_right (le_of_not_ge he) hb]
    have h := cap_high b hv
    rw [mul_sub, mul_one_div, mul_one_div]
    linarith

lemma lap_radial_ge {b : ℝ} (hb : 0 < b) (a : ℝ) (x : X) :
    -8 ≤ lap (radial a b) x := by
  obtain ⟨m,hm,h⟩ := cap_lower_slope hb (sq x+a)
  have e : (∑ i : I, m * ((sq x+a) - (sq (x+dir i)+a))) = m * (-8) := by
    simp only [add_sub_add_right_eq_sub, ← mul_sum, ← neg_sub (sq (x+dir _) ) (sq x)]
    rw [sum_neg_distrib]
    exact congrArg (fun r => m * -r) (lap_sq x)
  have l : m * (-8) ≤ lap (radial a b) x := by
    rw [← e]
    exact sum_le_sum (fun i _ => h _)
  linarith

private lemma reciprocal_lower_pair {s z : ℝ} (hs : 1 < s) (hl : 0 < s-2*z)
    (hr : 0 < s+2*z) :
    (8*z^2-2*s)/(s*(s-1)^2) ≤ 1/(s-2*z)+1/(s+2*z)-2/(s-1) := by
  have hp : 0 < s := by linarith
  have hh : 0 < s-1 := by linarith
  rw [mul_comm (2:ℝ) z] at hl hr ⊢
  field_simp
  nlinarith only [sq_nonneg (4*z^2-s)]

private lemma reciprocal_upper_pair {s z : ℝ} (hs : 0 < s) (hz : z^2 ≤ s) :
    1/(s+3-2*z)+1/(s+3+2*z)-2/(s+2) ≤ (8*z^2-2*s)/((s+3)*(s+2)*s) := by
  have hl : 0 < s+3-2*z := by nlinarith [sq_nonneg (z-1)]
  have hr : 0 < s+3+2*z := by nlinarith [sq_nonneg (z+1)]
  have hp : 0 < s+3 := by linarith
  have hq : 0 < s+2 := by linarith
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg z) (show 0 ≤ 4*s-4*z^2+9 by linarith)]

private lemma radial_cancel (x : X) (m : ℝ) :
    (∑ j : Fin 4, (8*(x j : ℝ)^2-2*sq x)/m) = 0 := by
  simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, ← mul_sum]
  simp [← show sq x = ∑ j, (x j : ℝ)^2 from rfl]
  left
  ring

def bLo (t : ℕ) : ℝ := ((t:ℝ)-1)^2-1
def bHi (t : ℕ) : ℝ := ((t:ℝ)+1)^2+2

lemma bLo_pos {t : ℕ} (ht : 4 ≤ t) : 0 < bLo t := by
  have : 4 ≤ (t:ℝ) := by exact_mod_cast ht
  unfold bLo
  nlinarith

lemma bHi_pos (t : ℕ) : 0 < bHi t := by unfold bHi; positivity

private lemma lower_out {t : ℕ} (ht : 4 ≤ t) (x : X) (hx : (t:ℝ) < rad x) :
    0 ≤ lap (radial (-1) (bLo t)) x := by
  have ht' : 4 ≤ (t:ℝ) := by exact_mod_cast ht
  have hr (z : X) (hz : (t:ℝ)-1 ≤ rad z) :
      bLo t ≤ sq z + -1 := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ (t:ℝ)-1) hz 2
    rw [rad_sq] at h
    unfold bLo
    linarith
  have hc := hr x (by linarith)
  have hw (i : I) := hr (x+dir i) (by linarith [rad_step' x i])
  have hb := bLo_pos ht
  have hs : 1 < sq x := by linarith
  rw [lap_pair]
  calc
    0 = (bLo t)^2 * ∑ j : Fin 4,
        (8*(x j : ℝ)^2-2*sq x) / (sq x*(sq x-1)^2) := by rw [radial_cancel, mul_zero]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      unfold radial
      rw [cap_right (hw _) hb, cap_right (hw _) hb, cap_right hc hb, two_smul]
      have e₁ : sq (x+dir (j,true)) + -1 = sq x - 2*(x j : ℝ) := by
        rw [sq_step]
        norm_num
        ring
      have e₂ : sq (x+dir (j,false)) + -1 = sq x + 2*(x j : ℝ) := by
        rw [sq_step]
        norm_num
        ring
      rw [e₁,e₂]
      have h₁ := hw (j,true)
      have h₂ := hw (j,false)
      rw [e₁] at h₁
      rw [e₂] at h₂
      have h := mul_le_mul_of_nonneg_left
        (reciprocal_lower_pair hs (hb.trans_le h₁) (hb.trans_le h₂)) (sq_nonneg (bLo t))
      convert h using 1
      ring

private lemma upper_inner {t : ℕ} (x : X) (hx : rad x ≤ t) :
    lap (radial 2 (bHi t)) x = -8 := by
  have cap_in (z : X) (hz : rad z ≤ (t:ℝ)+1) :
      radial 2 (bHi t) z = 2*bHi t - (sq z+2) := by
    have h := pow_le_pow_left₀ (rad_nn z) hz 2
    rw [rad_sq] at h
    exact cap_left (add_le_add_left h 2)
  calc
    _ = -lap sq x := by
      rw [lap, lap, ← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [cap_in x (by linarith), cap_in _ (by linarith [rad_step x i])]
      ring
    _ = -8 := by rw [lap_sq]

private lemma upper_out (x : X) (hs : 0 < sq x) (b : ℝ) (hb : 0 < b) :
    lap (radial 2 b) x ≤ 0 := by
  obtain ⟨m,hm,h⟩ := cap_upper_slope hb (show 0 < sq x + 2 by linarith)
  rw [lap_pair]
  calc
    _ ≤ m * ∑ j : Fin 4, (8*(x j : ℝ)^2-2*sq x) / ((sq x+3)*(sq x+2)*sq x) := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      have h₁ := h (sq (x+dir (j,true))+2) (by linarith [sq_nn (x+dir (j,true))])
      have h₂ := h (sq (x+dir (j,false))+2) (by linarith [sq_nn (x+dir (j,false))])
      have e₁ : sq (x+dir (j,true)) + 2 = sq x + 3 - 2*(x j : ℝ) := by
        rw [sq_step]
        norm_num
        ring
      have e₂ : sq (x+dir (j,false)) + 2 = sq x + 3 + 2*(x j : ℝ) := by
        rw [sq_step]
        norm_num
        ring
      unfold radial
      rw [two_smul, e₁, e₂]
      rw [e₁] at h₁
      rw [e₂] at h₂
      have p := mul_le_mul_of_nonneg_left (reciprocal_upper_pair hs (coord_sq_le x j)) hm
      simp only [div_eq_mul_inv] at p h₁ h₂ ⊢
      linarith only [p, h₁, h₂]
    _ = 0 := by rw [radial_cancel, mul_zero]

theorem lap_lo {t : ℕ} (ht : 4 ≤ t) (x : X) :
    (if rad x ≤ t then (-8:ℝ) else 0) ≤ lap (radial (-1) (bLo t)) x := by
  split
  · exact lap_radial_ge (bLo_pos ht) (-1) x
  · next h => exact lower_out ht x (lt_of_not_ge h)

theorem lap_hi (t : ℕ) (x : X) :
    lap (radial 2 (bHi t)) x ≤ (if rad x ≤ t then (-8:ℝ) else 0) := by
  split
  · next h => exact (upper_inner x h).le
  · next h =>
    have hr : 0 < rad x := by have : (0:ℝ) ≤ t := by positivity
                              linarith
    exact upper_out x (by rw [← rad_sq]; positivity) (bHi t) (bHi_pos t)

end Sphere
