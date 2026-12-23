/-
The disk at a central point of a scale that is not witnessed, and the subdisk of a requested type
.
-/
import FinalRotors.G9c
import FinalRotors.G9aApprox
import FinalRotors.G9aScale

namespace FinalRotors

open AlignedRotor Complex MeasureTheory

theorem diskFromCentral_holds : diskFromCentral := by
  intro D j hD hj lam central notW
  obtain ⟨q, m, q0, qle, app, cop⟩ := pigeonholeApprox_holds lam (2 ^ j) Nat.one_le_two_pow
  push_cast at qle app
  have qle' : ‖toC q‖ ≤ 2 ^ (j + 1) := by
    rw [pow_succ]
    linarith
  have good : ¬ (‖toC q‖ < 2 ^ j / 2 ^ D ∨ ¬ Dioph ((2 : ℝ) ^ (-(4 * (D : ℤ)))) q m) := fun h =>
    notW (badScaleWitness_holds D j hD (by omega) lam q m q0 qle' app cop h)
  obtain ⟨big, dio⟩ := not_or.1 good
  rw [not_lt] at big
  rw [not_not] at dio
  refine ⟨q, m, big, qle', cop, dio, fun x hx => ?_⟩
  set n : ℝ := ‖toC q‖ with hn
  set c : ℂ := toC m / (starRingEnd ℂ) (toC q) with hc
  have cs : (starRingEnd ℂ) (toC q) ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 q0)
  have near : ‖lam - c‖ ≤ 4 / n ^ 2 := by
    have e : lam - c = (lam * (starRingEnd ℂ) (toC q) - toC m) / (starRingEnd ℂ) (toC q) := by
      rw [hc, sub_div, mul_div_cancel_right₀ _ cs]
    have two : (2 : ℝ) / 2 ^ j ≤ 4 / n := by
      rw [div_le_div_iff₀ (by positivity) q0]
      rw [pow_succ] at qle'
      linarith
    rw [e, norm_div, Complex.norm_conj, ← hn, sq, ← div_div]
    exact div_le_div_of_nonneg_right (app.trans two) q0.le
  have far : ‖x - lam‖ ≤ 8 / n ^ 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    refine (norm_sub_le_norm_sub_add_norm_sub x c lam).trans ?_
    rw [norm_sub_rev c lam, show (8 : ℝ) / n ^ 2 = 4 / n ^ 2 + 4 / n ^ 2 by ring]
    exact add_le_add hx near
  have small : (2 : ℝ) ^ sqLevel D j * (8 / n ^ 2) ≤ 1 / 8 := by
    have e : (2 : ℝ) ^ sqLevel D j * (64 * (2 ^ D) ^ 2) = (2 ^ j) ^ 2 := by
      rw [← pow_mul, ← pow_mul, show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_add, ← pow_add]
      congr 1
      unfold sqLevel
      omega
    have le : (2 : ℝ) ^ j ≤ n * 2 ^ D := by rwa [div_le_iff₀ (by positivity)] at big
    have sq2 := pow_le_pow_left₀ (by positivity) le 2
    rw [← e, mul_pow, ← mul_assoc] at sq2
    have h := le_of_mul_le_mul_right sq2 (by positivity)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have co : ∀ a b : ℝ, |a - b| ≤ 8 / n ^ 2 → Int.fract ((2 : ℝ) ^ sqLevel D j * b) ∈ Set.Ico (1 / 4 : ℝ) (3 / 4) →
      ⌊(2 : ℝ) ^ sqLevel D j * a⌋ = ⌊(2 : ℝ) ^ sqLevel D j * b⌋ := by
    intro a b d f
    have p : (0 : ℝ) < 2 ^ sqLevel D j := by positivity
    have d' := (mul_le_mul_of_nonneg_left d p.le).trans small
    rw [← abs_of_pos p, ← abs_mul, mul_sub, abs_le] at d'
    rw [Int.fract] at f
    rw [Int.floor_eq_iff]
    constructor <;> linarith [f.1, f.2, d'.1, d'.2]
  have re : |x.re - lam.re| ≤ 8 / n ^ 2 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans far
  have im : |x.im - lam.im| ≤ 8 / n ^ 2 := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans far
  show dyadOf (sqLevel D j) x = dyadOf (sqLevel D j) lam
  unfold dyadOf
  rw [co _ _ re central.1, co _ _ im central.2]

theorem subdisk_holds : subdisk := by
  intro one σ σ0 σ1 q m q0
  set n : ℝ := ‖toC q‖ with hn
  have cs : (starRingEnd ℂ) (toC q) ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 q0)
  set w : ℂ := if one then ((3 * σ ^ 3 / 2 : ℝ) : ℂ) * I else ((3 * σ ^ 3 / 2 : ℝ) : ℂ) with hw
  set z : ℂ := toC m / (starRingEnd ℂ) (toC q) + w / (starRingEnd ℂ) (toC q) ^ 2 with hz
  have pos : 0 ≤ 3 * σ ^ 3 / 2 := by positivity
  have nw : ‖w‖ = 3 * σ ^ 3 / 2 := by
    rw [hw]
    split_ifs
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg pos]
    · rw [Complex.norm_of_nonneg pos]
  have s2 : σ ^ 2 ≤ 1 / 4 := by nlinarith
  have s3 : σ ^ 3 ≤ 1 / 8 := by
    have := pow_le_pow_left₀ σ0.le σ1 3
    norm_num at this
    linarith
  have s5 : σ ^ 5 ≤ σ ^ 3 / 4 := by
    have h := mul_le_mul_of_nonneg_left s2 (show 0 ≤ σ ^ 3 by positivity)
    rw [← pow_add, show 3 + 2 = 5 from rfl] at h
    linarith
  have s50 : 0 ≤ σ ^ 5 := by positivity
  refine ⟨z, ?_, fun lam hlam => ?_⟩
  · refine Metric.closedBall_subset_closedBall' ?_
    have e : dist z (toC m / (starRingEnd ℂ) (toC q)) = 3 * σ ^ 3 / 2 / n ^ 2 := by
      rw [dist_eq_norm, hz, add_sub_cancel_left, norm_div, norm_pow, Complex.norm_conj, nw]
    rw [e, show σ ^ 5 / (10 * n ^ 2) = σ ^ 5 / 10 / n ^ 2 by ring, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg n)
  set d : ℂ := (starRingEnd ℂ) (toC q) ^ 2 * (lam - z) with hd
  have mu_eq : mu lam q m = d + w := by
    rw [mu, hd, hz]
    field_simp
    ring
  have nd : ‖d‖ ≤ σ ^ 5 / 10 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hlam
    rw [hd, norm_mul, norm_pow, Complex.norm_conj, ← hn]
    refine (mul_le_mul_of_nonneg_left hlam (sq_nonneg n)).trans (le_of_eq ?_)
    have : n ≠ 0 := q0.ne'
    field_simp
  have up : ‖d + w‖ ≤ 2 * σ ^ 3 := by
    refine (norm_add_le _ _).trans ?_
    rw [nw]
    linarith
  have low : σ ^ 3 ≤ ‖d + w‖ := by
    have h := norm_sub_norm_le w (-d)
    rw [norm_neg, sub_neg_eq_add, add_comm w, nw] at h
    linarith
  have off : σ ^ 5 / 10 ≤ σ ^ 2 * ‖d + w‖ := by
    have h := mul_le_mul_of_nonneg_left low (sq_nonneg σ)
    rw [← pow_add, show 2 + 3 = 5 from rfl] at h
    linarith
  refine ⟨by rw [epsOf, mu_eq]; exact low, by rw [epsOf, mu_eq]; exact up, ?_⟩
  unfold OffDiag epsOf
  rw [mu_eq]
  refine le_trans ?_ off
  refine le_trans ?_ nd
  cases one
  · have e : (d + w).im = d.im := by simp [hw, -Complex.ofReal_div, -Complex.ofReal_mul, -Complex.ofReal_pow]
    simp only [Bool.false_eq_true, if_false, e]
    exact Complex.abs_im_le_norm d
  · have e : (d + w).re = d.re := by simp [hw, -Complex.ofReal_div, -Complex.ofReal_mul, -Complex.ofReal_pow]
    simp only [if_true, e]
    exact Complex.abs_re_le_norm d

end FinalRotors

#print axioms FinalRotors.diskFromCentral_holds
#print axioms FinalRotors.subdisk_holds
