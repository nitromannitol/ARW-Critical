/-
The sum over `ℤ^d` cut into shells: the series `∑ (n+1)^(-1-α)`, the shells of sites whose largest
coordinate has absolute value `k + 1` (their size and the Euclidean norm on them), the weights
`|x|^(-d-α)`, and the number of sites of a shell times the largest and the smallest weight on it.
The boxes are `ArwDensity.box`.
-/
import LongRange.Statements
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace WalkShells

/-! ## The series `∑ (n+1)^(-1-α)` -/

lemma pseries_summable {α : ℝ} (hα : 0 < α) :
    Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (1 + α) := by
  exact_mod_cast (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by linarith))

/-- The series `∑ (n+1)^(-1-α)` is at most `1 + 1/α`; this follows from the integral comparison
behind the asymptotics of the zeta function at `1`. -/
lemma pseries_le {α : ℝ} (hα : 0 < α) :
    ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + α) ≤ 1 + 1 / α := by
  have h := ZetaAsymptotics.zeta_limit_aux1 (s := 1 + α) (by linarith)
  have h0 : 0 ≤ ZetaAsymptotics.termTSum (1 + α) :=
    tsum_nonneg fun n => ZetaAsymptotics.term_nonneg _ _
  rw [add_sub_cancel_left] at h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + α) h0]

/-- One step of a telescoping sum: by Bernoulli's inequality, for `t ≥ 1` and `0 < α ≤ 1`,
`t^(-α) - (t+1)^(-α) ≤ α t^(-1-α)`. -/
lemma telescope_step {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {t : ℝ} (ht : 1 ≤ t) :
    t ^ (-α) - (t + 1) ^ (-α) ≤ α * (1 / t ^ (1 + α)) := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 ≤ 1 / t := by positivity
  have hs : -1 ≤ 1 / t := by linarith
  have hu1 : 1 ≤ (1 + 1 / t) ^ α := Real.one_le_rpow (by linarith) hα.le
  have hu2 : (1 + 1 / t) ^ α ≤ 1 + α * (1 / t) := rpow_one_add_le_one_add_mul_self hs hα.le hα1
  have hB : (t + 1) ^ α = t ^ α * (1 + 1 / t) ^ α := by
    rw [← Real.mul_rpow ht0.le (show (0 : ℝ) ≤ 1 + 1 / t by linarith), mul_add, mul_one,
      mul_one_div_cancel ht0.ne']
  have hA : 0 < t ^ α := Real.rpow_pos_of_pos ht0 α
  have hv1 : ((1 + 1 / t) ^ α)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1
  have hvu : ((1 + 1 / t) ^ α)⁻¹ * (1 + 1 / t) ^ α = 1 :=
    inv_mul_cancel₀ (show (0 : ℝ) < (1 + 1 / t) ^ α by linarith).ne'
  have key : 1 - ((1 + 1 / t) ^ α)⁻¹ ≤ α * (1 / t) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hv1)]
  rw [Real.rpow_neg ht0.le, Real.rpow_neg (show (0 : ℝ) ≤ t + 1 by linarith), hB,
    Real.rpow_add ht0, Real.rpow_one]
  calc (t ^ α)⁻¹ - (t ^ α * (1 + 1 / t) ^ α)⁻¹ = (t ^ α)⁻¹ * (1 - ((1 + 1 / t) ^ α)⁻¹) := by
        rw [mul_inv]; ring
    _ ≤ (t ^ α)⁻¹ * (α * (1 / t)) := mul_le_mul_of_nonneg_left key (inv_nonneg.2 hA.le)
    _ = α * (1 / (t * t ^ α)) := by rw [one_div, one_div, mul_inv]; ring

/-- The series `∑ (n+1)^(-1-α)` is at least `1/α` for `0 < α ≤ 1`, by telescoping. -/
lemma pseries_ge {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    1 / α ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + α) := by
  have hpart : ∀ N : ℕ, 1 - ((N : ℝ) + 1) ^ (-α) ≤
      α * ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ (1 + α) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      have := telescope_step hα hα1 hk
      push_cast
      linarith
  have hlim : Filter.Tendsto (fun N : ℕ => 1 - ((N : ℝ) + 1) ^ (-α)) Filter.atTop
      (nhds (1 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_rpow_neg_atTop hα).comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have h1 : 1 - 0 ≤ α * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + α) :=
    le_of_tendsto' hlim fun N => (hpart N).trans (mul_le_mul_of_nonneg_left
      (Summable.sum_le_tsum _ (fun i _ => by positivity) (pseries_summable hα)) hα.le)
  rw [div_le_iff₀ hα]
  linarith

/-! ## Boxes and shells -/

lemma box_mono (d k : ℕ) : box d k ⊆ box d (k + 1) := by
  intro x hx
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  have := hx i
  push_cast
  constructor <;> omega

lemma zero_mem_box (d N : ℕ) : (0 : Site d) ∈ box d N := by
  simp only [box, Fintype.mem_piFinset, Pi.zero_apply, Finset.mem_Icc]
  intro _
  constructor <;> omega

/-- Every finite set of sites lies in some box. -/
lemma exists_box (d : ℕ) (u : Finset (Site d)) : ∃ N, u ⊆ box d N := by
  refine ⟨u.sup fun x => Finset.univ.sup fun i => (x i).natAbs, fun x hx => ?_⟩
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h1 : (x i).natAbs ≤ u.sup fun x => Finset.univ.sup fun i => (x i).natAbs :=
    (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun x => Finset.univ.sup fun i => (x i).natAbs) hx)
  have h2 : |x i| ≤ ((u.sup fun x => Finset.univ.sup fun i => (x i).natAbs : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  exact abs_le.mp h2

lemma card_box (d N : ℕ) : ((box d N).card : ℝ) = (2 * (N : ℝ) + 1) ^ d := by
  simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  norm_cast
  congr 1
  rw [Int.card_Icc]
  omega

lemma card_shell (d k : ℕ) :
    ((box d (k + 1) \ box d k).card : ℝ) = (2 * (k : ℝ) + 3) ^ d - (2 * k + 1) ^ d := by
  rw [Finset.card_sdiff_of_subset (box_mono d k),
    Nat.cast_sub (Finset.card_le_card (box_mono d k)), card_box, card_box]
  push_cast
  ring

lemma ne_zero_of_shell {d k : ℕ} {x : Site d} (hx : x ∈ box d (k + 1) \ box d k) :
    x ≠ 0 := by
  rintro rfl
  exact (Finset.mem_sdiff.mp hx).2 (zero_mem_box d k)

/-- On the shell of sites whose largest coordinate has absolute value `k + 1`, the Euclidean norm
lies between `k + 1` and `d (k + 1)`. -/
lemma shell_norm {d k : ℕ} {x : Site d} (hx : x ∈ box d (k + 1) \ box d k) :
    (k : ℝ) + 1 ≤ euclNorm x ∧ euclNorm x ≤ d * ((k : ℝ) + 1) := by
  simp only [Finset.mem_sdiff, box, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hx
  obtain ⟨hin, j, hj⟩ := hx
  have hsum : 0 ≤ ∑ i, ((x i : ℝ)) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsq : ∀ i, ((x i : ℝ)) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
    intro i
    have a : -((k : ℝ) + 1) ≤ x i := by exact_mod_cast (hin i).1
    have b : (x i : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (hin i).2
    exact sq_le_sq' a b
  have hj' : (k : ℤ) + 1 ≤ x j ∨ x j ≤ -((k : ℤ) + 1) := by omega
  have h1 : (k : ℝ) + 1 ≤ |(x j : ℝ)| := by
    rcases hj' with h | h
    · have h' : (k : ℝ) + 1 ≤ x j := by exact_mod_cast h
      linarith [le_abs_self (x j : ℝ)]
    · have h' : (x j : ℝ) ≤ -((k : ℝ) + 1) := by exact_mod_cast h
      linarith [neg_abs_le (x j : ℝ)]
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fin.pos j).ne'
  have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  constructor
  · rw [euclNorm, Real.le_sqrt hk0 hsum]
    calc ((k : ℝ) + 1) ^ 2 ≤ |(x j : ℝ)| ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = (x j : ℝ) ^ 2 := sq_abs _
      _ ≤ ∑ i, ((x i : ℝ)) ^ 2 :=
        Finset.single_le_sum (f := fun i => ((x i : ℝ)) ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ j)
  · rw [euclNorm, Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ d * ((k : ℝ) + 1))]
    have hdd : (d : ℝ) * ((k : ℝ) + 1) ^ 2 ≤ (d : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    calc ∑ i, ((x i : ℝ)) ^ 2 ≤ ∑ _i : Fin d, ((k : ℝ) + 1) ^ 2 :=
          Finset.sum_le_sum fun i _ => hsq i
      _ = (d : ℝ) * ((k : ℝ) + 1) ^ 2 := by simp
      _ ≤ ((d : ℝ) * ((k : ℝ) + 1)) ^ 2 := by rw [mul_pow]; exact hdd

/-! ## The weights -/

lemma weight_of_ne {d : ℕ} {α : ℝ} {x : Site d} (hx : x ≠ 0) :
    weight α x = euclNorm x ^ (-((d : ℝ) + α)) := by
  simp [weight, hx]

lemma weight_nonneg {d : ℕ} (α : ℝ) (x : Site d) : 0 ≤ weight α x := by
  unfold weight
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _

lemma one_le_euclNorm {d : ℕ} {x : Site d} (hx : x ≠ 0) : 1 ≤ euclNorm x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have h1 : (1 : ℝ) ≤ |(x j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have h2 : (1 : ℝ) ≤ (x j : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith
  rw [euclNorm, Real.le_sqrt zero_le_one (Finset.sum_nonneg fun i _ => sq_nonneg _), one_pow]
  exact h2.trans (Finset.single_le_sum (f := fun i => ((x i : ℝ)) ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ j))

lemma weight_le_one {d : ℕ} {α : ℝ} (hα : 0 < α) (x : Site d) : weight α x ≤ 1 := by
  by_cases hx : x = 0
  · simp [weight, hx]
  · rw [weight_of_ne hx]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_euclNorm hx) (by linarith)

lemma weight_neg {d : ℕ} (α : ℝ) (x : Site d) : weight α (-x) = weight α x := by
  have h : euclNorm (-x) = euclNorm x := by
    unfold euclNorm
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.neg_apply, Int.cast_neg, neg_sq]
  simp only [weight, h, neg_eq_zero]

lemma sum_box_zero {d : ℕ} (α : ℝ) : ∑ x ∈ box d 0, weight α x = 0 := by
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx0 : x = 0 := funext fun i => by
    have h := Fintype.mem_piFinset.mp hx i
    simp only [Finset.mem_Icc, Nat.cast_zero, neg_zero] at h
    exact le_antisymm h.2 h.1
  rw [hx0]
  simp [weight]

/-- `t^(d-1) t^(-d-α) = t^(-1-α)`. -/
lemma pow_mul_rpow {t : ℝ} (ht : 0 < t) {d : ℕ} (hd : 1 ≤ d) (α : ℝ) :
    t ^ (d - 1) * t ^ (-((d : ℝ) + α)) = 1 / t ^ (1 + α) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add ht, one_div, ← Real.rpow_neg ht.le, Nat.cast_sub hd]
  congr 1
  push_cast
  ring

/-- The number of sites of a shell times the largest weight on it. -/
lemma shell_upper (d k : ℕ) (hd : 1 ≤ d) (α : ℝ) :
    ((box d (k + 1) \ box d k).card : ℝ) * ((k : ℝ) + 1) ^ (-((d : ℝ) + α)) ≤
      2 * d * 3 ^ (d - 1) * (1 / ((k : ℝ) + 1) ^ (1 + α)) := by
  rw [card_shell]
  have ht0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have e1 : |2 * (k : ℝ) + 3 - (2 * k + 1)| = 2 := by
    rw [show 2 * (k : ℝ) + 3 - (2 * k + 1) = 2 by ring]
    norm_num
  have e2 : max |2 * (k : ℝ) + 3| |2 * (k : ℝ) + 1| ≤ 3 * ((k : ℝ) + 1) := by
    rw [abs_of_pos (show (0 : ℝ) < 2 * k + 3 by positivity),
      abs_of_pos (show (0 : ℝ) < 2 * k + 1 by positivity)]
    exact max_le (by linarith) (by linarith)
  have e3 : max |2 * (k : ℝ) + 3| |2 * (k : ℝ) + 1| ^ (d - 1) ≤
      (3 * ((k : ℝ) + 1)) ^ (d - 1) :=
    pow_le_pow_left₀ (by positivity) e2 _
  have hcard : (2 * (k : ℝ) + 3) ^ d - (2 * k + 1) ^ d ≤
      2 * d * 3 ^ (d - 1) * ((k : ℝ) + 1) ^ (d - 1) := by
    calc (2 * (k : ℝ) + 3) ^ d - (2 * k + 1) ^ d
        ≤ |(2 * (k : ℝ) + 3) ^ d - (2 * k + 1) ^ d| := le_abs_self _
      _ ≤ |2 * (k : ℝ) + 3 - (2 * k + 1)| * d *
            max |2 * (k : ℝ) + 3| |2 * (k : ℝ) + 1| ^ (d - 1) :=
              abs_pow_sub_pow_le _ _ _
      _ ≤ 2 * d * (3 * ((k : ℝ) + 1)) ^ (d - 1) := by
          rw [e1]
          exact mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = 2 * d * 3 ^ (d - 1) * ((k : ℝ) + 1) ^ (d - 1) := by rw [mul_pow]; ring
  calc ((2 * (k : ℝ) + 3) ^ d - (2 * k + 1) ^ d) * ((k : ℝ) + 1) ^ (-((d : ℝ) + α))
      ≤ 2 * d * 3 ^ (d - 1) * ((k : ℝ) + 1) ^ (d - 1) * ((k : ℝ) + 1) ^ (-((d : ℝ) + α)) :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg ht0.le _)
    _ = _ := by rw [← pow_mul_rpow ht0 hd]; ring

/-- The number of sites of a shell times the smallest weight on it. -/
lemma shell_lower (d k : ℕ) (hd : 1 ≤ d) {α : ℝ} (hα1 : α ≤ 1) :
    2 * (d : ℝ) ^ (-((d : ℝ) + 1)) * (1 / ((k : ℝ) + 1) ^ (1 + α)) ≤
      ((box d (k + 1) \ box d k).card : ℝ) * ((d : ℝ) * ((k : ℝ) + 1)) ^ (-((d : ℝ) + α)) := by
  rw [card_shell]
  have ht0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcard : 2 * ((k : ℝ) + 1) ^ (d - 1) ≤ (2 * (k : ℝ) + 3) ^ d - (2 * k + 1) ^ d := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    have h1 : ((k : ℝ) + 1) ^ m ≤ (2 * (k : ℝ) + 1) ^ m :=
      pow_le_pow_left₀ ht0.le (by linarith) m
    have h2 : (2 * (k : ℝ) + 1) ^ m ≤ (2 * (k : ℝ) + 3) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * k + 3)]
  have hpow : (d : ℝ) ^ (-((d : ℝ) + 1)) ≤ (d : ℝ) ^ (-((d : ℝ) + α)) :=
    Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  have hQ : 0 ≤ ((k : ℝ) + 1) ^ (-((d : ℝ) + α)) := Real.rpow_nonneg ht0.le _
  rw [Real.mul_rpow (Nat.cast_nonneg d) ht0.le, ← pow_mul_rpow ht0 hd α]
  calc 2 * (d : ℝ) ^ (-((d : ℝ) + 1)) *
        (((k : ℝ) + 1) ^ (d - 1) * ((k : ℝ) + 1) ^ (-((d : ℝ) + α)))
      = (2 * ((k : ℝ) + 1) ^ (d - 1)) *
        ((d : ℝ) ^ (-((d : ℝ) + 1)) * ((k : ℝ) + 1) ^ (-((d : ℝ) + α))) := by ring
    _ ≤ _ := mul_le_mul hcard (mul_le_mul_of_nonneg_right hpow hQ)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) hQ)
        (le_trans (by positivity) hcard)

end WalkShells
end ArwLongrange
