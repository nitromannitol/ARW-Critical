/-
The walk on the torus over short times. `hT U k z` is the probability that a walk of `k` steps
from `z` ends in `U`; for `k` at most half the side it obeys the point bound of the walk on `ℤ^d`.
-/
import HighDimSeeded.Lower.Proofs.Shared.TStep
import HighDimSeeded.Proofs.PointBound

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

open ArwHighDim.LoopAux

variable {d n : ℕ}

/-- The probability that the walk of `k` steps from `z` ends in `U`. -/
noncomputable def hT (U : Finset (Torus d n)) : ℕ → Torus d n → ℝ
  | 0, z => if z ∈ U then 1 else 0
  | k + 1, z => (∑ e : Fin d × Bool, hT U k (z + tvec e)) / (2 * (d : ℝ))

lemma hT_nonneg (U : Finset (Torus d n)) (k : ℕ) (z : Torus d n) : 0 ≤ hT U k z := by
  induction k generalizing z with
  | zero =>
    unfold hT
    split_ifs <;> norm_num
  | succ k ih =>
    rw [hT]
    exact div_nonneg (Finset.sum_nonneg fun e _ => ih _) (by positivity)

/-- The last step may also be taken backwards. -/
lemma hT_neg (U : Finset (Torus d n)) (k : ℕ) (z : Torus d n) :
    ∑ e : Fin d × Bool, hT U k (z - tvec e) = ∑ e : Fin d × Bool, hT U k (z + tvec e) := by
  have h : Function.Involutive fun e : Fin d × Bool => (e.1, !e.2) := fun e => by simp
  refine Eq.trans ?_ (Equiv.sum_comp (h.toPerm _) fun e => hT U k (z + tvec e))
  refine Finset.sum_congr rfl fun e _ => ?_
  change _ = hT U k (z + tvec (e.1, !e.2))
  rw [tvec_flip, ← sub_eq_add_neg]

lemma hT_eq_card (U : Finset (Torus d n)) (k : ℕ) (z : Torus d n) :
    hT U k z = (∑ s : Fin k → Fin d × Bool,
      if z + ∑ j, tvec (s j) ∈ U then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ k := by
  induction k generalizing z with
  | zero => simp [hT]
  | succ k ih =>
    rw [hT]
    simp only [ih]
    rw [← Finset.sum_div, div_div, ← pow_succ]
    congr 1
    refine Eq.trans ?_ (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k + 1) => Fin d × Bool)
      fun s => if z + ∑ j, tvec (s j) ∈ U then (1 : ℝ) else 0)
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun s _ => ?_
    simp [Fin.consEquiv, Fin.sum_univ_succ, add_assoc]

private lemma sum_tvec {k : ℕ} (s : Fin k → Fin d × Bool) :
    (∑ j, tvec (s j) : Torus d n) = fun i => (((∑ j, stp (s j)) i : ℤ) : ZMod (2 * n + 2)) := by
  funext i
  rw [Finset.sum_apply, Finset.sum_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = (s j).1
  · subst h
    cases hb : (s j).2 <;> simp [tvec, tstep, stp, sg, hb]
  · simp [tvec, tstep, stp, h]

private lemma abs_sum_stp {k : ℕ} (s : Fin k → Fin d × Bool) (i : Fin d) :
    |(∑ j, stp (s j)) i| ≤ (k : ℤ) := by
  rw [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ => (1 : ℤ)) fun j _ => ?_).trans_eq (by simp))
  unfold stp
  rw [Pi.single_apply]
  split_ifs
  · cases (s j).2 <;> simp [sg]
  · simp

/-- Over at most `n` steps the walk on the torus of side `2 n + 2` does not wrap. -/
private lemma lift_eq {k : ℕ} (hk : k ≤ n) (s t : Fin k → Fin d × Bool)
    (h : (∑ j, tvec (s j) : Torus d n) = ∑ j, tvec (t j)) :
    ∑ j, stp (s j) = ∑ j, stp (t j) := by
  funext i
  rw [sum_tvec, sum_tvec] at h
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h i)
  have h2 := abs_le.1 (abs_sum_stp s i)
  have h3 := abs_le.1 (abs_sum_stp t i)
  have h4 := Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- The point bound on the torus. -/
theorem hT_le (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ d n k : ℕ, 0 < d → 2 * j ≤ k → k ≤ n →
    ∀ (U : Finset (Torus d n)) (z : Torus d n), hT U k z ≤ U.card * (C / (d : ℝ) ^ j) := by
  obtain ⟨C, hC, h⟩ := PointBoundStmt_holds j
  refine ⟨C, hC, fun d n k hd hjk hkn U z => ?_⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpt (w : Torus d n) : (∑ s : Fin k → Fin d × Bool,
      if (∑ i, tvec (s i)) = w then (1 : ℝ) else 0) ≤ C / (d : ℝ) ^ j * (2 * (d : ℝ)) ^ k := by
    by_cases hex : ∃ s₀ : Fin k → Fin d × Bool, (∑ i, tvec (s₀ i)) = w
    · obtain ⟨s₀, hs₀⟩ := hex
      have h1 := h d hd k hjk (∑ i, stp (s₀ i))
      rw [PointBound.prob_eq hd, div_le_iff₀ (by positivity)] at h1
      refine le_trans ?_ h1
      unfold cnt
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases hs : (∑ i, tvec (s i)) = w
      · have := lift_eq hkn s s₀ (hs.trans hs₀.symm)
        rw [ite_eq_left hs, zero_add, ite_eq_left this]
      · rw [ite_eq_right hs]
        split_ifs <;> norm_num
    · rw [Finset.sum_eq_zero fun s _ => ite_eq_right fun hs => hex ⟨s, hs⟩]
      positivity
  rw [hT_eq_card, div_le_iff₀ (by positivity)]
  calc (∑ s : Fin k → Fin d × Bool, if z + ∑ i, tvec (s i) ∈ U then (1 : ℝ) else 0)
      ≤ ∑ s : Fin k → Fin d × Bool, ∑ u ∈ U,
          if (∑ i, tvec (s i)) = u - z then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs with hs
        · refine le_trans ?_ (Finset.single_le_sum (fun u _ => by split_ifs <;> norm_num) hs)
          rw [ite_eq_left (by abel)]
        · exact Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num
    _ = ∑ u ∈ U, ∑ s : Fin k → Fin d × Bool,
          if (∑ i, tvec (s i)) = u - z then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _u ∈ U, C / (d : ℝ) ^ j * (2 * (d : ℝ)) ^ k := Finset.sum_le_sum fun u _ => hpt _
    _ = U.card * (C / (d : ℝ) ^ j) * (2 * (d : ℝ)) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end ArwHighDim.Seeded.Lower
