/-
Line 99, the last sentence: moving the starting point of a step by a bounded distance costs at most
a constant factor, on the lattice and on the torus. The constant is `(1 + A) ^ (-(d + 1/4))`.
Used from the library: `weight_of_ne`, `weight_nonneg`, `one_le_euclNorm` (`LongRange/WalkShells`)
and `euclNorm_eq` (`LongRange/SplitBase`).
-/
import LongRange.Walk
import LongRange.WalkShells
import LongRange.SplitBase

open ArwMonotonicity

namespace ArwLongrange
namespace WalkShift

open WalkShells

variable {d : ℕ}

/-- The triangle inequality, from bounds on the coordinates. -/
lemma euclNorm_le_add {x y z : Site d} (h : ∀ i, |(z i : ℝ)| ≤ |(x i : ℝ)| + |(y i : ℝ)|) :
    euclNorm z ≤ euclNorm x + euclNorm y := by
  let v : Site d → EuclideanSpace ℝ (Fin d) := fun x => WithLp.toLp 2 fun i => |(x i : ℝ)|
  have hv : ∀ x : Site d, ‖v x‖ = euclNorm x := fun x => by
    rw [EuclideanSpace.norm_eq]
    simp [v, euclNorm, sq_abs]
  have h1 : euclNorm z ≤ ‖v x + v y‖ := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have e : (v x + v y) i = |(x i : ℝ)| + |(y i : ℝ)| := rfl
    rw [e, Real.norm_eq_abs, sq_abs]
    exact sq_le_sq.2 ((h i).trans (le_abs_self _))
  exact h1.trans ((norm_add_le _ _).trans_eq (by rw [hv, hv]))

/-- One step `b` which is within `A` of the step `a`. -/
lemma step_le {A α e : ℝ} (hA : 0 ≤ A) (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4)) (he : 0 ≤ e)
    {a b s : Site d} (hb : b ≠ 0) (hs : euclNorm s ≤ A)
    (h : ∀ i, |(b i : ℝ)| ≤ |(a i : ℝ)| + |(s i : ℝ)|) :
    (1 + A) ^ (-((d : ℝ) + 1 / 4)) * (e * weight α a) ≤ e * weight α b := by
  by_cases ha : a = 0
  · have h0 : weight α a = 0 := by simp [weight, ha]
    rw [h0, mul_zero, mul_zero]
    exact mul_nonneg he (weight_nonneg α b)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ he
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1A : (1 : ℝ) ≤ 1 + A := by linarith
  have ha1 := one_le_euclNorm ha
  have hb1 := one_le_euclNorm hb
  have hab : euclNorm b ≤ (1 + A) * euclNorm a := by
    have h2 := euclNorm_le_add h
    nlinarith [mul_le_mul_of_nonneg_left ha1 hA]
  rw [weight_of_ne ha, weight_of_ne hb]
  calc (1 + A) ^ (-((d : ℝ) + 1 / 4)) * euclNorm a ^ (-((d : ℝ) + α))
      ≤ (1 + A) ^ (-((d : ℝ) + α)) * euclNorm a ^ (-((d : ℝ) + α)) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le h1A (by linarith [hα.2]))
          (Real.rpow_nonneg (by linarith) _)
    _ = ((1 + A) * euclNorm a) ^ (-((d : ℝ) + α)) :=
        (Real.mul_rpow (by linarith) (by linarith)).symm
    _ ≤ euclNorm b ^ (-((d : ℝ) + α)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hab (by linarith [hα.1])

end WalkShift

open WalkShift WalkShells

theorem WalkShiftPiece_holds : WalkShiftPiece := by
  intro d _ A hA
  refine ⟨(1 + A) ^ (-((d : ℝ) + 1 / 4)), Real.rpow_pos_of_pos (by linarith) _,
    fun α hα => ⟨?_, ?_⟩⟩
  · intro x y w hx hw
    refine step_le hA hα (inv_nonneg.2 (tsum_nonneg (weight_nonneg α)))
      (sub_ne_zero.2 hw.symm) hx fun i => ?_
    have h : |y i - w i| ≤ |y i - x i| + |w i - x i| := by
      have e : y i - w i = (y i - x i) - (w i - x i) := by ring
      rw [e]
      exact abs_sub _ _
    simp only [Pi.sub_apply]
    exact_mod_cast h
  · intro N _ x y w hx hw
    have hb : torusLift (y - w) ≠ 0 := by
      intro h0
      refine hw (sub_eq_zero.1 (funext fun i => ?_)).symm
      exact (ZMod.valMinAbs_eq_zero _).1 (congrFun h0 i)
    refine step_le hA hα (inv_nonneg.2 (Finset.sum_nonneg fun z _ => weight_nonneg α _))
      hb hx fun i => ?_
    have e : (y - w) i = (y - x) i + -((w - x) i) := by
      simp only [Pi.sub_apply]
      ring
    have h : |(torusLift (y - w)) i| ≤ |(torusLift (y - x)) i| + |(torusLift (w - x)) i| := by
      simp only [torusLift, Int.abs_eq_natAbs, e]
      have h1 := ZMod.natAbs_valMinAbs_add_le ((y - x) i) (-((w - x) i))
      have h2 := Int.natAbs_add_le ((y - x) i).valMinAbs (-((w - x) i)).valMinAbs
      rw [ZMod.natAbs_valMinAbs_neg] at h2
      exact_mod_cast h1.trans h2
    exact_mod_cast h

end ArwLongrange
