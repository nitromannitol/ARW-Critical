/-
The middle bound of the far estimates: a jump of bounded length has probability at least a multiple
of `ε`.
-/
import LongRange.StageBFar
import LongRange.Model.TorusLawPiece
import LongRange.Model.WalkConv

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

theorem FarMiddlePiece_holds : FarMiddlePiece := by
  intro meas mass torus d hd lam hlam A H L hH
  set m : ℝ := max A 1 with hm
  set c : ℝ := m ^ (-((d : ℝ) + 1)) with hc
  have hm1 : 1 ≤ m := le_max_right _ _
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨c⁻¹ ^ 3, 1 / 4, pow_pos (inv_pos.2 hc0) 3, by norm_num, fun α hα => ?_⟩
  obtain ⟨N₀, hN₀⟩ := (torus mass d hd).1 α hα
  refine ⟨max N₀ 2, fun N _ hN hodd p hp r hr β => ?_⟩
  have hN2 : 1 < N := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans hN)
  have hε : 0 < torusEps d N α := by
    obtain ⟨c₀, C₀, hc₀, -, h⟩ := (mass d hd).2
    exact ((mul_pos hc₀ hα.1).trans_le (h α hα).1).trans_le
      (hN₀ N ((le_max_left _ _).trans hN) hodd).1
  -- a short jump is at least a multiple of `ε`
  have hK : ∀ z : Torus d N, z ≠ 0 →
      radK A z ≤ c⁻¹ ^ 3 * (torusEps d N α)⁻¹ ^ 3 * torusStep α z ^ 3 := by
    intro z hz
    have hP : 0 ≤ torusStep α z := mul_nonneg hε.le (WalkConv.weight_nn _ _)
    unfold radK
    split_ifs with h
    swap
    · exact mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.2 hc0.le) 3)
        (pow_nonneg (inv_nonneg.2 hε.le) 3)) (pow_nonneg hP 3)
    have hx : torusLift z ≠ 0 := fun e => hz <| funext fun i =>
      (ZMod.valMinAbs_eq_zero _).1 (congrFun e i)
    have h1 : 1 ≤ euclNorm (torusLift z) := WalkConv.one_le_norm _ hx
    have h2 : c ≤ torusWeight α z := by
      rw [torusWeight, weight, ite_eq_right hx]
      calc c ≤ m ^ (-((d : ℝ) + α)) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by linarith [hα.2])
        _ ≤ euclNorm (torusLift z) ^ (-((d : ℝ) + α)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (h.2.trans (le_max_left _ _))
              (by linarith [hα.1, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    calc (1 : ℝ) = c⁻¹ ^ 3 * (torusEps d N α)⁻¹ ^ 3 * (torusEps d N α * c) ^ 3 := by
          rw [← mul_pow, ← mul_pow, show c⁻¹ * (torusEps d N α)⁻¹ * (torusEps d N α * c) = 1 by
            field_simp, one_pow]
      _ ≤ c⁻¹ ^ 3 * (torusEps d N α)⁻¹ ^ 3 * torusStep α z ^ 3 := by
          refine mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg hε.le hc0.le) ?_ 3)
            (mul_nonneg (pow_nonneg (inv_nonneg.2 hc0.le) 3) (pow_nonneg (inv_nonneg.2 hε.le) 3))
          exact mul_le_mul_of_nonneg_left h2 hε.le
  set K : Torus d N → ℝ := fun x => torusStep α x ^ 3 with hKdef
  have hpt : ∀ σ : PState (Torus d N), farPairs H L (radK A) σ
      ≤ c⁻¹ ^ 3 * (torusEps d N α)⁻¹ ^ 3 * farPairs H L K σ := by
    intro σ
    simp only [farPairs, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs with h
    · exact hK _ (sub_ne_zero.2 h.1)
    · rw [mul_zero]
  have h0 : ∀ σ : PState (Torus d N), 0 ≤ farPairs H L (radK A) σ := fun σ => by
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    unfold radK
    split_ifs <;> norm_num
  have hprob := (TorusLawPiece_holds d N lam α r p hd hN2 hlam hα.1 hr
    ⟨le_trans (by norm_num) hp.1, hp.2.le⟩).2
  have hok : ModelOK d N lam α r p := ⟨hd, hN2, hlam, hα.1, hr, le_trans (by norm_num) hp.1, hp.2⟩
  have hint : Integrable (fun ω => farPairs H L K (proc H β ω)) (torusLaw d N lam α r p) := by
    refine Integrable.of_bound (meas d N lam α r p hok H hH β (farPairs H L K))
      (∑ x : Torus d N, ∑ y : Torus d N, ‖K (x - y)‖) (ae_of_all _ fun ω => ?_)
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => norm_nonneg _).trans <| Finset.sum_le_sum fun x _ => ?_
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => norm_nonneg _).trans <| Finset.sum_le_sum fun y _ => ?_
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  unfold bSum
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun ω => h0 _) (hint.const_mul _)
    (ae_of_all _ fun ω => hpt _)

end Forest
end ArwLongrange
