/-
The tail at the threshold (line 301): the scaling with `r = ρ_⋆`, `a = 0` and `x = 1`, where
`tailLimit λ 0 1 = (π λ)^(-1/2)`.
-/
import LongRange.StageBLimitPieces

open ArwMonotonicity ArwDensity Filter MeasureTheory
open scoped Topology ENNReal

namespace ArwLongrange
namespace StageB

lemma tailLimit_zero_one {lam : ℝ} (hlam : 0 < lam) :
    tailLimit lam 0 1 = (Real.sqrt (Real.pi * lam))⁻¹ := by
  have hint : ∫ t in Set.Ioi (1 : ℝ), t ^ (-(3 / 2) : ℝ) = 2 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos, Real.one_rpow]
    norm_num
  have hus : uOf lam / sOf lam = lam⁻¹ := by
    have : 1 + lam ≠ 0 := by positivity
    unfold uOf sOf
    field_simp
    ring
  unfold tailLimit
  simp only [max_self, zero_div, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_mul, Real.exp_zero, mul_one]
  rw [hint, hus, Real.sqrt_inv, Real.sqrt_mul Real.pi_pos.le]
  have : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

theorem CriticalTailPiece_holds : CriticalTailPiece := by
  intro tail d hd lam hlam k hk α n hα hn hsize
  have mem : ∀ m, rhoStar d lam (α m) ∈ Set.Icc (0 : ℝ) 1 := by
    intro m
    unfold rhoStar
    refine ⟨Real.sInf_nonneg fun r hr => hr.1.1, ?_⟩
    rcases Set.eq_empty_or_nonempty {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < theta d lam (α m) r}
      with h | ⟨r, hr⟩
    · rw [h, Real.sInf_empty]
      exact zero_le_one
    · exact (csInf_le ⟨0, fun r hr => hr.1.1⟩ hr).trans hr.1.2
  have h := (tail d hd lam hlam k hk α n _ 0 hα hn hsize mem (by simp) 1 one_pos).1
  rw [tailLimit_zero_one hlam] at h
  refine h.congr fun m => ?_
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq, one_mul, ENNReal.ofReal_natCast]
  exact_mod_cast ENat.toENNReal_le (m := (n m : ℕ∞)) (n := J ω)

end StageB
end ArwLongrange
