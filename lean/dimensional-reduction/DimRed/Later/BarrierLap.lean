/-
The barrier at every site of the sector, including the one next to the centre.
-/
module

public import DimRed.Later.Pieces

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem barrierLap_holds (hfar : BarrierFar) : BarrierLap := by
  intro L hL z hz
  have h1 : 0 < z 0 := lt_of_le_of_lt (abs_nonneg _) hz
  by_cases h2 : 2 ≤ z 0
  · exact hfar L hL z hz h2
  have hz0 : z 0 = 1 := by omega
  have hz1 : z 1 = 0 := by
    rw [hz0] at hz
    exact abs_eq_zero.mp (by have := abs_nonneg (z 1); omega)
  have h00 : (z + unit (0 : Fin 2)) 0 = 2 := by simp [unit, hz0]
  have h01 : (z + unit (0 : Fin 2)) 1 = 0 := by simp [unit, hz1]
  have h10 : (z - unit (0 : Fin 2)) 0 = 0 := by simp [unit, hz0]
  have h11 : (z - unit (0 : Fin 2)) 1 = 0 := by simp [unit, hz1]
  have h20 : (z + unit (1 : Fin 2)) 0 = 1 := by simp [unit, hz0]
  have h21 : (z + unit (1 : Fin 2)) 1 = 1 := by simp [unit, hz1]
  have h30 : (z - unit (1 : Fin 2)) 0 = 1 := by simp [unit, hz0]
  have h31 : (z - unit (1 : Fin 2)) 1 = -1 := by simp [unit, hz1]
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have s4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have F0 : barF L z = Real.log L := by
    unfold barF; rw [hz0, hz1]; norm_num
  have F1 : barF L (z + unit (0 : Fin 2)) = 4 * (Real.log L - Real.log 2) := by
    unfold barF; rw [h00, h01]; norm_num [s4, Real.log_div hL0]
  have F2 : barF L (z - unit (0 : Fin 2)) = 0 := by
    unfold barF; rw [h10, h11]; norm_num
  have F3 : barF L (z + unit (1 : Fin 2)) = 0 := by
    unfold barF; rw [h20, h21]; norm_num
  have F4 : barF L (z - unit (1 : Fin 2)) = 0 := by
    unfold barF; rw [h30, h31]; norm_num
  unfold nbrSumR
  rw [Fin.sum_univ_two, F0, F1, F2, F3, F4]
  have := Real.log_two_lt_d9
  linarith

end DimRed.Later
