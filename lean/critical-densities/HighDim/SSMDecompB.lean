/-
The piece `DecompB` of SSMPieces.lean: the coefficient for the walk on a finite set of sites is
the sum of `kappaS` over the sets of oriented nearest neighbour edges, divided by `(2d)^n`.
Rescaling of `p` and inversion of the alternating sum, as in Decomposition.lean.
-/
import HighDim.SSMPieces
import HighDim.Decomposition

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

theorem DecompB_holds : DecompB := by
  intro _ _ d hd V n _
  set A := Finset.univ.filter fun e : V × V => Adj (e.1 : Site d) e.2 with hA
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc : (0 : ℝ) < 1 / (2 * d) := one_div_pos.mpr (by linarith)
  have hW : ∀ p : ℝ, p • walkM d V = ind A (p * (1 / (2 * d))) := by
    intro p
    ext i j
    rw [Matrix.smul_apply]
    simp only [walkM, grid, ind, hA, Matrix.of_apply, Finset.mem_filter,
      Finset.mem_univ, true_and, smul_eq_mul]
    split_ifs <;> ring
  have hm : pcoef ssmSite n d V n = fun t => (1 / (2 * (d : ℝ))) ^ n
      * coef (fun y => Real.log (Phic ssmSite n (ind A y) t)) n := by
    funext t
    unfold pcoef
    simp only [hW]
    exact coef_comp_mul (fun y => Real.log (Phic ssmSite n (ind A y) t)) hc n
  unfold mS
  rw [hm, deriv_const_mul_field]
  simp only [kappaS]
  rw [sum_powerset_alt (fun E' => deriv
    (fun t => coef (fun y => Real.log (Phic ssmSite n (ind E' y) t)) n) 0), div_pow, one_pow]
  ring

end ArwHighDim
