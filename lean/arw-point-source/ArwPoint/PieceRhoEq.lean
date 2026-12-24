/-
Proposition `rho_eq` for activated random walk. A density to which the stationary patterns on cubes
concentrate is the fixation threshold, by the identification made for the density theorem.
-/
import ArwPoint.PiecesA
import Thermodynamic.StatWired
import Thermodynamic.RhoIdent

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwThermodynamic
open scoped Topology ENNReal Classical

namespace ArwPoint

theorem PieceRhoEq_holds : PieceRhoEq := by
  intro _ _ _ d _ hd lam hlam ρ _ h
  refine RhoIdent_holds d lam (le_trans one_le_two hd) hlam ρ fun δ hδ => ?_
  obtain ⟨c, hc, n0, hn0⟩ := h δ hδ
  have fam := family_wired (d := d) (lam := lam) (le_trans one_le_two hd) hlam
  have bound : ∀ n, n0 ≤ n → cubeFluct d lam n ρ δ ≤ Real.exp (-c * (n : ℝ) ^ d) := by
    intro n hn
    have := hn0 n hn
    rw [StatWired_holds d lam hlam, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at this
    refine le_trans (le_of_eq (Finset.sum_congr (Finset.filter_congr fun x _ => ?_)
      fun _ _ => rfl)) this
    have e : (∑ i, bitReal (x i)) = (occ x : ℝ) := by
      simp [bitReal, occ, Finset.sum_boole]
    rw [Set.mem_ofPred_eq, e]
  have hexp : Tendsto (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ d)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (((tendsto_pow_atTop (by omega : d ≠ 0)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (neg_neg_of_pos hc))
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) (eventually_atTop.2 ⟨n0, bound⟩) hexp
  exact Finset.sum_nonneg fun x _ => fam.nonneg _ _

end ArwPoint
