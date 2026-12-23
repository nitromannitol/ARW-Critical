import ArwDensity.DensityProb
import ArwDensity.DensityConjecture
/-
Activated random walk, the density conjecture in probability for the boxes, with `MissAbove`
and `LossBelow` as hypotheses. The theorem without them is `density_conjecture_prob_holds`.
-/

namespace ArwDensity

/-- The density conjecture with the two hypotheses `MissAbove` and `LossBelow`.
This is the form in probability for the boxes `[-n, n]^d`. -/
theorem density_conjecture_prob_of_rolla : DensityConjectureProbOfRolla := by
  intro d lam hd hlam H1 H3 ε hε
  obtain ⟨_, _, _, μ, hμ, hdens⟩ := density_conjecture_of_rolla d lam hd hlam H1 H3
  rw [← hdens]
  exact density_exists_prob d lam hd hlam μ hμ ε hε

end ArwDensity
