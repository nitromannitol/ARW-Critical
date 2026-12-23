import ArwDensity.DensityConjectureProb
import ArwDensity.LossBelow
/-
Activated random walk, the density conjecture with `MissAbove` as the only hypothesis.
`LossBelow` is `lossBelow_holds`; `MissAbove` is proved in `MissAbove.lean`.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

/-- With the hypothesis `MissAbove`: above the threshold `rhoC`, the origin of a
large box receives a particle with probability close to one. Under this hypothesis the mean
densities of the driven system on cubes converge to `rhoC`, which lies in `(0, 1]` and is the
density of the infinite-volume limit of the wired laws. -/
theorem density_conjecture_of_missAbove (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam)
    (hmiss : MissAbove d lam) :
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      Tendsto (fun w => meanDens d lam (cube d w)) atTop (𝓝 (rhoC d lam : ℝ)) ∧
      ∃ μ : Measure (Site d → Bool), IsWiredLimit d lam μ ∧ dens d μ = (rhoC d lam : ℝ) :=
  density_conjecture_of_rolla d lam hd hlam hmiss (lossBelow_holds d lam hd hlam)

/-- With the hypothesis `MissAbove`. The densities on the boxes `[-n, n]^d`
converge to `rhoC` in probability. -/
theorem density_conjecture_prob_of_missAbove (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam)
    (hmiss : MissAbove d lam) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => boxFluct d lam n (rhoC d lam : ℝ) ε) atTop (𝓝 0) :=
  density_conjecture_prob_of_rolla d lam hd hlam hmiss (lossBelow_holds d lam hd hlam) ε hε

end ArwDensity
