import ArwDensity.DensityConjectureMiss
import ArwDensity.MissAbove

/-!
Activated random walk, the density conjecture with no hypothesis left, for every `d ≥ 1` and every
finite sleep rate `lam > 0`, symmetric nearest-neighbour walk.

`rhoC` is the supremum of the Poisson means for which the number of instructions used at the origin of
the boxes is tight. That this is fixation in continuous time is read off the literature (L. T. Rolla,
Activated random walks on `ℤ^d`, Theorem 2.7 with Corollary 2.8) and is not formalized. No person has
read the argument.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

/-- The mean densities of the driven system on cubes converge to
`rhoC`, which lies in `(0, 1]` and is the density of the infinite-volume limit of the wired
laws. -/
theorem density_conjecture_holds (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) :
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      Tendsto (fun w => meanDens d lam (cube d w)) atTop (𝓝 (rhoC d lam : ℝ)) ∧
      ∃ μ : Measure (Site d → Bool), IsWiredLimit d lam μ ∧ dens d μ = (rhoC d lam : ℝ) :=
  density_conjecture_of_missAbove d lam hd hlam (missAbove_holds d lam hd hlam)

/-- The densities on the boxes `[-n, n]^d` converge to `rhoC` in
probability. -/
theorem density_conjecture_prob_holds (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => boxFluct d lam n (rhoC d lam : ℝ) ε) atTop (𝓝 0) :=
  density_conjecture_prob_of_missAbove d lam hd hlam (missAbove_holds d lam hd hlam) ε hε

end ArwDensity
