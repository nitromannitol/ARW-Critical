import ArwDensity.Defs
/-
Activated random walk on `ℤ^d`, the density conjecture.

STATEMENTS ONLY: `def ... : Prop`. Nothing is proved in this file.

The density conjecture is stated here with two facts from Rolla's theorems, `MissAbove` and
`LossBelow`, as hypotheses. Both are proved in this library, and `DensityConjectureFinal.lean` has
the theorems without them.
Three further statements, `BelowThresholdOfRolla`, `AtAndAboveOfRolla` and `ExtraParticlesOfRolla`, are
not proved and are left out.

Model: symmetric nearest-neighbour walk, sleep rate `lam` with `0 < lam` (finite), every `d ≥ 1`.
Not covered: `lam = ∞`, other jump laws, the torus and the cycle, continuous time.

The names ending in `OfRolla` take as hypotheses facts which follow from Theorems 2.7,
2.11 and (for `FixBelow`) 2.13 of L. T. Rolla, Activated random walks on `ℤ^d`,
arXiv:1906.05037 (see `Defs.lean`).
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

/-! ### No hypothesis from the literature -/

/-- The wired laws have an infinite-volume limit, and the mean densities on cubes converge to its
density, which lies in `[lam/(1+lam), 1]`. The value of the limit is not identified here. -/
def DensityExists : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    ∃ μ : Measure (Site d → Bool), IsWiredLimit d lam μ ∧
      lam / (1 + lam) ≤ dens d μ ∧ dens d μ ≤ 1 ∧
      Tendsto (fun w => meanDens d lam (cube d w)) atTop (𝓝 (dens d μ))

/-- The densities of the boxes converge in probability to the same number. -/
def DensityExistsProb : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ →
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => boxFluct d lam n (dens d μ) ε) atTop (𝓝 0)

/-- Upper bound for the limit density from the finite-volume criterion of activity. -/
def DensLeOfMiss : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ r : ℝ≥0, 0 < r →
    Tendsto (fun n => missBox d lam r n) atTop (𝓝 0) →
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → dens d μ ≤ (r : ℝ)

/-- Lower bound for the limit density when few particles leave the boxes. -/
def LeDensOfLoss : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ r : ℝ≥0,
    Tendsto (fun n => lossM d lam (box d n) r / ((box d n).card : ℝ)) atTop (𝓝 0) →
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → (r : ℝ) ≤ dens d μ

/-- On a nonempty finite set the driven-dissipative chain has the wired law as
its only stationary law. So `wired` is the invariant distribution of the driven-dissipative
system, about which the conjecture speaks. -/
def DrivenStationary : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ V : Finset (Site d), V.Nonempty →
    driven d lam V (wired d lam V) = wired d lam V ∧
    ∀ p : (V → Bool) → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 → driven d lam V p = p →
      p = wired d lam V

/-! ### With facts from Rolla's theorems as hypotheses -/

/-- The density conjecture: the limit density of the driven system is the
threshold. With `DrivenStationary` this is the form of the conjecture quoted by
Hoffman-Johnson-Junge, section 1.1, with `ρ_FE` read as the Poisson threshold `rhoC`, here under
`MissAbove` and `LossBelow`. That `rhoC` is the critical density is Rolla's Theorem 2.7, not
formalized; his Theorem 2.13 says that other initial laws have the same threshold. -/
def DensityConjectureOfRolla : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    MissAbove d lam → LossBelow d lam →
      0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      Tendsto (fun w => meanDens d lam (cube d w)) atTop (𝓝 (rhoC d lam : ℝ)) ∧
      ∃ μ : Measure (Site d → Bool), IsWiredLimit d lam μ ∧ dens d μ = (rhoC d lam : ℝ)

/-- The same in probability for the boxes. -/
def DensityConjectureProbOfRolla : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    MissAbove d lam → LossBelow d lam →
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => boxFluct d lam n (rhoC d lam : ℝ) ε) atTop (𝓝 0)

end ArwDensity
