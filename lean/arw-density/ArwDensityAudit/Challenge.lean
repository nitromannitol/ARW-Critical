import ArwDensityAudit.Vocabulary.Density

/-!
# Densities of activated random walk (statements over Mathlib only)

The two statements of the density conjecture have no hypothesis besides `1 ≤ d` and `0 < lam`. Here `rhoC` is the
supremum of the Poisson means for which the number of instructions used at the origin of the boxes is tight. That this
holds for a mean exactly if the odometer of `ℤ^d` at the origin is finite almost surely is one of the statements below;
that the latter is fixation in continuous time is Rolla's Theorem 2.7, not formalized. No person has read the argument.

The nine results, stated with every definition that they use. This file imports only Mathlib through the two files of
`Vocabulary/`. Each proof is the one intentional `sorry` of the challenge; `Solution.lean` proves the same theorems
from the library, and the comparator checks that the statements and the definitions they depend on are identical.
Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensityAudit

open ArwDensity

/-- The wired laws have an infinite-volume limit and the mean densities on cubes converge to its density. No hypothesis. -/
theorem density_exists :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    ∃ μ : Measure (Site d → Bool), IsWiredLimit d lam μ ∧
      lam / (1 + lam) ≤ dens d μ ∧ dens d μ ≤ 1 ∧
      Tendsto (fun w => meanDens d lam (cube d w)) atTop (𝓝 (dens d μ)) := by
  sorry

/-- On a finite set the wired law is the only stationary law of the driven-dissipative chain. No hypothesis. -/
theorem driven_stationary :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ V : Finset (Site d), V.Nonempty →
    driven d lam V (wired d lam V) = wired d lam V ∧
    ∀ p : (V → Bool) → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 → driven d lam V p = p →
      p = wired d lam V := by
  sorry

/-- The density conjecture. -/
theorem density_conjecture_holds :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
      0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      Tendsto (fun w => meanDens d lam (cube d w)) atTop (𝓝 (rhoC d lam : ℝ)) ∧
      ∃ μ : Measure (Site d → Bool), IsWiredLimit d lam μ ∧ dens d μ = (rhoC d lam : ℝ) := by
  sorry

/-- The same in probability for the boxes. -/
theorem density_conjecture_prob_holds :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => boxFluct d lam n (rhoC d lam : ℝ) ε) atTop (𝓝 0) := by
  sorry

/-- The mean densities of any stationary laws of the driven chain on the cubes of widths `w ≥ 1` converge to `rhoC`.
By `driven_stationary`, `wired` is such a family. -/
theorem density_of_stationary :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ p : (w : ℕ) → (cube d w → Bool) → ℝ,
    (∀ w, 1 ≤ w → (∀ x, 0 ≤ p w x) ∧ ∑ x, p w x = 1 ∧ driven d lam (cube d w) (p w) = p w) →
      Tendsto (fun w => meanCount (p w) / ((cube d w).card : ℝ)) atTop (𝓝 (rhoC d lam : ℝ)) := by
  sorry

/-- A Poisson mean is fixating, in the sense of `Fixates`, exactly if the odometer of `ℤ^d` at the origin is finite
almost surely. -/
theorem fixates_iff_odometer_lt_top :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ r : ℝ≥0,
    (Fixates d lam r ↔ ∀ᵐ ω ∂stackMeasure d lam r, odometer d ω 0 < ⊤) := by
  sorry

/-- Above `rhoC` the odometer at the origin is infinite almost surely. -/
theorem odometer_eq_top_of_rhoC_lt :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ r : ℝ≥0, rhoC d lam < r →
    ∀ᵐ ω ∂stackMeasure d lam r, odometer d ω 0 = ⊤ := by
  sorry

/-- Under the wired laws the density on the cube of width `w` converges in probability to the density of the
infinite-volume limit. -/
theorem density_exists_prob_cube :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun w => ∑ y ∈ Finset.univ.filter (fun y : cube d w → Bool =>
          ε < |(occ y : ℝ) / ((cube d w).card : ℝ) - dens d μ|), wired d lam (cube d w) y)
        atTop (𝓝 0) := by
  sorry

/-- The density conjecture in probability, on cubes of every width. -/
theorem density_conjecture_prob_cube :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun w => ∑ y ∈ Finset.univ.filter (fun y : cube d w → Bool =>
        ε < |(occ y : ℝ) / ((cube d w).card : ℝ) - (rhoC d lam : ℝ)|), wired d lam (cube d w) y)
      atTop (𝓝 0) := by
  sorry

end ArwDensityAudit
