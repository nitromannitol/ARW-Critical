/-
The gap between the two critical densities: from the second-order expansions of the critical
density of the seeded system and of the driven system, their difference equals
`s² u² τ²` up to an error of order `τ³`, where `τ = 1/(2d)`.
-/
import HighDimSeeded.Lower.Pieces2

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded.Lower

/-- The two critical densities separate at second order: subtracting the two second-order
expansions, the terms of order zero and one cancel, and since `u = 1 - s` the difference of the
second-order coefficients `s u (2 + u²) - s u (2 + u - 2 s u)` equals `s² u²`. The error terms
add up by the triangle inequality. -/
theorem GapPiece_holds : GapPiece := by
  intro hS hA lam hlam
  obtain ⟨C₁, d₁, h₁⟩ := hS lam hlam
  obtain ⟨C₂, d₂, h₂⟩ := hA lam hlam
  refine ⟨C₁ + C₂, max d₁ d₂, fun d hd => ?_⟩
  have e1 := abs_le.mp (h₁ d (le_of_max_le_left hd))
  have e2 := abs_le.mp (h₂ d (le_of_max_le_right hd))
  have hu : uOf lam = 1 - sOf lam := rfl
  rw [hu] at e1 e2 ⊢
  -- The second-order coefficients differ by exactly `s² u²` when `u = 1 - s`.
  have key : sOf lam * (1 - sOf lam) * (2 + (1 - sOf lam) ^ 2) * tauOf d ^ 2
      - sOf lam * (1 - sOf lam) * (2 + (1 - sOf lam) - 2 * sOf lam * (1 - sOf lam))
        * tauOf d ^ 2
      = sOf lam ^ 2 * (1 - sOf lam) ^ 2 * tauOf d ^ 2 := by ring
  rw [abs_le]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, key]

end ArwHighDim.Seeded.Lower
