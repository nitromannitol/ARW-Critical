/-
The seeded theorem with the second order of the driven critical density filled in from
`HighDim.Theorem`. This is a file of its own, so that `LowerClosed` does not load the driven part.

Module `HighDimSeeded.Lower.SeededClosed`.
-/
import HighDimSeeded.Lower.LowerClosed
import HighDim.Theorem

open Filter ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower

/-- The driven critical density to second order: the expansion of the density at `J = 2`. -/
theorem ArwSecondOrder_holds : ArwSecondOrderStatement := by
  intro lam hlam
  obtain ⟨a, ⟨h0, h1, h2⟩, hE⟩ := ArwHighDim.mainARW_holds.1 lam hlam
  obtain ⟨C, hC⟩ := hE 2
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hC
  refine ⟨C, d₀, fun d hd => ?_⟩
  have h := hd₀ d hd
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2] at h
  have e : sOf lam + sOf lam * uOf lam * tauOf d
        + sOf lam * uOf lam * (2 + uOf lam ^ 2) * tauOf d ^ 2
      = lam / (1 + lam) / (2 * (d : ℝ)) ^ 0
        + lam / (1 + lam) * (1 - lam / (1 + lam)) / (2 * (d : ℝ)) ^ 1
        + lam / (1 + lam) * (1 - lam / (1 + lam)) * (2 + (1 - lam / (1 + lam)) ^ 2)
          / (2 * (d : ℝ)) ^ 2 := by
    simp only [sOf, uOf, tauOf]
    ring
  have e3 : C * tauOf d ^ 3 = C / (2 * (d : ℝ)) ^ (2 + 1) := by
    simp only [tauOf]
    ring
  rw [e, e3]
  exact h

/-- The seeded theorem. -/
theorem seeded_holds : SeededStatement :=
  seeded_of ArwSecondOrder_holds

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.ArwSecondOrder_holds
#print axioms ArwHighDim.Seeded.Lower.seeded_holds
