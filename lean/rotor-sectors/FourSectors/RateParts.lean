import FourSectors.StatementsRate

/-!
Two more intermediate statements: the closed walk along the boundary of a finite set (first half of `CycleLemma`), and
the number of lattice points in a sector of a disk (for `LimitingProportions`). Only definitions.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

/-- Through every dual edge that separates `C` from its complement there is a closed walk of such edges, with `C` on the
right. -/
def BoundaryCycle : Prop := ∀ (k : Fin 4) (C : Finset Z2) (f : Z2 × Fin 4), IsSep k C f →
  ∃ (n : ℕ) (w : ℕ → Z2 × Fin 4), 0 < n ∧ w 0 = f ∧ (∀ i, w (i + n) = w i) ∧ (∀ i, IsSep k C (w i)) ∧
    ∀ i, (w (i + 1)).1 = (w i).1 + step (k + (w i).2)

/-- The share of the lattice points of a large disk whose angle lies in the sector `σ` at margin `e`. -/
def SectorCount : Prop := ∀ e : ℝ, 0 ≤ e → e < Real.pi / 8 → ∀ σ : Fin 4,
  Filter.Tendsto
    (fun r : ℝ => ({z : Z2 | z ≠ 0 ∧ zdNorm z < r ∧ InSector e (angle z) σ}.ncard : ℝ) / (Real.pi * r ^ 2))
    Filter.atTop
    (nhds ((![Real.pi, Real.pi / 4, Real.pi / 2, Real.pi / 4] σ - 2 * e) / (2 * Real.pi)))

end AlignedRotor.FourSectors
