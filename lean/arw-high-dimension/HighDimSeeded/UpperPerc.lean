/-
Seeded activated random walk in high dimensions: the percolation statement (l.236-246) in three
pieces. They are stated here because they use the Peierls estimate of the lattice library.
-/
import HighDimSeeded.UpperPieces
import LatticeProb.Percolation.Peierls.Bound

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace ArwHighDim.Seeded

/-- The site examined at step `n`, if the queue is not yet empty. -/
def exam (b : ℕ → Bool) (n : ℕ) : Option (ℤ × ℤ) := (clRun b n).queue.head?

/-- The site `x` is examined at some step and found closed. -/
def ExClosed (b : ℕ → Bool) (x : ℤ × ℤ) : Prop := ∃ n, exam b n = some x ∧ b n = false

/-- A site of the planar lattice of the Peierls library as a pair. -/
def planeSite (x : LatticeProb.Site 2) : ℤ × ℤ := (x 0, x 1)

/-- No site is examined twice (about 80 lines: the queue has no repetition, lies in `seen`, and
an examined site never enters it again). -/
def PercOnceStmt : Prop :=
  ∀ (b : ℕ → Bool) (n m : ℕ) (x : ℤ × ℤ), exam b n = some x → exam b m = some x → n = m

/-- If the origin is open and the number of open sites stays bounded, then a closed circuit
(a `*`-connected set near the origin) lies among the sites examined and found closed (about 150
lines: the queue empties, so every neighbour of an open site is examined; apply
`LatticeProb.Percolation.Peierls.originBad_of_finite` to the configuration which is closed exactly
on `ExClosed`). -/
def PercCircuitStmt : Prop :=
  PercOnceStmt → ∀ b : ℕ → Bool, b 0 = true → ¬ (∀ N : ℕ, ∃ n, N ≤ (clRun b n).openCount) →
    ∃ j : ℕ, ∃ z ∈ LatticeProb.Percolation.xmh4_centFinset 2 (j + 1),
      ∃ F : Finset (LatticeProb.Site 2), z ∈ F ∧ F.card = j + 1 ∧
        LatticeProb.Percolation.Peierls.xmh_SConn (F : Set (LatticeProb.Site 2)) ∧
        ∀ x ∈ F, ExClosed b (planeSite x)

/-- A fixed set of sites is examined and found closed with probability at most `η` to the number
of its sites (about 120 lines: induction on the time horizon, conditioning on the first
answers). -/
def PercAnimalStmt : Prop :=
  PercOnceStmt → ∀ (η : ℝ) (μ : Measure (ℕ → Bool)), IsProbabilityMeasure μ → 0 ≤ η →
    (∀ (n : ℕ) (past : Fin n → Bool),
      (1 - η) * μ.real {b | ∀ i : Fin n, b i = past i}
        ≤ μ.real {b | (∀ i : Fin n, b i = past i) ∧ b n = true}) →
    ∀ F : Finset (ℤ × ℤ), μ.real {b | ∀ x ∈ F, ExClosed b x} ≤ η ^ F.card

end ArwHighDim.Seeded
