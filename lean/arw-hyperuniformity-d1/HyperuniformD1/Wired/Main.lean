import HyperuniformD1.Wired.Combination
import HyperuniformD1.Paths.RatPaths

/-!
The limit with wired ends: Theorems 1.1 and 1.2, and the statement `Fluctuations`, without
hypotheses.
-/

open Filter MeasureTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology

namespace ArwHyper.Wired

theorem wired_closed : LimitTheorem ∧ FirstBound ∧ CritTwoAll ∧ FluctTheorem :=
  wired_open Paths.RatPathsPiece_holds

/--
`Fluctuations`, centred at the critical density, from Theorem 1.1, which is centred at the density
of the limit.
-/
theorem fluctuations_of_fluctTheorem (hU : UniqueStmt) (h : FluctTheorem) : Fluctuations := by
  intro lam hlam
  obtain ⟨β, c, C, h0, h1, hc, hC, h⟩ := h lam hlam
  obtain ⟨μ, hμ⟩ := exists_isWiredLimit (d := 1) le_rfl hlam
  have key := fun (ν : Measure (Site 1 → Bool)) (hν : IsWiredLimit 1 lam ν) => by
    have h2 := h ν hν
    rw [dens_eq hU hlam hν] at h2
    exact h2
  exact ⟨β, c, C, h0, h1, hc, hC,
    ⟨fun V x n hn hx => ((key μ hμ).1 V x n hn hx).1, fun ν hν x n hn => ((key ν hν).2 x n hn).1⟩,
    fun V x n hn hx => ((key μ hμ).1 V x n hn hx).2, fun ν hν x n hn => ((key ν hν).2 x n hn).2⟩

/--
Exponential tails of the number of particles in an interval at a scale below the square root of its
length, and the bound on the variance, without hypotheses.
-/
theorem fluctuations_closed : Fluctuations :=
  fluctuations_of_fluctTheorem UniqueStmt_holds wired_closed.2.2.2

end ArwHyper.Wired
