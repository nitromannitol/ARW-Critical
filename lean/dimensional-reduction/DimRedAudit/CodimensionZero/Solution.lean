module

public import Mathlib
public import DimRed.Later.Closed
public import DimRed.MainTheorems
public import DimRedAudit.CodimensionZero.SolutionBasic
public import DimRedAudit.Support.CodimensionZeroBridge

@[expose] public section

/-!
# Solution: CodimensionZero

`DimRedAudit/CodimensionZero/Challenge.lean` imports only Mathlib and states the theorems with one
intentional `sorry` each. This solution imports the repository and the copy of the challenge's
vocabulary, and proves the same statements from the theorems of `DimRed/Later/` through the bridges
in `DimRedAudit/Support/CodimensionZeroBridge.lean`.
-/

namespace DimRed.StatementAudit.CodimensionZero

/-- The terminal odometer of the uniform sandpile `s_0 ≡ 2d` is finite at every site, so the value
which `sandpInfUnif` reads through `toNat` is the true one. -/
theorem terminal_odometer_finite (d N : ℕ) (hd : 1 ≤ d) (y : Site d) :
    odoInfUnif d N y ≠ ⊤ := by
  rw [Bridge.odoInfUnif_eq]
  exact DimRed.terminal_odometer_finite d N hd y

/-- The constant depends on the dimension only, the threshold on both.
The two `odoInfUnif` identities are equalities in `ℕ∞` with a natural number, so they also
say that the terminal odometer is finite there. `sandpInfUnif` reads the odometer through
`toNat`; finiteness at all sites is `terminal_odometer_finite`, above. -/
theorem codim_zero_terminal :
    ∀ n : ℕ, 1 ≤ n → ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ x : Site (n + 1), Region n N c x → ∀ j : Fin (n + 1), j ≠ 0 →
        odoInfUnif (n + 1) N x = ((tri (sideHalf N) - tri (x 0 - 1)).toNat : ℕ∞) ∧
        odoInfUnif n N (fun i => x (j.succAbove i))
          = ((tri (sideHalf N) - tri (x 0 - 1)).toNat : ℕ∞) ∧
        sandpInfUnif (n + 1) N x = 2 + sandpInfUnif n N (fun i => x (j.succAbove i)) ∧
        sandpInfUnif (n + 1) N x = 2 * ((n + 1 : ℕ) : ℤ) - 1 := by
  rw [Bridge.odoInfUnif_eq, Bridge.sandpInfUnif_eq]
  exact DimRed.Later.codimZeroTerminal_closed

/-- The same at all faces by symmetry: at every image `y` of such an `x` under a symmetry of the
cube. Coordinate `k` of `y` comes from coordinate `π k` of `x`, so the deleted direction is
transverse to the face when `π k ≠ 0`. The identity symmetry gives `CodimZeroTerminal`. -/
theorem codim_zero_all_faces :
    ∀ n : ℕ, 1 ≤ n → ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ x : Site (n + 1), Region n N c x →
      ∀ (π : Equiv.Perm (Fin (n + 1))) (ε : Fin (n + 1) → Bool) (k : Fin (n + 1)), π k ≠ 0 →
        let y := cubeSym (n + 1) N π ε x
        odoInfUnif (n + 1) N y = ((tri (sideHalf N) - tri (x 0 - 1)).toNat : ℕ∞) ∧
        odoInfUnif n N (fun i => y (k.succAbove i))
          = ((tri (sideHalf N) - tri (x 0 - 1)).toNat : ℕ∞) ∧
        sandpInfUnif (n + 1) N y = 2 + sandpInfUnif n N (fun i => y (k.succAbove i)) ∧
        sandpInfUnif (n + 1) N y = 2 * ((n + 1 : ℕ) : ℤ) - 1 := by
  rw [Bridge.odoInfUnif_eq, Bridge.sandpInfUnif_eq]
  exact DimRed.Later.codimZeroAllFaces_closed

/-- The region has order `N^d` sites, so the identities hold on a set of codimension zero. It is
said for every `c > 0`. The region is finite, so `ncard` counts it. -/
theorem region_large :
    ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      c' * (N : ℝ) ^ (n + 1) ≤ (({x : Site (n + 1) | Region n N c x}).ncard : ℝ) := by
  exact DimRed.Later.regionLarge_closed

/-- Let `d ≥ 2` and let `s ≤ r` be the two smallest distances to the exterior, counted with
repetition. If `r = M`, the odometer at `x` equals the one-dimensional one at distance `s` at
every round. Otherwise the first round at which they differ is `r² + r − s + 2`; they can agree
again later. Here `a`, `b` are axes carrying `s` and `r`; that there are two different axes
forces `d ≥ 2`. No largeness of `N` is asked. -/
theorem first_deviation :
    ∀ (d N : ℕ) (x : Site d), Folded N x → ∀ a b : Fin d, a ≠ b → extDist N x a ≤ extDist N x b →
      (∀ k : Fin d, k ≠ a → extDist N x b ≤ extDist N x k) →
      (extDist N x b = (sideHalf N : ℤ) →
        ∀ t : ℕ, odoUnif d N t x = lineOdo N t (extDist N x a)) ∧
      (extDist N x b ≠ (sideHalf N : ℤ) →
        let tstar : ℕ := (extDist N x b ^ 2 + extDist N x b - extDist N x a + 2).toNat
        (∀ t : ℕ, t < tstar → odoUnif d N t x = lineOdo N t (extDist N x a)) ∧
        odoUnif d N tstar x ≠ lineOdo N tstar (extDist N x a)) := by
  rw [Bridge.odoUnif_eq, Bridge.lineOdo_eq]
  exact DimRed.Later.firstDeviation_closed

/-- On the region, up to time `⌊M²/2⌋`, for every `c < 1/10`. `sandpUnif d N t` is the height after
round `t`. -/
theorem dynamic_region :
    ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, 0 < c → c < 1 / 10 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ x : Site (n + 1), Region n N c x → ∀ j : Fin (n + 1), j ≠ 0 →
      ∀ t : ℕ, t ≤ sideHalf N ^ 2 / 2 →
        odoUnif (n + 1) N t x = odoUnif n N t (fun i => x (j.succAbove i)) ∧
        odoUnif (n + 1) N t x = lineOdo N t (extDist N x 0) ∧
        sandpUnif (n + 1) N t x = 2 + sandpUnif n N t (fun i => x (j.succAbove i)) ∧
        sandpUnif (n + 1) N t x = 2 * (n : ℤ) + sandpUnif 1 N t (fun _ => x 0) := by
  rw [Bridge.odoUnif_eq, Bridge.sandpUnif_eq, Bridge.lineOdo_eq]
  exact DimRed.Later.dynamicRegion_closed

/-- In the square, the odometer at a folded site `x` equals the one-dimensional odometer after
deleting coordinate `j` at every round if and only if `x_j = 1`. This compares odometers only,
not heights. So no full-dimensional region is reduced at every time. -/
theorem square_only_central :
    ∀ (N : ℕ) (x : Site 2), Folded N x → ∀ j : Fin 2,
      (∀ t : ℕ, odoUnif 2 N t x = odoUnif 1 N t (fun i => x (j.succAbove i))) ↔ x j = 1 := by
  rw [Bridge.odoUnif_eq]
  exact DimRed.Later.squareOnlyCentral_closed

end DimRed.StatementAudit.CodimensionZero
