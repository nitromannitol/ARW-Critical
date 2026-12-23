import Audit.Vocabulary.Ball

/-!
# The ball in rank four (Mathlib-only statement)

A periodic simple undirected graph over `Fin 4 → ℤ` is written out, with the sandpile that starts from `N` chips at one
hub. The odometer is the function reached by legal topplings that leaves a stable configuration; there is exactly one.
The set of toppled vertices, scaled by `N^(-1/4)`, converges in Hausdorff distance to a Euclidean ball of some positive
radius. Nothing is said about the rate or the value of the radius.

This file imports only Mathlib through `Vocabulary/Ball.lean`. The proof is the one intentional `sorry` of the
challenge; `BallSolution.lean` proves the same theorem from the library, and the comparator checks that the statement
and the definitions it depends on are identical. Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option autoImplicit false
open Metric Filter Topology

namespace Audit

open Sphere

open scoped Classical in
theorem ball :
    GraphFacts ∧
    (∀ (N : ℕ) (v : V), chips N 0 v = if v = origin then (N : ℤ) else 0) ∧
    (∀ (N : ℕ) (u : Field) (v w : V), chips N (boost u {v}) w = chips N u w +
      (if Adj v w then 1 else 0) - (if w = v then degree w else 0)) ∧
    (∀ N : ℕ, ∃! u : Field, Pile N u) ∧
    ∃ c : ℝ, 0 < c ∧ Sandwich c ∧
      (∀ u : ℕ → Field, (∀ N, Pile N (u N)) → ∀ o : Kind → Space,
        (∀ N, (place o N '' {v | 0 < u N v}).Finite) ∧
        (∀ᶠ N in atTop, (place o N '' {v | 0 < u N v}).Nonempty) ∧
        Tendsto (fun N => hausdorffDist (place o N '' {v | 0 < u N v}) (closedBall 0 c)) atTop (𝓝 0)) ∧
      (IsPathConnected (closedBall (0 : Space) c)ᶜ ∧ ¬Bornology.IsBounded (closedBall (0 : Space) c)ᶜ) ∧
      closedBall (0 : Space) c = {x | normSq x ≤ c^2} ∧
      frontier (closedBall (0 : Space) c) = {x | normSq x = c^2} ∧
      ContDiff ℝ 2 normSq ∧ AnalyticOnNhd ℝ normSq Set.univ ∧
      ∀ x ∈ frontier (closedBall (0 : Space) c), Function.Surjective (fderiv ℝ normSq x) := by
  sorry

end Audit
