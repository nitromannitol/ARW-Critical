import HighDimSeeded.UpperReturns

/-!
The local statement behind `SameRetGoal` (l.263).  From a state which holds one active particle at
`v` and no other, the probability over unused stacks that the release comes back through a
neighbour `i` and one further site `y`, but through no neighbour alone, is
`u p^4 τ^4 (u² + b_i)(u + b_y)` summed over the paths, up to `O(τ^3)` uniformly in the state.
Here `b_x` says that there is a sleeper at `x` and `τ = 1/(2d)`.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded

def SameRetCore : Prop :=
  ∃ C : ℝ, ∀ (d : ℕ) (lam p : ℝ), 0 < d → 0 < lam → p ∈ Set.Icc (0 : ℝ) (1 / 8) →
    ∀ (v : Site d) (η : Site d → Option ℕ), HeldState v η →
      |(stackLaw d lam p).real {ξ | (∃ e f : Fin d × Bool, nbr (nbr v e) f ≠ v ∧
              RetFrom η ξ v {nbr v e, nbr (nbr v e) f}) ∧
            ¬∃ e : Fin d × Bool, RetFrom η ξ v {nbr v e}}
          - uOf lam * p ^ 4 * tauOf d ^ 4 * ∑ e : Fin d × Bool, ∑ f : Fin d × Bool,
              (if nbr (nbr v e) f = v then 0 else
                (uOf lam ^ 2 + ((occW η (nbr v e)).toNat : ℝ))
                  * (uOf lam + ((occW η (nbr (nbr v e) f)).toNat : ℝ)))|
        ≤ C * tauOf d ^ 3

end ArwHighDim.Seeded
