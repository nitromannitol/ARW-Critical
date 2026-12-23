/-
Symmetry in final rotors: the second cost estimate, ending in `cost2` of Interfaces.lean from
`halfError` (K2.lean) and two statements. Each has the form `premises → conclusion`.
-/
import FinalRotors.K2
import FinalRotors.M2

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

/-- The cost identity on half-edges summed over `Ω`, with the corrections `°` still in place: at a
vertex the weighted mean of the stack loss, minus the cost among the references, is minus the product of the
two differences from the means. -/
def costSplit : Prop :=
  ∀ c0 Cu Cst : ℝ, 0 < c0 → 0 ≤ Cst → ForLargePeriods c0 Cu fun σ one lam q m T R =>
    ∀ (θ : ℂ) (B : Set Z2) (X : Sys), IsSystem B lam θ X →
    ∀ Ω : Finset Z2, (∀ x ∈ Ω, x ∈ B ∧ ∀ d, x + step d ∈ B) → ∀ s : Scale, (s = .sharp ∨ s = .one) →
      (DsumOf T Cst σ s one lam θ (fun ζ x k ℓ => lossS T R X lam ζ x k ℓ) Ω).toReal
        - (CsumOf T Cst σ s one lam θ (fun ζ x a b => pairS T R ζ x a.1 a.2 b.1 b.2) Ω).toReal
      = -∑ x ∈ Ω, ∑ d : Fin 4,
          (stepVal X.E x d - Etil T Cst σ s one (zetaAt T lam θ x) x d - corr lam q m d)
            * (rfTrue X x d - rftil T R Cst σ s one (zetaAt T lam θ x) x d + corr lam q m d / 2)

/-- `0 ≤` each loss (`stackFacts`, `refFacts`), the
series converge (weights at most `C W^1`, linear growth of the currents by `k1_vertex`), the weights add to
one, so the mean of the products is the product of the means plus half the mean over pairs. -/
def k3_identity : Prop :=
  stackFacts → refFacts → k1_vertex → weightUpper → costSplit

/-- Removing the corrections costs
`(ε / N) (|Ω| + D_1^s(Ω))` (`stackFacts` for `|E - E_a°|`, `w_a ≲ W_a^1` by both weight statements), and
`ε ≤ 2 σ³`; what remains is `-(AB) = -(AZ + YB - YZ) + T` with the three products of the three half error sums. -/
def k3_assembly : Prop :=
  costSplit → halfError → stackFacts → k1_vertex → weightUpper → weightLower → e1_corr → cost2

theorem cost2_of (h1 : k3_identity) (h2 : k3_assembly) (hs : stackFacts) (hr : refFacts) (hk : k1_vertex)
    (hu : weightUpper) (hl : weightLower) (hc : e1_corr) (hh : halfError) : cost2 :=
  h2 (h1 hs hr hk hu) hh hs hk hu hl hc

end FinalRotors
