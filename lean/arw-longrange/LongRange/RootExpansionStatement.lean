/-
The expansion of the critical density of the truncated-history branching process in powers of the
tail exponent: the statement.
-/
import LongRange.Statements

open ArwMonotonicity

namespace ArwLongrange

/-- Let `r_h(α) = rCrit d lam α h` be the infimum of the densities `r` at which the expected number of
vertices of the branching process with lookback depth `h` is infinite, let `s = lam / (1 + lam)`, let
`P = stepP α` be the step law and `ε = eps d α` its normalizing constant. In every dimension, for
every sleep rate and every depth `h ≥ 1`:

1. `r_h(α)` has an expansion in powers of `α` to every order;
2. `r_h(α) = s + O(ε)`;
3. if `h ≥ 4`, then `r_h(α) = s + s (1 - s) P^{*2}(0) + O(ε^3)`, where
   `P^{*2}(0) = ∑ x, P x * P (-x)` is the probability that two steps return.

The statement is about the branching process only, not about the survival threshold `rhoStar`. -/
def RCritExpansionStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h →
    (∃ c : ℕ → ℝ, ∀ q : ℕ, 1 ≤ q → ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h - ∑ k ∈ Finset.range q, c k * α ^ k| ≤ C * α ^ q) ∧
    (∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h - sOf lam| ≤ C * eps d α) ∧
    (4 ≤ h → ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h -
          (sOf lam + sOf lam * (1 - sOf lam) * ∑' x : Site d, stepP α x * stepP α (-x))|
        ≤ C * eps d α ^ 3)

end ArwLongrange
