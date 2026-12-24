import Localization.Main

/-!
The statement of `Challenge.lean`, proved by the library.
-/

open MeasureTheory
open scoped NNReal
open ArwMonotonicity ArwDensity ArwLocalization

namespace ArwLocalizationAudit

/-- Subcritical activated random walk on `ℤ^d`, `d ≥ 2`, with sleep rate `lam > 0`, started from independent Poisson
numbers of particles of mean `p`, where `0 < p < rhoC d lam`; `u(x)` is the number of jumps from `x` when `ℤ^d` is
stabilized. There is an exponent `β > 0`, depending only on `d`, such that `u(x)` is almost surely finite and square
integrable; it is within `C exp (-c R^β)` in `L²` of the number computed in the box of radius `R` about `x`; the series
of the covariances of `u` converges absolutely to a positive number `σ²`, which is also the limit of the variance of
the sum of `u` over the box of radius `R` divided by the volume of the box; and the centred sum divided by the square
root of the volume converges in law to the centred Gaussian of variance `σ²`. The constants `C` and `c > 0` may depend
on `d`, `lam` and `p`. -/
theorem localization_arw :
  ∀ d : ℕ, 2 ≤ d → ∃ β : ℝ, 0 < β ∧
    ∀ (lam : ℝ), 0 < lam → ∀ p : ℝ≥0, 0 < p → p < rhoC d lam → Conclusions d lam p β := by
  exact ArwLocalization.localizationARW_holds

end ArwLocalizationAudit
