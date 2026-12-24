/-
The link between the law `muP` of the final state on a finite network and the runs on the stacks of
`ℤ^d`, for independent Poisson counts whose means depend on the site.

The mass balance (l.524) and `e:before` (l.550, l.556) of `localization.tex` use it; the text
identifies the two without comment.
-/
import Localization.StatementsInner

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped NNReal ENNReal Classical

namespace ArwLocalization

/-- The state on `V` after `V` is stabilized from `ω`: a sleeper where a particle stays, else
empty. -/
noncomputable def finalConf (d : ℕ) (V : Finset (Site d)) (ω : Stacks d) : Conf V :=
  fun v => if finalOcc d V ω v then none else some 0

/-- Almost surely some legal list stabilizes `V`, and `muP` is the law of `finalConf`. -/
def StackLaw : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (V : Finset (Site d)) (q : Site d → ℝ≥0),
    (∀ᵐ ω ∂stackP d lam q,
      ∃ l, Legal d V ω l ∧ ∀ x ∈ V, actives ((runList d ω l).1 x) = 0) ∧
    ∀ g : Conf V → ℝ,
      Integrable (fun ω => g (finalConf d V ω)) (stackP d lam q) ∧
        muP d lam V (fun v => q v) g = ∫ ω, g (finalConf d V ω) ∂stackP d lam q

end ArwLocalization
