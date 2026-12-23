import ArwHockeyAudit.Vocabulary.Hockey

/-!
# The hockey stick on wired boxes (statements over Mathlib only)

The statements have no hypothesis besides `1 ≤ d` and `0 < lam`. Here `rhoC` is the supremum of the Poisson means for
which the number of instructions used at the origin of the boxes is tight. That this is the fixation threshold of the
system in continuous time is not formalized. The laws are absorption laws of the jump chain. No person has read the
argument.

The six results, stated with every definition that they use. This file imports only Mathlib through the three files of
`Vocabulary/`. Each proof is the one intentional `sorry` of the challenge; `Solution.lean` proves the same theorems
from the library, and the comparator checks that the statements and the definitions they depend on are identical.
Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity ProbabilityTheory ArwHockey
open scoped Topology NNReal

namespace ArwHockeyAudit

/-- The laws used below are probability laws, and the path law has the laws of `chain` as its
marginals. This says that the sums in the statements are probabilities and expectations. -/
theorem chainProb :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ V : Finset (Site d), V.Nonempty →
    (∀ k : ℕ, (∀ y, 0 ≤ chain d lam V k y) ∧ ∑ y, chain d lam V k y = 1) ∧
    ∀ K : ℕ, (∀ γ, 0 ≤ pathLaw d lam V K γ) ∧ (∑ γ, pathLaw d lam V K γ = 1) ∧
      ∀ (k : Fin (K + 1)) (y : V → Bool),
        (∑ γ ∈ Finset.univ.filter (fun γ : Fin (K + 1) → (V → Bool) => γ k = y),
          pathLaw d lam V K γ) = chain d lam V k y := by
  sorry

/-- Proposition `prop:bound` (lines 153-158): for every finite set, every site of it and every
number of active particles at each site, the probability that the site is occupied after
stabilization is at most the threshold. -/
theorem oneSiteBound :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (U : Finset (Site d)) (z : U) (h : U → ℕ),
    (∑ y ∈ Finset.univ.filter (fun y : U → Bool => y z = true), law (grid d lam U) h y)
      ≤ (rhoC d lam : ℝ) := by
  sorry

/-- Theorem `th:main`, equation `eq:uniform` (lines 73-75):
`sup_k E |Y_k / n - min (k / n, zeta_c)| → 0`. Written with `ε`, so that no supremum of a real
family enters. -/
theorem hockeyMean :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ k : ℕ,
    ∑ y, chain d lam (vbox d L) k y * |frac y - curve d lam ((k : ℝ) / (L : ℝ) ^ d)| ≤ ε := by
  sorry

/-- Theorem `th:main`, equation `eq:hockey` (lines 63-71): for every `t ≥ 0`,
`Y_{⌊t n⌋} / n → min (t, zeta_c)` in probability. -/
theorem hockeyProb :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun L : ℕ =>
      ∑ y ∈ Finset.univ.filter (fun y : vbox d L → Bool => ε < |frac y - curve d lam t|),
        chain d lam (vbox d L) ⌊t * (L : ℝ) ^ d⌋₊ y) atTop (𝓝 0) := by
  sorry

open Classical in
/-- Theorem `th:main`, last assertion (lines 76-78): the convergence holds in probability in the
uniform norm on every bounded time interval `[0, T]`. The index `⌊t n⌋` of a time `t ≤ T` is at
most `⌊T n⌋`, so a trajectory of that length contains it. -/
theorem hockeyPath :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun L : ℕ =>
      ∑ γ ∈ Finset.univ.filter
          (fun γ : Fin (⌊T * (L : ℝ) ^ d⌋₊ + 1) → (vbox d L → Bool) =>
            ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ ∃ j : Fin (⌊T * (L : ℝ) ^ d⌋₊ + 1),
              (j : ℕ) = ⌊t * (L : ℝ) ^ d⌋₊ ∧ ε < |frac (γ j) - curve d lam t|),
        pathLaw d lam (vbox d L) ⌊T * (L : ℝ) ^ d⌋₊ γ) atTop (𝓝 0) := by
  sorry

/-- Lines 215-218, the Poisson formulation: stabilizing independent Poisson(`t`) numbers of active
particles on `V_L`, the retained density converges to `min (t, zeta_c)` in mean. -/
theorem hockeyPoisson :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ t : ℝ≥0,
    Tendsto (fun L : ℕ => ∑ y, mu d lam (vbox d L) t y * |frac y - curve d lam t|) atTop (𝓝 0) := by
  sorry

end ArwHockeyAudit
