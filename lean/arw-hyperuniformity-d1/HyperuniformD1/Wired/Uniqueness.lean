import HyperuniformD1.Wired.Statements
import ArwMonotonicity.WiredLimit

/-!
Uniqueness of the infinite-volume limit of the wired laws: two limits give every cylinder set the
same probability, and the cylinder sets determine the measure.
-/

open Filter MeasureTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology

namespace ArwHyper.Wired

/-- Two probability measures on `{0,1}^{ℤ^d}` that agree on every cylinder set are equal. -/
theorem UniqueStmt_ext {d : ℕ} {μ ν : Measure (Site d → Bool)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ (W : Finset (Site d)) (σ : W → Bool),
      μ.real {ω | ∀ w : W, ω w = σ w} = ν.real {ω | ∀ w : W, ω w = σ w}) : μ = ν := by
  refine ext_of_allOn (fun T => ?_) (by rw [measure_univ, measure_univ])
  have e : allOn T = {ω : Site d → Bool | ∀ w : T, ω w = (fun _ => true) w} := by
    ext ω
    simp [allOn]
  rw [e, ← measureReal_eq_measureReal_iff]
  exact h T _

theorem UniqueStmt_holds : UniqueStmt := by
  intro d lam μ ν hμ hν
  have := hμ.1
  have := hν.1
  exact UniqueStmt_ext fun W σ => tendsto_nhds_unique (hμ.2.2 W σ) (hν.2.2 W σ)

end ArwHyper.Wired
