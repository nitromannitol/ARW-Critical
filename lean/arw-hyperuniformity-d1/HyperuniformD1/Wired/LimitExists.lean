import HyperuniformD1.Wired.Uniqueness

/-!
The limit theorem in every dimension, from the limit along all finite sets: an exhausting sequence
tends to `atTop` among the finite sets, and the cylinder sets determine the measure.
-/

open Filter MeasureTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology

namespace ArwHyper.Wired

/-- An exhausting sequence eventually contains every finite set. -/
theorem LimitStmt_tendsto {d : ℕ} {V : ℕ → Finset (Site d)} (hV : Exhausts V) :
    Tendsto V atTop atTop := by
  refine tendsto_atTop.2 fun W => ?_
  have h : ∀ᶠ k in atTop, ∀ x ∈ W, x ∈ V k := (eventually_all_finset W).2 fun x _ => hV x
  exact h.mono fun _ hk => hk

theorem LimitStmt_holds : LimitStmt := by
  intro hW d hd lam hlam
  obtain ⟨μ, hμ, htr, hlim⟩ := hW d hd lam hlam
  have halong : ∀ V : ℕ → Finset (Site d), Exhausts V → LocalLimitAlong d lam V μ :=
    fun V hV W σ => (hlim W σ).comp (LimitStmt_tendsto hV)
  refine ⟨μ, hμ, htr, ⟨hμ, htr, fun W σ => hlim W σ⟩, halong, fun ν hν V hV h => ?_⟩
  exact UniqueStmt_ext fun W σ => tendsto_nhds_unique (h W σ) (halong V hV W σ)

end ArwHyper.Wired
