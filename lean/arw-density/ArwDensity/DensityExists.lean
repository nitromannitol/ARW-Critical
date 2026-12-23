import ArwDensity.Means
import ArwDensity.Statements
/-
The wired laws have an infinite-volume limit, and the mean densities on cubes converge to its
density. No hypothesis from the literature; the value of the limit is not identified here.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

/-- The library's limit is an infinite-volume limit of the wired laws in the sense used here. -/
lemma exists_isWiredLimit {d : ℕ} {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) :
    ∃ μ : Measure (Site d → Bool), IsWiredLimit d lam μ :=
  wiredLimit d hd lam hlam

theorem density_exists : DensityExists := by
  intro d lam hd hlam
  obtain ⟨μ, hμ⟩ := exists_isWiredLimit (d := d) hd hlam
  have hb := dens_bounds hd hlam μ hμ
  exact ⟨μ, hμ, hb.1, hb.2,
    mean_cube (wired d lam) (family_wired hd hlam) μ hμ hd⟩

end ArwDensity

#print axioms ArwDensity.exists_isWiredLimit
#print axioms ArwDensity.density_exists
