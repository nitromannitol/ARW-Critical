/-
Uniqueness for the equation with a measure as source, at every point.
-/
import D4.Pieces.Heat

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology

namespace D4

/-- Two solutions with the same data agree. -/
theorem H04_unique_holds (h03 : H03_comparison) (h01 : H01_finitePoints) : H04_unique := by
  intro μ hμ g hg v v' hv hv'
  have hmono : ∀ y w, 0 ≤ w → g y (w + 0) ≤ g y w := fun y w _ => by rw [add_zero]
  have hae : ∀ r : ℝ, ∀ᵐ y ∂μ, v r y = v' r y := by
    intro r
    filter_upwards [(h01 μ hμ).2] with y hy
    have h1 := h03 μ μ hμ hμ le_rfl g g hg hg 0 le_rfl hmono r v v'
      ((solves_iff_upTo _ _ _).1 hv r) ((solves_iff_upTo _ _ _).1 hv' r) r le_rfl y hy
    have h2 := h03 μ μ hμ hμ le_rfl g g hg hg 0 le_rfl hmono r v' v
      ((solves_iff_upTo _ _ _).1 hv' r) ((solves_iff_upTo _ _ _).1 hv r) r le_rfl y hy
    rw [ENNReal.ofReal_zero, add_zero] at h1 h2
    exact le_antisymm h1 h2
  funext t x
  rw [hv.2 t x, hv'.2 t x]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  refine lintegral_congr_ae ?_
  filter_upwards [hae r] with y hy
  rw [hy]

end D4
