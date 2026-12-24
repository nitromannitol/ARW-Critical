/-
Uniqueness for the equation with a measure as source on a finite horizon.
-/
import D4.Pieces.Heat

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology

namespace D4

/-- The formula up to time `T` determines the values up to time `T`. -/
theorem H08_uniqueUpTo_holds (h03 : H03_comparison) (h01 : H01_finitePoints) :
    H08_uniqueUpTo := by
  intro μ hμ g hg T v v' hv hv' t ht x
  have hv0 : SolvesUpTo T μ g v := (solves_iff_upTo _ _ _).1 hv T
  have hmono : ∀ y w, 0 ≤ w → g y (w + 0) ≤ g y w := fun y w _ => by rw [add_zero]
  have hae : ∀ r ≤ T, ∀ᵐ y ∂μ, v' r y = v r y := by
    intro r hr
    filter_upwards [(h01 μ hμ).2] with y hy
    have h1 := h03 μ μ hμ hμ le_rfl g g hg hg 0 le_rfl hmono T v' v hv' hv0 r hr y hy
    have h2 := h03 μ μ hμ hμ le_rfl g g hg hg 0 le_rfl hmono T v v' hv0 hv' r hr y hy
    rw [ENNReal.ofReal_zero, add_zero] at h1 h2
    exact le_antisymm h1 h2
  rw [hv'.2 t ht x, hv0.2 t ht x]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  refine lintegral_congr_ae ?_
  filter_upwards [hae r (hr.2.le.trans ht)] with y hy
  rw [hy]

end D4
