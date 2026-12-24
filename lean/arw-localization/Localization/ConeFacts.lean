/-
`l:cone_alg`(ii) of `localization.tex` (l.480-486): `0 ≤ Q_i μ ≤ μ`, and `M_i` keeps the cone.
-/
import Localization.Pieces
import ArwMonotonicity.ProjTwice
import ArwMonotonicity.Grid

open ArwMonotonicity ArwDensity
open scoped NNReal Classical

namespace ArwLocalization

/-- `0 ≤ Q_i μ ≤ μ`, and `M_i` keeps the cone. -/
theorem ConeFacts_holds : ConeFacts := by
  intro d lam hd hlam V μ hμ i
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  refine ⟨fun g hr hg => ⟨hμ.proj i (Finset.mem_univ i) g hr hg, ?_⟩, ?_⟩
  · exact hμ.mono fun η hs => proj_le_self hN (Finset.mem_univ i) hg hs
  · exact (keepInCone V _ hN _ μ hμ i (Finset.mem_univ i)).1

end ArwLocalization
