/-
Activated random walk in dimension one: the map of the union of two adjacent intervals is the
joined map of the two portions.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Maps.All

open MeasureTheory

namespace ArwHyper.Maps

theorem A4_holds : A4 := by
  intro data cut Ω _ P _ F G fam x w y hxw hwy
  have hxy : x < y := hxw.trans hwy
  have hrat : ∀ᵐ ω ∂P, ∀ p : ℚ × ℚ,
      glue (dataOf F G x w ω) (dataOf F G w y ω) p = dataOf F G x y ω p := by
    refine ae_all_iff.2 fun p => ?_
    filter_upwards [(data Ω P F G fam x w hxw).2, (data Ω P F G fam w y hwy).2,
      cut Ω P F G fam x w y hxw hwy p.1 p.2, fam.cutAt x w y hxw hwy p.1 p.2]
      with ω h1 h2 hglb hcut
    obtain ⟨r, hr, -, hF, hG⟩ := hcut
    have e : cutPos (dataOf F G x w ω) (dataOf F G w y ω) p.1 p.2 = r := hglb.unique hr
    simp only [glue, e, h1, h2]
    exact Prod.ext hF.symm hG.symm
  filter_upwards [hrat] with ω h
  exact funext h

end ArwHyper.Maps
