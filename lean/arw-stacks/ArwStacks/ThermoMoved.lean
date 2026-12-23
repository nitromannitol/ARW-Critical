/-
The terminal law of a translate: the terminal law of the walk on `V + z` is the terminal law of the
walk on `V`, moved by `z`.
-/
import ArwStacks.ThermoCut
import ArwStacks.BitLawsStationary
import ArwStacks.BNet

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Th

/-- Both laws of the bits are stationary. -/
private lemma stat_bits {V : Type*} [Fintype V] [DecidableEq V] (β : Option ℝ) :
    Stationary (bits β (V := V)) := by
  cases β
  · exact BitLaws.parity
  · exact BitLaws.iid _

/-- The terminal law of a translate: translation carries the walk on `V` and its bits
onto the walk on `V + z` and its bits, hence carries the terminal law. -/
theorem Moved_of : StatRelabel.{0, 0} → GridTranslate → Moved := by
  intro hrel htr d _ β V z
  obtain ⟨e, he, hR, hbits, hpar⟩ := htr d V z
  refine ⟨e, he, ?_⟩
  have hmap : Measure.map (relabel e) (bits β) = bits β := by
    cases β
    exacts [hpar, hbits _]
  show (gridNet d (ArwDensity.shift d z V)).stat (bits β)
    = Measure.map (relabel e) ((gridNet d V).stat (bits β))
  rw [← hrel _ _ _ _ _ _ e _ hR (GridTransient_holds d V) _ (stat_bits β), hmap]

end Th

end ArwStacks
