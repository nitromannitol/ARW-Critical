/-
Least supersolutions are monotone in the source.
-/
import ArwStacks.PopCompare

open scoped Classical

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
theorem LeastMonotone_holds : LeastMonotone net := by
  intro ω t t' z z' htt
  refine ⟨fun hz hz' => ?_, fun hz hz' => ?_, fun hz hz' => ?_⟩
  · have h : z ≤ z' := hz.2 fun j => (add_le_add (htt j) le_rfl).trans (hz'.1 j)
    exact ⟨h, Compare.dep_mono ω.2 h⟩
  · exact hz.2 fun j => (add_le_add (htt j) le_rfl).trans (hz'.1 j)
  · exact hz.2 (htt.trans hz'.1)

end ArwStacks
