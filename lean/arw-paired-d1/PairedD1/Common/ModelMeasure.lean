import PairedD1.Common.Model

/-
The bits of a model on any set of sites form a probability measure. The general statement files
need this and `Model.lean` has it only for one row of bits.
-/

open MeasureTheory

namespace ArwHyper

instance Model.all_isProbability (M : Model) (V : Type) : IsProbabilityMeasure (M.all V) := by
  unfold Model.all
  infer_instance

end ArwHyper
