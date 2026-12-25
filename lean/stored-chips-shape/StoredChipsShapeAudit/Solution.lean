import StoredChipsShape.Main

/-!
The statement of `Challenge.lean`, proved by the library.
-/

set_option autoImplicit false

open StoredChips StoredChips.Shape

namespace StoredChipsShapeAudit

/-- **The shape theorem.** For every rule with bounded storage and every `d ≥ 1`. -/
theorem shape :
    ShapeTheorem := by
  exact StoredChips.shape_theorem

end StoredChipsShapeAudit
