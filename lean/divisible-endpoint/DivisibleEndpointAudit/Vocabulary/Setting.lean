import DivisibleEndpointAudit.Vocabulary.Scenery

/-
The degree bound, word for word from `RWRS/Setting.lean` of the library
nitromannitol/Divisible-Sandpile-RWRS at commit
e462cafefedccc724eddb3015fde8800b54dc347.
-/

namespace RWRS

variable {V : Type*}

/-- The degree of `G` is bounded by `d`. -/
def BoundedDegree (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ) : Prop :=
  ∀ v : V, G.degree v ≤ d

end RWRS
