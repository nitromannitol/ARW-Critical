import StoredChips.Defs

/-!
The two-sided stationary chain of a rule exists and is invariant under shifts.
-/

open MeasureTheory

namespace HeightStacks

open StoredChips (Rule)

/-- The two-sided stationary chain exists, its law is invariant under shifts, and
independent copies of one such law at the sites are invariant under a shift of every site by its own
amount. -/
def P3a1 : Prop :=
  (∀ R : Rule, (∃ mu, IsSiteLaw R mu (siteLaw R)) ∧ SiteStationary (siteLaw R)) ∧
  ∀ (Ht : Type) [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
    [MeasurableSingletonClass Ht] (κ : Measure (Seq Ht)), SiteStationary κ →
    ∀ (V : Type) [Fintype V] [DecidableEq V], Stationary (prodLaw κ V)

end HeightStacks
