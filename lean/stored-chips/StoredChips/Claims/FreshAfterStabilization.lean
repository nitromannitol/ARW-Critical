import StoredChips.Defs

/-!
After stabilization the unread letters and heights are fresh. `restDirs` and `restHeights` are in
`Defs.lean`: they start at the terminal state of the source `t`, the height with the present one, the
letters with the next one.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity
open ArwStacks (Relabels relabel)
open StoredChips (Rule State Heights run ends IsStationary)

namespace HeightStacks

/-- Given the first event, the terminal heights have the law `stat`, and given that they are
`x` the unread letters are fresh and the unread heights are the chains of the rule from `x`, all
independent. -/
def P4b : Prop :=
  ∀ (R : Rule) (V : Type) [Fintype V] [DecidableEq V] (A : V → Type) [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] (net : Net V A),
    net.Transient → ∀ (t : V → ℤ) (x : V → Fin (R.B + 1)) (D : Set (∀ i, ℕ → A i))
      (H : Set (V → ℕ → Fin (R.B + 1))), MeasurableSet D → MeasurableSet H →
      net.lawF (nuK R V)
          {ω | net.eta ω t = x ∧ net.restDirs ω t ∈ D ∧ net.restHeights ω t ∈ H}
        = net.stat (nuK R V) {x} * (dirStack net D * heightStack R x H)

end HeightStacks
