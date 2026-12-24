import StoredChips.Defs

/-!
Reading the stacks has the law of the stabilization. `fwd` is in `Defs.lean`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity
open ArwStacks (Relabels relabel)
open StoredChips (Rule State Heights run ends IsStationary)

namespace HeightStacks

/-- The state after `t` steps, read from fresh letters and from the forward
chains of the rule, has the law of `StoredChips.run`. -/
def P5aRun : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (V : Finset (Site d)) (t : ℕ) (s y : State R V),
    ((dirStack (gridNet d V)).prod (heightStack R s.1)) {p | fwd t s p.1 p.2 = y} = run t s y

/-- On the stacks, one particle more at `i` is the stabilization of the
terminal heights with one waiting particle at `i`, read from the unread letters and heights. It ends
after finitely many steps. -/
def P5aSplit : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (V : Finset (Site d)),
    ∀ᵐ ω ∂(gridNet d V).lawF (nuK R V), ∀ (t : V → ℤ) (i : V), ∃ k : ℕ,
      fwd k (((gridNet d V).eta ω t, Pi.single i 1) : State R V)
          ((gridNet d V).restDirs ω t) ((gridNet d V).restHeights ω t)
        = ((gridNet d V).eta ω (t + Pi.single i 1), 0)

/-- The two statements together. -/
def P5a : Prop := P5aRun ∧ P5aSplit

end HeightStacks
