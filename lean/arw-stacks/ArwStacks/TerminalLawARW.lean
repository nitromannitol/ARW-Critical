/-
The terminal law of activated random walk on the stacks is the one of the finite chain: the law does
not depend on the source, and for source one this is `ChainFromOnes`.
-/
import ArwStacks.Statements
import ArwStacks.BitLawsStationary
import ArwStacks.CountCocycle
import ArwStacks.ShiftsPreserve
import ArwStacks.AllMeasurable
import ArwStacks.ShiftBijection
import ArwStacks.TerminalLawSourceFree
import ArwStacks.ChainFromOnes

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

theorem TerminalLawARW_of_chain (net : Net V A) (hchain : ChainFromOnes net) :
    TerminalLawARW net := by
  intro N hN hP t x
  have htr : net.Transient := by
    unfold Net.Transient
    rw [hP]
    exact hN.transient
  set ν : Measure (Bits V) := iidBits fun i => N.lam i / (1 + N.lam i) with hν
  have hstat : Stationary ν := (BitLawsStationary_holds V).1 _
  have hmeas : AllMeasurable net := AllMeasurable_holds (net := net)
  have hfree : TerminalLawSourceFree net ν :=
    TerminalLawSourceFree_holds net ν
      (ShiftBijection_holds CountCocycle_holds (ShiftsPreserve_holds (net := net) (ν := ν)) hmeas)
      hmeas
  have heta : ∀ s : V → ℤ, Measurable fun ω => net.eta ω s := by
    intro s
    refine Measurable.of_eval fun i => ?_
    have hb : Measurable fun p : ℤ × Env A => p.2.2 i p.1 :=
      measurable_from_prod_countable_right fun n =>
        (measurable_pi_apply n).comp ((measurable_pi_apply i).comp measurable_snd)
    exact hb.comp (((measurable_pi_apply i).comp (hmeas.2.2.1 s)).prodMk measurable_id)
  have key : ∀ s : V → ℤ,
      net.lawF ν {ω | net.eta ω s = x} = net.stat ν {x} := by
    intro s
    rw [← hfree hstat htr s, Measure.map_apply (heta s) (measurableSet_singleton x)]
    rfl
  rw [key t, ← key 1]
  exact hchain N hN hP x

theorem TerminalLawARW_holds (net : Net V A) : TerminalLawARW net :=
  TerminalLawARW_of_chain net (ChainFromOnes_holds net)

end ArwStacks
