/-
The terminal occupation has the same law for every source: it is read off the bits at time zero after
the shift by the least solution, and the shift bijection gives the law of the shifted environment.
-/
import ArwStacks.Sampler
import ArwStacks.PopCompare

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A) (ν : Measure (Bits V))

omit [∀ (i : V), MeasurableSingletonClass (A i)] in
theorem TerminalLawSourceFree_holds (hbij : ShiftBijection net ν) (hmeas : AllMeasurable net) :
    TerminalLawSourceFree net ν := by
  intro hstat htr t
  have hz : ∀ s, Measurable fun ω => net.zsol ω s := hmeas.2.2.1
  have hbits : ∀ i : V, Measurable fun p : ℤ × Env A => p.2.2 i p.1 := fun i =>
    measurable_from_prod_countable_right fun n =>
      (measurable_pi_apply n).comp ((measurable_pi_apply i).comp measurable_snd)
  have hdirs : ∀ i : V, Measurable fun p : ℤ × Env A => p.2.1 i p.1 := fun i =>
    measurable_from_prod_countable_right fun n =>
      (measurable_pi_apply n).comp ((measurable_pi_apply i).comp measurable_fst)
  have hPhi : ∀ s, Measurable (net.Phi s) := by
    intro s
    have hzi : ∀ i, Measurable fun ω => net.zsol ω s i := fun i =>
      (measurable_pi_apply i).comp (hz s)
    have hyi : ∀ i, Measurable fun ω => net.ysol ω s i := by
      intro i
      have hb : Measurable fun ω : Env A => ω.2 i (net.zsol ω s i) :=
        (hbits i).comp ((hzi i).prodMk measurable_id)
      have hbit : Measurable fun ω : Env A => if ω.2 i (net.zsol ω s i) then (1 : ℤ) else 0 :=
        (measurable_of_countable fun c : Bool => if c then (1 : ℤ) else 0).comp hb
      exact (hzi i).sub hbit
    refine Measurable.prodMk ?_ ?_
    · refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
      exact (hdirs i).comp (((hyi i).add_const k).prodMk measurable_id)
    · refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
      exact (hbits i).comp (((hzi i).add_const k).prodMk measurable_id)
  have h0 : Measurable fun (ω : Env A) (i : V) => ω.2 i 0 :=
    Measurable.of_eval fun i =>
      (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply i).comp measurable_snd)
  have key : ∀ s, Measure.map (fun ω => net.eta ω s) (net.lawF ν)
      = Measure.map (fun (ω : Env A) (i : V) => ω.2 i 0) (net.lawG ν) := by
    intro s
    rw [← hbij hstat htr s, Measure.map_map h0 (hPhi s)]
    congr 1
    funext ω i
    show ω.2 i (net.zsol ω s i) = ω.2 i (net.zsol ω s i + 0)
    rw [add_zero]
  unfold Net.stat
  rw [key t, key 1]

end ArwStacks
