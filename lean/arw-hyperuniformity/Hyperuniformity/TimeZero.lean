/-
The bits at index zero have the terminal law: the shift by the least solution of the equation with
source one carries the forward law to the law of the system, and the bits at index zero of the
shifted environment are exactly the terminal occupation.
-/
import Hyperuniformity.PenaltySteps

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology ENNReal NNReal Classical

namespace ArwLower

/-- The bits at index zero of an environment drawn from the law of the system have the terminal
law of the network. -/
theorem PieceTimeZero_holds : PieceTimeZero := by
  intro sh S
  obtain ⟨hmeas, -, -, -, -, -, -, -, -, hbij, -, -, -, -, -, -, -, hbl, -, -⟩ :=
    sh.1 S (iidBits S.s)
  have hz : ∀ s, Measurable fun ω => S.net.zsol ω s := hmeas.2.2.1
  have hbits : ∀ i : S.V, Measurable fun p : ℤ × Env S.A => p.2.2 i p.1 := fun i =>
    measurable_from_prod_countable_right fun n =>
      (measurable_pi_apply n).comp ((measurable_pi_apply i).comp measurable_snd)
  have hdirs : ∀ i : S.V, Measurable fun p : ℤ × Env S.A => p.2.1 i p.1 := fun i =>
    measurable_from_prod_countable_right fun n =>
      (measurable_pi_apply n).comp ((measurable_pi_apply i).comp measurable_fst)
  -- The shift by the least solution is measurable.
  have hPhi : ∀ s, Measurable (S.net.Phi s) := by
    intro s
    have hzi : ∀ i, Measurable fun ω => S.net.zsol ω s i := fun i =>
      (measurable_pi_apply i).comp (hz s)
    have hyi : ∀ i, Measurable fun ω => S.net.ysol ω s i := by
      intro i
      have hb : Measurable fun ω : Env S.A => ω.2 i (S.net.zsol ω s i) :=
        (hbits i).comp ((hzi i).prodMk measurable_id)
      have hbit : Measurable fun ω : Env S.A =>
          if ω.2 i (S.net.zsol ω s i) then (1 : ℤ) else 0 :=
        (measurable_of_countable fun c : Bool => if c then (1 : ℤ) else 0).comp hb
      exact (hzi i).sub hbit
    refine Measurable.prodMk ?_ ?_
    · refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
      exact (hdirs i).comp (((hyi i).add_const k).prodMk measurable_id)
    · refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
      exact (hbits i).comp (((hzi i).add_const k).prodMk measurable_id)
  have h0 : Measurable (bits0 : Env S.A → S.V → Bool) :=
    Measurable.of_eval fun i =>
      (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply i).comp measurable_snd)
  have hlaw : S.law = Measure.map (S.net.Phi 1) (S.net.lawF (iidBits S.s)) :=
    (hbij (hbl.1 S.s) S.transient 1).symm
  rw [hlaw, Measure.map_map h0 (hPhi 1)]
  unfold Net.stat
  congr 1
  funext ω i
  show ω.2 i (S.net.zsol ω 1 i + 0) = ω.2 i (S.net.zsol ω 1 i)
  rw [add_zero]

end ArwLower
