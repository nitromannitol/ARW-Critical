/-
The forward and the backward jumps have the same law. After the addition of `t`, taking `t` back
undoes the jumps just made, and the addition keeps the conditioned law.
-/
import ArwStacks.AllMeasurable
import ArwStacks.CountCocycle
import ArwStacks.ShiftsPreserve

open MeasureTheory ProbabilityTheory

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

private lemma measurable_U' {ν : Measure (Bits V)} (hν : Stationary ν) (t : V → ℤ) :
    Measurable (net.U t) := by
  have hshift : Measurable fun p : ((V → ℤ) × (V → ℤ)) × Env A => shift p.1.1 p.1.2 p.2 :=
    measurable_from_prod_countable_right fun p =>
      ((ShiftsPreserve_holds net ν hν).1 p.1 p.2).measurable
  have hdL : Measurable fun p : (V → ℤ) × Env A => dL p.2.2 p.1 :=
    measurable_from_prod_countable_right fun z => AllMeas.measurable_dL z
  have hz : Measurable fun ω => net.zL ω t := AllMeas.measurable_zL net t
  exact hshift.comp (((hdL.comp (hz.prodMk measurable_id)).prodMk hz).prodMk measurable_id)

private lemma measurable_back (s : V → ℤ) : Measurable fun ω : Env A =>
    ((fun i => ω.2 i 0 : V → Bool), -(outCount ω (net.zL ω s))) := by
  have hbit : Measurable fun ω : Env A => (fun i => ω.2 i 0 : V → Bool) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp
      ((measurable_pi_apply _).comp measurable_snd)
  have hfix : ∀ z : V → ℤ, Measurable fun ω : Env A => outCount ω z := by
    intro z
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => ?_
    have h : Measurable fun p : ℤ × Env A => count (p.2.1 i) {a} p.1 :=
      measurable_from_prod_countable_right fun l =>
        AllMeas.measurable_count (fun ω : Env A => ω.1 i)
          (fun k => (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst))
          {a} (measurableSet_singleton a) l
    change Measurable fun ω : Env A => count (ω.1 i) {a} (dL ω.2 z i)
    exact Measurable.comp (g := fun p : ℤ × Env A => count (p.2.1 i) {a} p.1)
      (f := fun ω : Env A => (dL ω.2 z i, ω)) h
      (((measurable_pi_apply i).comp (AllMeas.measurable_dL z)).prodMk measurable_id)
  have hout : Measurable fun p : (V → ℤ) × Env A => outCount p.2 p.1 :=
    measurable_from_prod_countable_right hfix
  have h : Measurable fun ω : Env A => outCount ω (net.zL ω s) :=
    Measurable.comp (g := fun p : (V → ℤ) × Env A => outCount p.2 p.1)
      (f := fun ω : Env A => (net.zL ω s, ω)) hout
      ((AllMeas.measurable_zL net s).prodMk measurable_id)
  exact hbit.prodMk (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a =>
    ((measurable_pi_apply a).comp ((measurable_pi_apply i).comp h)).neg)

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
/-- Taking back `x` arrivals after `x` arrivals counts the same jumps, with the other sign. -/
private lemma count_back (ω : Env A) (x : V → ℤ) : outCount (T ω x) (-x) = -(outCount ω x) := by
  funext i a
  have hdL : dL (T ω x).2 (-x) i = -(dL ω.2 x i) := by
    simp only [dL, dep, bit, T, shift, shiftBits, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
      add_neg_cancel, add_zero]
    ring
  have h := CountCocycle_holds (ω.1 i) {a} (dL ω.2 x i) (-(dL ω.2 x i))
  have h0 : count (ω.1 i) {a} 0 = 0 := by simp [count]
  rw [add_neg_cancel, h0] at h
  change count ((T ω x).1 i) {a} (dL (T ω x).2 (-x) i) = -(count (ω.1 i) {a} (dL ω.2 x i))
  rw [hdL]
  change count (fun k => ω.1 i (dL ω.2 x i + k)) {a} (-(dL ω.2 x i)) = _
  omega

theorem ForwardBackward_of (net : Net V A) (ν : Measure (Bits V)) (hz : ZeroAtZero net)
    (hc : AdditionCocycle net ν) (ha : AdditionsPreserve net ν) : ForwardBackward net ν := by
  intro hν htr t
  have hU := measurable_U' net hν t
  have hg := measurable_back net (-t)
  set g := fun ω : Env A => ((fun i => ω.2 i 0 : V → Bool), -(outCount ω (net.zL ω (-t)))) with hgd
  have hG : ∀ᵐ ω ∂net.lawG ν, ω ∈ net.Gev :=
    ae_cond_mem (AllMeas.measurableSet_Gev net)
  have h : (fun ω => ((fun i => ω.2 i (net.zL ω t i) : V → Bool), outCount ω (net.zL ω t)))
      =ᵐ[net.lawG ν] g ∘ net.U t := by
    filter_upwards [hc hν htr, hG] with ω hω hω'
    have h0 : net.zL ω 0 = 0 := by
      have h := hz ω hω'
      unfold Net.zL least
      rw [dite_eq_left ⟨0, h⟩]
      exact (Exists.choose_spec (⟨0, h⟩ : ∃ z, IsLeast {z | 0 ≤ net.H ω z} z)).unique h
    have hback : net.zL (net.U t ω) (-t) = -(net.zL ω t) := by
      have h := (hω t (-t)).2
      rw [add_neg_cancel, h0] at h
      exact (neg_eq_of_add_eq_zero_right h.symm).symm
    simp only [hgd, Function.comp_apply, hback]
    change _ = ((fun i => (T ω (net.zL ω t)).2 i 0 : V → Bool),
      -(outCount (T ω (net.zL ω t)) (-(net.zL ω t))))
    rw [count_back, neg_neg]
    refine Prod.ext (funext fun i => ?_) rfl
    simp [T, shift, shiftBits]
  rw [Measure.map_congr h, ← Measure.map_map hg hU, ha hν htr t]

end ArwStacks
