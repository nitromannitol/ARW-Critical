/-
No cycle is left among the letters at index zero with probability `det (I - P)`.
-/
import ArwStacks.B5
import ArwStacks.PopThin

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

namespace ArwStacks

universe u v

namespace Tail

attribute [local instance] instOptionSpace instOptionSingle

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [Fintype V] [DecidableEq V] in
/-- The heads of the letters at index zero have the product law. -/
lemma map_heads :
    Measure.map (fun (e : Dirs A) i => net.head i (e i 0)) net.dirLaw
      = Measure.infinitePi fun i => (headLaw net i).toMeasure := by
  have hhead : ∀ j, Measurable (net.head j) := fun j => measurable_of_finite _
  have h1 : ∀ j, Measurable fun x : ℤ → A j => net.head j (x 0) := fun j =>
    (hhead j).comp (measurable_pi_apply 0)
  unfold Net.dirLaw
  have h2 := Measure.infinitePi_map_pi
    (μ := fun j : V => Measure.infinitePi fun _ : ℤ => (net.p j).toMeasure)
    (f := fun j (x : ℤ → A j) => net.head j (x 0)) h1
  refine h2.trans (congrArg _ (funext fun j => ?_))
  have h3 : Measure.map (fun x : ℤ → A j => x 0)
      (Measure.infinitePi fun _ : ℤ => (net.p j).toMeasure) = (net.p j).toMeasure :=
    (measurePreserving_eval_infinitePi (fun _ : ℤ => (net.p j).toMeasure) 0).map_eq
  change Measure.map (net.head j ∘ fun x : ℤ → A j => x 0) _ = _
  rw [← Measure.map_map (hhead j) (measurable_pi_apply 0), h3, PMF.toMeasure_map _ _ (hhead j)]
  rfl

lemma dirLaw_acyclic :
    net.dirLaw {e | net.Acyclic fun i => e i 0}
      = ∑ c : V → Option V, if Acy c then ∏ i, headLaw net i (c i) else 0 := by
  set Φ : Dirs A → V → Option V := fun e i => net.head i (e i 0) with hΦ
  have hΦm : Measurable Φ := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (measurable_of_finite (net.head i)).comp
      ((measurable_pi_apply 0).comp (measurable_pi_apply i))
  have hs : {e | net.Acyclic fun i => e i 0}
      = Φ ⁻¹' ↑(Finset.univ.filter fun c : V → Option V => Acy c) := by
    ext e
    rw [Set.mem_preimage, Finset.coe_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  rw [hs, ← Measure.map_apply hΦm (Finset.measurableSet _), hΦ, map_heads,
    ← sum_measure_singleton, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split
  · rw [Measure.infinitePi_singleton_of_fintype]
    exact Finset.prod_congr rfl fun i _ =>
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
  · rfl

end Tail

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A) (ν : Measure (Bits V))

/-- `PopSelection`. -/
theorem PopSelection_holds : PopSelection net ν := by
  intro hν h
  have : IsProbabilityMeasure ν := hν.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have hF : net.law ν net.Fev = net.dirLaw {e | net.Acyclic fun i => e i 0} := by
    have e : (net.Fev : Set (Env A))
        = {e | net.Acyclic fun i => e i 0} ×ˢ (Set.univ : Set (Bits V)) := by
      ext ω
      simp [Net.Fev]
    unfold Net.law
    rw [e, Measure.prod_prod, measure_univ, mul_one]
  have hr : (net.dirLaw {e | net.Acyclic fun i => e i 0}).toReal = (1 - net.P).det := by
    have hsum : ∀ i, ∑ a, (Tail.headLaw net i a).toReal = 1 := by
      intro i
      rw [← ENNReal.toReal_sum fun a _ => (Tail.headLaw net i).apply_ne_top a,
        ← tsum_fintype (L := .unconditional _), (Tail.headLaw net i).tsum_coe, ENNReal.toReal_one]
    have hP : net.P = Matrix.of fun i j => (Tail.headLaw net i (some j)).toReal := by
      ext i j
      rw [Matrix.of_apply, Tail.headLaw_some]
    rw [hP, ← Tail.sum_acy (fun i a => (Tail.headLaw net i a).toReal) hsum,
      Tail.dirLaw_acyclic, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun c _ => ?_
      split
      · rw [ENNReal.toReal_prod]
      · rw [ENNReal.toReal_zero]
    · intro c _
      split
      · exact ENNReal.prod_ne_top fun i _ => (Tail.headLaw net i).apply_ne_top _
      · exact ENNReal.zero_ne_top
  refine ⟨lt_of_le_of_ne (hr ▸ ENNReal.toReal_nonneg) (Ne.symm (Stops.det_ne_zero net h)), ?_⟩
  rw [hF, ← hr, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end ArwStacks
