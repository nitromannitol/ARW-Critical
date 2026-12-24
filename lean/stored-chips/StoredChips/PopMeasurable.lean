import StoredChips.Network
import ArwStacks.PopMeasurable
import ArwStacks.B5
import ArwStacks.PopUnique

/-
Taken from `lean/arw-stacks/ArwStacks/PopMeasurable.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
The event with no cycle, the numbers of popped letters and the popped environment are measurable.

A run to the cursor `k` reads only the letters at the indices `-k_i, ..., 0`.
-/

open MeasureTheory

open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

namespace PopMeas

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [DecidableEq V] in
lemma measurableSet_Fev : MeasurableSet (net.Fev (Ht := Ht)) := by
  have h : Measurable fun ω : Env Ht A => fun i => ω.1 i 0 := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  exact h (Set.toFinite {a : ∀ i, A i | net.Acyclic a}).measurableSet

lemma measurable_popped : Measurable (net.popped (Ht := Ht)) := by
  have hk : ∀ i, Measurable fun ω : Env Ht A => net.kappa ω.1 i := fun i =>
    (measurable_pi_apply i).comp ((ArwStacks.PopMeas.measurable_kappa net).comp measurable_fst)
  refine Measurable.prodMk (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun l => ?_)
    (measurable_pi_iff.2 fun i => measurable_comap_iff.2 (measurable_pi_iff.2 fun l => ?_))
  · by_cases hl : l ≤ 0
    · simp only [ite_eq_left hl]
      refine measurable_to_countable' fun a => ?_
      have h : (fun ω : Env Ht A => ω.1 i (l - (net.kappa ω.1 i : ℤ))) ⁻¹' {a}
          = ⋃ n : ℕ, {ω | net.kappa ω.1 i = n} ∩ {ω | ω.1 i (l - (n : ℤ)) = a} := by
        ext ω
        simp
      rw [h]
      refine MeasurableSet.iUnion fun n => (hk i (measurableSet_singleton n)).inter ?_
      have hm : Measurable fun ω : Env Ht A => ω.1 i (l - (n : ℤ)) :=
        (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
      exact hm (measurableSet_singleton a)
    · simp only [ite_eq_right hl]
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · change Measurable fun ω : Env Ht A => ω.2 i (-(net.kappa ω.1 i : ℤ) + l)
    refine measurable_to_countable' fun a => ?_
    have h : (fun ω : Env Ht A => ω.2 i (-(net.kappa ω.1 i : ℤ) + l)) ⁻¹' {a}
        = ⋃ n : ℕ, {ω | net.kappa ω.1 i = n} ∩ {ω | ω.2 i (-(n : ℤ) + l) = a} := by
      ext ω
      simp
    rw [h]
    refine MeasurableSet.iUnion fun n => (hk i (measurableSet_singleton n)).inter ?_
    have hm : Measurable fun ω : Env Ht A => ω.2 i (-(n : ℤ) + l) :=
      (measurable_pi_apply _).comp
        ((comap_measurable Seq.val).comp ((measurable_pi_apply _).comp measurable_snd))
    exact hm (measurableSet_singleton a)

end PopMeas

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

/-- `PopMeasurable`. -/
theorem PopMeasurable_holds : PopMeasurable Ht net :=
  ⟨PopMeas.measurableSet_Fev net, PopMeas.measurable_kappa net, PopMeas.measurable_popped net⟩

end HeightStacks
