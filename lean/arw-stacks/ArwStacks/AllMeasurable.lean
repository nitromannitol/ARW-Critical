/-
The events, the least supersolutions and the popped environment of the sampler are measurable.
-/
import ArwStacks.PopMeasurable

open MeasureTheory

namespace ArwStacks

universe u v

namespace AllMeas

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [DecidableEq V] in
/-- The least point of a set which depends measurably on a parameter. -/
lemma measurable_least {α : Type*} [MeasurableSpace α] (P : α → (V → ℤ) → Prop)
    (hP : ∀ z, MeasurableSet {a | P a z}) : Measurable fun a => least {z | P a z} := by
  have hI : ∀ m, MeasurableSet {a | IsLeast {z | P a z} m} := by
    intro m
    have e : {a | IsLeast {z | P a z} m}
        = {a | P a m} ∩ ⋂ z, ⋂ (_ : ¬ m ≤ z), {a | P a z}ᶜ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      exact ⟨fun h => ⟨h.1, fun z hz ha => hz (h.2 ha)⟩,
        fun h => ⟨h.1, fun z hz => not_not.1 fun hn => h.2 z hn hz⟩⟩
    rw [e]
    exact (hP m).inter (MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ => (hP z).compl)
  refine measurable_to_countable' fun m => ?_
  have e : (fun a => least {z | P a z}) ⁻¹' {m}
      = {a | IsLeast {z | P a z} m} ∪ {a | m = 0 ∧ ∀ l, ¬ IsLeast {z | P a z} l} := by
    ext a
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_ofPred_eq]
    unfold least
    by_cases hex : ∃ l, IsLeast {z | P a z} l
    · rw [dite_eq_left hex]
      constructor
      · rintro rfl
        exact Or.inl hex.choose_spec
      · rintro (h | ⟨-, h⟩)
        · exact hex.choose_spec.unique h
        · exact absurd hex.choose_spec (h _)
    · rw [dite_eq_right hex]
      constructor
      · intro h
        exact Or.inr ⟨h.symm, not_exists.1 hex⟩
      · rintro (h | ⟨h, -⟩)
        · exact absurd ⟨m, h⟩ hex
        · exact h.symm
  rw [e]
  refine (hI m).union ?_
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun l => (hI l).compl)

open scoped Classical in
/-- A signed count is measurable in the letters. -/
lemma measurable_count {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (s : α → ℤ → β)
    (hs : ∀ k, Measurable fun a => s a k) (S : Set β) (hS : MeasurableSet S) (l : ℤ) :
    Measurable fun a => count (s a) S l := by
  have h : ∀ T : Finset ℤ, Measurable fun a => ∑ k ∈ T, if s a k ∈ S then (1 : ℤ) else 0 :=
    fun T => Finset.measurable_sum T fun k _ =>
      Measurable.ite (hs k hS) measurable_const measurable_const
  unfold count
  exact (measurable_of_countable fun p : ℤ × ℤ => p.1 - p.2).comp ((h (Finset.Ioc 0 l)).prodMk (h (Finset.Ioc l 0)))

omit [DecidableEq V] in
/-- The arrivals are measurable in the letters and the numbers of jumps. -/
lemma measurable_arr {α : Type*} [MeasurableSpace α] (e : α → Dirs A) (he : Measurable e)
    (y : α → V → ℤ) (hy : Measurable y) (j : V) : Measurable fun a => net.arr (e a) (y a) j := by
  have hfix : ∀ z : V → ℤ, Measurable fun a => net.arr (e a) z j := by
    intro z
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    exact measurable_count (fun a => e a i)
      (fun k => (measurable_pi_apply k).comp ((measurable_pi_apply i).comp he)) _
      (Set.toFinite {b : A i | net.head i b = some j}).measurableSet (z i)
  have h : Measurable fun p : α × (V → ℤ) => net.arr (e p.1) p.2 j :=
    measurable_from_prod_countable_left hfix
  exact Measurable.comp (g := fun p : α × (V → ℤ) => net.arr (e p.1) p.2 j)
    (f := fun a => (a, y a)) h (measurable_id.prodMk hy)

omit [Fintype V] [DecidableEq V] [(i : V) → Fintype (A i)]
  [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma measurable_dep (z : V → ℤ) : Measurable fun ω : Env A => dep ω.2 z := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable fun ω : Env A => ω.2 i (z i) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
  change Measurable fun ω : Env A => z i - if ω.2 i (z i) then 1 else 0
  exact (measurable_of_finite fun b : Bool => z i - if b then (1 : ℤ) else 0).comp h1

lemma measurable_arrDep (y : Env A → V → ℤ) (hy : Measurable y) (j : V) :
    Measurable fun ω : Env A => net.arr ω.1 (y ω) j :=
  measurable_arr net _ measurable_fst y hy j

lemma measurable_dL (z : V → ℤ) : Measurable fun ω : Env A => dL ω.2 z :=
  measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp (measurable_dep z)).sub
    ((measurable_pi_apply i).comp (measurable_dep 0))

lemma measurableSet_Gev : MeasurableSet net.Gev := by
  unfold Net.Gev
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  refine MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun j => ?_
  exact measurableSet_lt
    (measurable_arrDep net _ (measurable_dL fun i => -(w i : ℤ)) j).neg measurable_const

lemma measurable_zsol (t : V → ℤ) : Measurable fun ω => net.zsol ω t := by
  refine measurable_least (fun (ω : Env A) z => net.Super ω t z) fun z => ?_
  unfold Net.Super
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le
    (measurable_const.add (measurable_arrDep net _ (measurable_dep z) j)) measurable_const

lemma measurable_zL (t : V → ℤ) : Measurable fun ω => net.zL ω t := by
  refine measurable_least (fun (ω : Env A) z => t ≤ net.H ω z) fun z => ?_
  simp only [Pi.le_def, Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => measurableSet_le measurable_const ?_
  change Measurable fun ω : Env A => z j - net.arr ω.1 (dL ω.2 z) j
  exact measurable_const.sub (measurable_arrDep net _ (measurable_dL z) j)

lemma measurable_qsol (s : V → ℤ) : Measurable fun e => net.qsol e s := by
  refine measurable_least (fun (e : Dirs A) q => net.Super0 e s q) fun q => ?_
  unfold Net.Super0
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le
    (measurable_const.add (measurable_arr net (fun e => e) measurable_id (fun _ => q)
      measurable_const j)) measurable_const

end AllMeas

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

/-- `AllMeasurable`. -/
theorem AllMeasurable_holds : AllMeasurable net :=
  have h := PopMeasurable_holds net
  ⟨h.1, AllMeas.measurableSet_Gev net, AllMeas.measurable_zsol net, AllMeas.measurable_zL net,
    AllMeas.measurable_qsol net, h.2.1, h.2.2⟩

end ArwStacks
