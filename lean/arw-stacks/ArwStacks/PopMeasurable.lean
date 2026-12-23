/-
The event with no cycle, the numbers of popped letters and the popped environment are measurable.

A run to the cursor `k` reads only the letters at the indices `-k_i, ..., 0`.
-/
import ArwStacks.B5
import ArwStacks.PopUnique

open MeasureTheory

namespace ArwStacks

universe u v

namespace PopMeas

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [Fintype V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma popsTo_congr {e e' : Dirs A} {k : V → ℕ}
    (he : ∀ i (n : ℕ), n ≤ k i → e i (-(n : ℤ)) = e' i (-(n : ℤ)))
    (h : net.PopsTo e k) : net.PopsTo e' k := by
  have run : ∀ l, Relation.ReflTransGen (net.PopStep e) 0 l →
      (∀ i (n : ℕ), n < l i → e i (-(n : ℤ)) = e' i (-(n : ℤ))) →
      Relation.ReflTransGen (net.PopStep e') 0 l := by
    intro l hl
    induction hl with
    | refl => exact fun _ => .refl
    | @tail b c _ hbc ih =>
      intro hag
      obtain ⟨C, hC, ⟨σ, hσ⟩, rfl⟩ := hbc
      have hle : ∀ i, b i ≤ if i ∈ C then b i + 1 else b i := by
        intro i
        split <;> omega
      refine (ih fun i n hn => hag i n (lt_of_lt_of_le hn (hle i))).tail
        ⟨C, hC, ⟨σ, fun i => ?_⟩, rfl⟩
      have h1 : e i.1 (-(b i.1 : ℤ)) = e' i.1 (-(b i.1 : ℤ)) :=
        hag i.1 (b i.1) (by dsimp only; rw [ite_eq_left i.2]; omega)
      rw [← h1]
      exact hσ i
  refine ⟨run k h.1 fun i n hn => he i n hn.le, ?_⟩
  have h2 : (fun i => e i (-(k i : ℤ))) = fun i => e' i (-(k i : ℤ)) :=
    funext fun i => he i (k i) le_rfl
  rw [← h2]
  exact h.2

lemma measurableSet_popsTo (k : V → ℕ) : MeasurableSet {e : Dirs A | net.PopsTo e k} := by
  set R : Dirs A → ∀ i : V, Fin (k i + 1) → A i := fun e i n => e i (-((n : ℕ) : ℤ)) with hR
  have hRm : Measurable R := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun n => ?_
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have h : {e : Dirs A | net.PopsTo e k} = R ⁻¹' (R '' {e | net.PopsTo e k}) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro e ⟨e', he', hee⟩
    refine popsTo_congr net (fun i n hn => ?_) he'
    exact congrFun (congrFun hee i) ⟨n, Nat.lt_succ_of_le hn⟩
  rw [h]
  exact hRm (Set.toFinite _).measurableSet

lemma measurable_kappa : Measurable net.kappa := by
  refine measurable_to_countable' fun k => ?_
  have h : net.kappa ⁻¹' {k}
      = {e | net.PopsTo e k} ∪ {e | k = 0 ∧ ∀ l, ¬ net.PopsTo e l} := by
    ext e
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_ofPred_eq]
    unfold Net.kappa
    by_cases hex : ∃ l, net.PopsTo e l
    · rw [dite_eq_left hex]
      constructor
      · rintro rfl
        exact Or.inl hex.choose_spec
      · rintro (h | ⟨-, h⟩)
        · exact PopUnique_holds net e _ _ hex.choose_spec h
        · exact absurd hex.choose_spec (h _)
    · rw [dite_eq_right hex]
      constructor
      · intro h
        exact Or.inr ⟨h.symm, not_exists.1 hex⟩
      · rintro (h | ⟨h, -⟩)
        · exact absurd ⟨k, h⟩ hex
        · exact h.symm
  rw [h]
  refine (measurableSet_popsTo net k).union ?_
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.const _).inter
    (MeasurableSet.iInter fun l => (measurableSet_popsTo net l).compl)

omit [DecidableEq V] in
lemma measurableSet_Fev : MeasurableSet net.Fev := by
  have h : Measurable fun ω : Env A => fun i => ω.1 i 0 := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  exact h (Set.toFinite {a : ∀ i, A i | net.Acyclic a}).measurableSet

lemma measurable_popped : Measurable net.popped := by
  have hk : ∀ i, Measurable fun ω : Env A => net.kappa ω.1 i := fun i =>
    (measurable_pi_apply i).comp ((measurable_kappa net).comp measurable_fst)
  refine Measurable.prodMk (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun l => ?_)
    (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun l => ?_)
  · by_cases hl : l ≤ 0
    · simp only [ite_eq_left hl]
      refine measurable_to_countable' fun a => ?_
      have h : (fun ω : Env A => ω.1 i (l - (net.kappa ω.1 i : ℤ))) ⁻¹' {a}
          = ⋃ n : ℕ, {ω | net.kappa ω.1 i = n} ∩ {ω | ω.1 i (l - (n : ℤ)) = a} := by
        ext ω
        simp
      rw [h]
      refine MeasurableSet.iUnion fun n => (hk i (measurableSet_singleton n)).inter ?_
      have hm : Measurable fun ω : Env A => ω.1 i (l - (n : ℤ)) :=
        (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
      exact hm (measurableSet_singleton a)
    · simp only [ite_eq_right hl]
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · refine measurable_to_countable' fun a => ?_
    have h : (fun ω : Env A => ω.2 i (l - (net.kappa ω.1 i : ℤ))) ⁻¹' {a}
        = ⋃ n : ℕ, {ω | net.kappa ω.1 i = n} ∩ {ω | ω.2 i (l - (n : ℤ)) = a} := by
      ext ω
      simp
    rw [h]
    refine MeasurableSet.iUnion fun n => (hk i (measurableSet_singleton n)).inter ?_
    have hm : Measurable fun ω : Env A => ω.2 i (l - (n : ℤ)) :=
      (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
    exact hm (measurableSet_singleton a)

end PopMeas

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

/-- `PopMeasurable`. -/
theorem PopMeasurable_holds : PopMeasurable net :=
  ⟨PopMeas.measurableSet_Fev net, PopMeas.measurable_kappa net, PopMeas.measurable_popped net⟩

end ArwStacks
