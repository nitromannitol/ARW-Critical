/-
Reading an i.i.d. family at adaptively chosen distinct indices gives an i.i.d. sequence.
-/
import HighDimSeeded.TailPieces

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace ArwHighDim.Seeded

section Adaptive

variable {ι α : Type} [Countable ι] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Countable ι] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma adaptRead_eq (f : (n : ℕ) → (Fin n → α) → ι) (ξ : ι → α) (n : ℕ) :
    adaptRead f ξ n = ξ (f n fun i => adaptRead f ξ i.val) := by
  rw [adaptRead]

omit [Countable ι] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The first `N` values read are `v` exactly when the family has the values `v` at the indices
which `v` selects. -/
lemma adaptRead_prefix_iff (f : (n : ℕ) → (Fin n → α) → ι) (ξ : ι → α) (v : ℕ → α) (N : ℕ) :
    (∀ n < N, adaptRead f ξ n = v n) ↔ ∀ n < N, ξ (f n fun i => v i.val) = v n := by
  constructor
  · intro h n hn
    have he : (fun i : Fin n => adaptRead f ξ i.val) = fun i : Fin n => v i.val :=
      funext fun i => h i.val (i.isLt.trans hn)
    rw [← he]
    exact (adaptRead_eq f ξ n).symm.trans (h n hn)
  · intro h n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have he : (fun i : Fin n => adaptRead f ξ i.val) = fun i : Fin n => v i.val :=
        funext fun i => ih i.val i.isLt (i.isLt.trans hn)
      rw [adaptRead_eq, he]
      exact h n hn

omit [Countable ι] in
lemma measurable_adaptRead_fin (f : (n : ℕ) → (Fin n → α) → ι) :
    Measurable (adaptRead f : (ι → α) → ℕ → α) := by
  refine measurable_pi_iff.2 fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hg : Measurable fun (ξ : ι → α) (i : Fin n) => adaptRead f ξ i.val :=
      measurable_pi_iff.2 fun i => ih i.val i.isLt
    refine measurable_to_countable' fun a => ?_
    have : (fun ξ : ι → α => adaptRead f ξ n) ⁻¹' {a}
        = ⋃ w : Fin n → α,
            ((fun (ξ : ι → α) (i : Fin n) => adaptRead f ξ i.val) ⁻¹' {w})
              ∩ {ξ | ξ (f n w) = a} := by
      ext ξ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨_, rfl, (adaptRead_eq f ξ n).symm.trans h⟩
      · rintro ⟨w, hw, h⟩
        rw [adaptRead_eq, hw]; exact h
    rw [this]
    exact MeasurableSet.iUnion fun w => (hg (measurableSet_singleton w)).inter
      (show MeasurableSet ((fun ξ : ι → α => ξ (f n w)) ⁻¹' {a}) from
        measurable_pi_apply (f n w) (measurableSet_singleton a))

/-- A sequence whose every finite prefix has the product law is i.i.d. -/
lemma eq_infinitePi_of_prefix {β : Type*} [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ] (ν : Measure (ℕ → β))
    (h : ∀ N : ℕ, ν.map (fun x (i : Fin N) => x i.val) = Measure.pi fun _ : Fin N => μ) :
    ν = Measure.infinitePi fun _ : ℕ => μ := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  obtain ⟨N, hN⟩ : ∃ N, ∀ i ∈ s, i < N :=
    ⟨s.sup id + 1, fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
  set t' : ℕ → Set β := fun i => if i ∈ s then t i else Set.univ with ht'
  have hm : ∀ i, MeasurableSet (t' i) := fun i => by
    simp only [ht']; split
    · exact ht i
    · exact MeasurableSet.univ
  have hset : Set.pi (s : Set ℕ) t
      = (fun x (i : Fin N) => x i.val) ⁻¹' Set.pi Set.univ (fun i : Fin N => t' i.val) := by
    ext x
    simp only [Set.mem_pi, SetLike.mem_coe, Set.mem_preimage, Set.mem_univ, forall_const, ht']
    constructor
    · intro hx i
      split
      · rename_i hi; exact hx _ hi
      · exact Set.mem_univ _
    · intro hx i hi
      have := hx ⟨i, hN i hi⟩
      simpa [hi] using this
  have hr : Measurable fun (x : ℕ → β) (i : Fin N) => x i.val :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hbox : MeasurableSet (Set.pi Set.univ fun i : Fin N => t' i.val) :=
    MeasurableSet.univ_pi fun i => hm i.val
  rw [hset, ← Measure.map_apply hr hbox, h N,
    Measure.pi_pi, Fin.prod_univ_eq_prod_range (fun i => μ (t' i)) N]
  have hs : s ⊆ Finset.range N := fun i hi => Finset.mem_range.2 (hN i hi)
  rw [← Finset.prod_subset hs (fun i _ hi => by simp [ht', hi])]
  exact Finset.prod_congr rfl fun i hi => by simp [ht', hi]

theorem AdaptiveReadStmt_holds : AdaptiveReadStmt := by
  intro ι α _ _ _ _ μ _ f hf
  classical
  have : Nonempty α := nonempty_of_isProbabilityMeasure μ
  have hA := measurable_adaptRead_fin (ι := ι) (α := α) f
  refine eq_infinitePi_of_prefix μ _ fun N => ?_
  have hr : Measurable fun (x : ℕ → α) (i : Fin N) => x i.val := by fun_prop
  rw [Measure.map_map hr hA]
  refine Measure.ext_of_singleton fun w => ?_
  -- extend `w` to a sequence
  set v : ℕ → α := fun n => if h : n < N then w ⟨n, h⟩ else Classical.arbitrary α with hv
  set J : ℕ → ι := fun n => f n fun i => v i.val with hJ
  have hinj : Function.Injective J := hf v
  have hvw : ∀ i : Fin N, v i.val = w i := fun i => by simp [hv, i.isLt]
  have hset : ((fun (x : ℕ → α) (i : Fin N) => x i.val) ∘ adaptRead f) ⁻¹' {w}
      = Set.pi (((Finset.range N).image J : Finset ι) : Set ι)
          (fun k => {a | ∀ n < N, J n = k → a = v n}) := by
    ext ξ
    have h1 : ((fun (x : ℕ → α) (i : Fin N) => x i.val) ∘ adaptRead f) ξ = w
        ↔ ∀ n < N, adaptRead f ξ n = v n := by
      constructor
      · intro h n hn
        have := congrFun h ⟨n, hn⟩
        simpa [hv, hn] using this
      · intro h
        funext i
        exact (h i.val i.isLt).trans (hvw i)
    rw [Set.mem_preimage, Set.mem_singleton_iff, h1, adaptRead_prefix_iff]
    simp only [Set.mem_pi, Finset.coe_image, Set.mem_image, SetLike.mem_coe, Finset.mem_range,
      Set.mem_ofPred_eq, forall_exists_index, and_imp]
    constructor
    · intro h k m _ hm n hn hnk
      subst hnk
      exact h n hn
    · intro h n hn
      exact h (J n) n hn rfl n hn rfl
  have hfib : ∀ n < N, {a : α | ∀ m < N, J m = J n → a = v m} = {v n} := by
    intro n hn
    ext a
    constructor
    · intro h; exact h n hn rfl
    · intro h m _ hm
      rw [hinj hm]; exact h
  rw [Measure.map_apply (hr.comp hA) (measurableSet_singleton w), hset,
    Measure.infinitePi_pi _ (fun k _ => (Set.to_countable _).measurableSet),
    Finset.prod_image (fun a _ b _ h => hinj h), Measure.pi_singleton,
    Finset.prod_congr rfl (g := fun n => μ {v n}) (fun n hn => by
      rw [hfib n (Finset.mem_range.1 hn)]),
    ← Fin.prod_univ_eq_prod_range (fun n => μ {v n}) N]
  exact Finset.prod_congr rfl fun i _ => by rw [hvw]

end Adaptive

end ArwHighDim.Seeded
