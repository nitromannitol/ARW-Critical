/-
Backward cycle popping: all legal runs which end at a terminal cursor end at the same one.

A step pops a whole set of sites which the exposed letters permute. If two sets can be popped at the same cursor, the
letters permute their intersection, hence also each difference, and the difference can still be popped after the other
set. So the steps have the diamond property.
-/
import ArwStacks.Statements

open MeasureTheory
open scoped Classical

namespace ArwStacks

universe u v

namespace PopDiamond

variable {V : Type u} [DecidableEq V] {A : V → Type v} (net : Net V A) (e : Dirs A)

/-- The letters exposed at the cursor `k` permute `C`. -/
def Poppable (k : V → ℕ) (C : Finset V) : Prop :=
  ∃ σ : Equiv.Perm C, ∀ i : C, net.head i.1 (e i.1 (-(k i.1 : ℤ))) = some (σ i).1

def pop (k : V → ℕ) (C : Finset V) : V → ℕ := fun i => if i ∈ C then k i + 1 else k i

/-- What is left of `C` after `C'` has been popped can still be popped. -/
lemma poppable_sdiff {k : V → ℕ} {C C' : Finset V} (h : Poppable net e k C) (h' : Poppable net e k C') :
    Poppable net e (pop k C') (C \ C') := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨σ', hσ'⟩ := h'
  -- `σ` maps the intersection into itself, hence onto it
  have hinter : ∀ i : C, i.1 ∈ C' → (σ i).1 ∈ C' := by
    intro i hi
    have h1 := (hσ i).symm.trans (hσ' ⟨i.1, hi⟩)
    rw [Option.some.injEq] at h1
    rw [h1]
    exact (σ' ⟨i.1, hi⟩).2
  have hdiff : ∀ i : C, i.1 ∉ C' → (σ i).1 ∉ C' := by
    intro i hi hmem
    set S : Finset C := Finset.univ.filter fun x => x.1 ∈ C' with hS
    have himg : S.image σ = S := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_)
        (Finset.card_image_of_injective _ σ.injective).ge
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hinter x (Finset.mem_filter.1 hx).2⟩
    have : σ i ∈ S.image σ := by
      rw [himg]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩
    obtain ⟨x, hx, hxi⟩ := Finset.mem_image.1 this
    rw [σ.injective hxi] at hx
    exact hi (Finset.mem_filter.1 hx).2
  have hmaps : ∀ x : (C \ C' : Finset V), (σ ⟨x.1, (Finset.mem_sdiff.1 x.2).1⟩).1 ∈ C \ C' := fun x =>
    Finset.mem_sdiff.2 ⟨(σ _).2, hdiff _ (Finset.mem_sdiff.1 x.2).2⟩
  let τ : (C \ C' : Finset V) → (C \ C' : Finset V) := fun x => ⟨_, hmaps x⟩
  have hτ : Function.Injective τ := by
    intro x y hxy
    have h1 : σ ⟨x.1, (Finset.mem_sdiff.1 x.2).1⟩ = σ ⟨y.1, (Finset.mem_sdiff.1 y.2).1⟩ :=
      Subtype.ext (congrArg (fun z : (C \ C' : Finset V) => z.1) hxy)
    exact Subtype.ext (congrArg (fun z : C => z.1) (σ.injective h1))
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ), fun x => ?_⟩
  have hk : pop k C' x.1 = k x.1 := ite_eq_right (Finset.mem_sdiff.1 x.2).2
  rw [hk]
  exact hσ ⟨x.1, (Finset.mem_sdiff.1 x.2).1⟩

lemma pop_sdiff (k : V → ℕ) (C C' : Finset V) : pop (pop k C') (C \ C') = pop k (C ∪ C') := by
  funext i
  by_cases h' : i ∈ C'
  · simp [pop, h']
  · by_cases h : i ∈ C <;> simp [pop, h, h']

/-- After popping `C'`, at most one step leads to the pop of `C ∪ C'`. -/
lemma join_step {k : V → ℕ} {C C' : Finset V} (h : Poppable net e k C) (h' : Poppable net e k C') :
    Relation.ReflGen (net.PopStep e) (pop k C') (pop k (C ∪ C')) := by
  rw [← pop_sdiff]
  rcases (C \ C').eq_empty_or_nonempty with h0 | h0
  · have : pop (pop k C') (C \ C') = pop k C' := by
      funext i; simp [pop, h0]
    rw [this]
  · exact Relation.ReflGen.single ⟨_, h0, poppable_sdiff net e h h', rfl⟩

lemma terminal {k d : V → ℕ} (hk : net.Acyclic fun i => e i (-(k i : ℤ)))
    (h : Relation.ReflTransGen (net.PopStep e) k d) : d = k := by
  rcases h.cases_head with h | ⟨c, ⟨C, hC, ⟨σ, hσ⟩, -⟩, -⟩
  · exact h.symm
  · obtain ⟨i, hi, hne⟩ := hk C hC
    exact absurd (hσ ⟨i, hi⟩) (hne _ (σ ⟨i, hi⟩).2)

end PopDiamond

open PopDiamond

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [Fintype V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
theorem PopUnique_holds : PopUnique net := by
  intro e k k' hk hk'
  have diamond : ∀ a b c, net.PopStep e a b → net.PopStep e a c →
      ∃ d, Relation.ReflGen (net.PopStep e) b d ∧ Relation.ReflTransGen (net.PopStep e) c d := by
    rintro a b c ⟨C, -, hC, rfl⟩ ⟨C', -, hC', rfl⟩
    refine ⟨pop a (C' ∪ C), join_step net e hC' hC, ?_⟩
    rw [Finset.union_comm]
    exact (join_step net e hC hC').to_reflTransGen
  obtain ⟨d, h1, h2⟩ := Relation.church_rosser diamond hk.1 hk'.1
  exact (terminal net e hk.2 h1).symm.trans (terminal net e hk'.2 h2)

end ArwStacks
