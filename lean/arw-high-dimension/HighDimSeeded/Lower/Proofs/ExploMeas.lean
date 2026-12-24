/-
The events and the number of deferred deliveries of the deferred-arrival exploration (o.408-420)
are measurable. The state of the exploration takes countably many values, so it is enough that
every value is taken on a measurable set of environments. Shared/ExploFib gives this after any
number of moves; here it is passed to the finished exploration.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Lower.Proofs.Shared.ExploFib

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower

/-- Every value of `f` is taken on a measurable set. -/
private def Fibres {α β : Type*} [MeasurableSpace α] (f : α → β) : Prop :=
  ∀ b, MeasurableSet {a | f a = b}

private lemma fibres_mem {α β : Type*} [MeasurableSpace α] [Countable β] {f : α → β}
    (hf : Fibres f) (S : Set β) : MeasurableSet {a | f a ∈ S} := by
  have h : {a | f a ∈ S} = ⋃ b ∈ S, {a | f a = b} := by
    ext a
    simp
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable S) fun b _ => hf b

open scoped Classical in
/-- The first of a sequence of states which has `P`, and `z` if there is none. -/
private lemma fibres_find {α β : Type*} [MeasurableSpace α] [Countable β] {f : ℕ → α → β}
    {z : α → β} (hf : ∀ m, Fibres (f m)) (hz : Fibres z) (P : β → Prop) :
    Fibres fun a => if h : ∃ m, P (f m a) then f (Nat.find h) a else z a := by
  intro c
  have hP : ∀ m, MeasurableSet {a | P (f m a)} := fun m => fibres_mem (hf m) {b | P b}
  have he : {a | (if h : ∃ m, P (f m a) then f (Nat.find h) a else z a) = c}
      = (⋃ m, ({a | P (f m a)} ∩ {a | f m a = c}) ∩ ⋂ k < m, {a | P (f k a)}ᶜ)
        ∪ ((⋂ m, {a | P (f m a)}ᶜ) ∩ {a | z a = c}) := by
    ext a
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff]
    change (if h : ∃ m, P (f m a) then f (Nat.find h) a else z a) = c ↔
      (∃ m, (P (f m a) ∧ f m a = c) ∧ ∀ k < m, ¬ P (f k a))
        ∨ (∀ m, ¬ P (f m a)) ∧ z a = c
    by_cases h : ∃ m, P (f m a)
    · rw [dite_eq_left h]
      constructor
      · exact fun hc => Or.inl ⟨Nat.find h, ⟨Nat.find_spec h, hc⟩, fun k hk => Nat.find_min h hk⟩
      · rintro (⟨m, ⟨hm, hc⟩, hmin⟩ | ⟨hn, _⟩)
        · rw [(Nat.find_eq_iff h).2 ⟨hm, hmin⟩]
          exact hc
        · obtain ⟨m, hm⟩ := h
          exact absurd hm (hn m)
    · rw [dite_eq_right h]
      constructor
      · exact fun hc => Or.inr ⟨fun m hm => h ⟨m, hm⟩, hc⟩
      · rintro (⟨m, ⟨hm, _⟩, _⟩ | ⟨_, hc⟩)
        · exact absurd ⟨m, hm⟩ h
        · exact hc
  rw [he]
  refine MeasurableSet.union (MeasurableSet.iUnion fun m => ?_) (MeasurableSet.inter ?_ (hz c))
  · exact ((hP m).inter (hf m c)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hP k).compl)
  · exact MeasurableSet.iInter fun m => (hP m).compl

variable {d n : ℕ}

private lemma fibres_explo (α : Torus d n →₀ ℕ) (H : ℕ) :
    Fibres fun κ : KEnvV (Torus d n) d => explo α H κ := by
  have hit : ∀ m, Fibres fun κ : KEnvV (Torus d n) d =>
      (Exp.step κ H)^[m] (Exp.start α κ.1.1) := fun m E => measurableSet_exploRun α H m E
  exact fibres_find (z := fun κ : KEnvV (Torus d n) d => Exp.start α κ.1.1) hit (hit 0) Exp.done

theorem ExploMeasStmt_holds : ExploMeasStmt := by
  intro d n H t α x y A
  have h := fibres_explo (d := d) (n := n) α H
  refine ⟨fibres_mem h {E | E.far t x y}, fibres_mem h {E | E.near t A}, ?_⟩
  exact measurable_to_countable' fun k => fibres_mem h {E | E.defer = k}

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.ExploMeasStmt_holds
