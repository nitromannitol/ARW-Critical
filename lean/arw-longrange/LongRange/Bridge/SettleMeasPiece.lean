/-
The final state of a finite set of sites is a measurable function of the stacks (line 93 of the
text). Along a given list only finitely many instructions are read.
-/
import LongRange.StageBBridgeParts
import LongRange.Model.RunPiece

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A property which depends only on the first `n` instructions of every site is measurable. -/
private lemma measurableSet_of_first (n : ℕ) (P : MStacks V → Prop)
    (h : ∀ s s' : MStacks V, (∀ x j, j < n → s x j = s' x j) → (P s ↔ P s')) :
    MeasurableSet {s : MStacks V | P s} := by
  have : MeasurableSingletonClass (Move V) := ⟨fun _ => trivial⟩
  set r : MStacks V → (V → Fin n → Move V) := fun s x j => s x j with hr
  have hrm : Measurable r := Measurable.of_eval fun x => Measurable.of_eval fun j =>
    (measurable_pi_apply (j : ℕ)).comp (measurable_pi_apply x)
  set e : (V → Fin n → Move V) → MStacks V :=
    fun t x j => if hj : j < n then t x ⟨j, hj⟩ else none with he
  have key : {s : MStacks V | P s} = r ⁻¹' {t | P (e t)} := by
    ext s
    exact h s (e (r s)) fun x j hj => by simp [he, hr, hj]
  rw [key]
  exact hrm (Set.toFinite _).measurableSet

omit [Fintype V] in
private lemma mrun_first (η : Conf V) {n : ℕ} {s s' : MStacks V}
    (h : ∀ x j, j < n → s x j = s' x j) (l : List V) (hl : l.length ≤ n) :
    mrun s η l = mrun s' η l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton] at hl
    have hn : ∀ t : MStacks V, mrun t η (l ++ [a])
        = (move a (t a ((mrun t η l).2 a)) (mrun t η l).1,
            Function.update (mrun t η l).2 a ((mrun t η l).2 a + 1)) := fun t => by
      simp [mrun, List.foldl_append]
    have hc : (mrun s' η l).2 a < n := by
      rw [(RunPiece_holds V s' η).1 l a]
      exact lt_of_le_of_lt List.count_le_length (by omega)
    rw [hn s, hn s', ih (by omega), h a _ hc]

omit [Fintype V] in
private lemma settles_first (W : Finset V) (η : Conf V) (l : List V) {s s' : MStacks V}
    (h : ∀ x j, j < l.length → s x j = s' x j) : Settles W s η l ↔ Settles W s' η l := by
  have hp : ∀ k, mrun s η (l.take k) = mrun s' η (l.take k) := fun k =>
    mrun_first η h _ (List.length_take_le' _ _)
  unfold Settles TLegal TStable
  simp only [hp, mrun_first η h l le_rfl]

theorem SettleMeasPiece_holds : SettleMeasPiece := by
  intro hS V _ _ W η A
  have e : {s : MStacks V | settled W s η ∈ A}
      = (⋃ l, {s | Settles W s η l ∧ (mrun s η l).1 ∈ A})
        ∪ ((⋂ l, {s : MStacks V | ¬ Settles W s η l}) ∩ {_s | η ∈ A}) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter]
    by_cases h : ∃ l, Settles W s η l
    · obtain ⟨l, hl⟩ := h
      constructor
      · intro hA
        rw [(hS V W s η).1 l hl] at hA
        exact Or.inl ⟨l, hl, hA⟩
      · rintro (⟨l', hl', hA⟩ | ⟨hno, -⟩)
        · rwa [(hS V W s η).1 l' hl']
        · exact absurd hl (hno l)
    · have h0 : settled W s η = η := by rw [settled, dite_eq_right h]
      rw [h0]
      exact ⟨fun hA => Or.inr ⟨fun l hl => h ⟨l, hl⟩, hA⟩,
        fun hA => hA.elim (fun ⟨l, hl, _⟩ => absurd ⟨l, hl⟩ h) And.right⟩
  rw [e]
  refine (MeasurableSet.iUnion fun l => ?_).union
    ((MeasurableSet.iInter fun l => ?_).inter (MeasurableSet.const _))
  · refine measurableSet_of_first l.length _ fun s s' h => ?_
    rw [settles_first W η l h, mrun_first η h l le_rfl]
  · refine measurableSet_of_first l.length _ fun s s' h => ?_
    rw [settles_first W η l h]

end StageB
end ArwLongrange
