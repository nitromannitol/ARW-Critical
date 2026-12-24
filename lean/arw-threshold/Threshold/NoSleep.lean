/-
The `j`-th jump instruction and the deletion of the sleeps at a finite set are measurable.
-/
import Threshold.Shared

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

/-- The position of the `j`-th element of a predicate, as given by `Nat.nth`, is described by
the counting function. -/
private lemma nth_eq_iff (p : ℕ → Prop) [DecidablePred p] (j k : ℕ) :
    Nat.nth p j = k ↔
      (p k ∧ Nat.count p k = j) ∨ (k = 0 ∧ ¬∃ m, p m ∧ Nat.count p m = j) := by
  by_cases h : ∃ m, p m ∧ Nat.count p m = j
  · obtain ⟨m, hm, hc⟩ := h
    have hn : Nat.nth p j = m := hc ▸ Nat.nth_count hm
    constructor
    · intro e
      exact Or.inl (by rw [← e, hn]; exact ⟨hm, hc⟩)
    · rintro (⟨hk, hkc⟩ | ⟨_, hno⟩)
      · exact hkc ▸ Nat.nth_count hk
      · exact absurd ⟨m, hm, hc⟩ hno
  · have h0 : Nat.nth p j = 0 := by
      by_cases hf : {i | p i}.Finite
      · by_cases hj : j < hf.toFinset.card
        · exact absurd ⟨_, Nat.nth_mem_of_lt_card hf hj, Nat.count_nth fun _ => hj⟩ h
        · exact Nat.nth_of_card_le hf (not_lt.1 hj)
      · exact absurd ⟨_, Nat.nth_mem_of_infinite hf j, Nat.count_nth_of_infinite hf j⟩ h
    constructor
    · intro e
      exact Or.inr ⟨by rw [← e, h0], h⟩
    · rintro (⟨hk, hkc⟩ | ⟨hk, _⟩)
      · exact absurd ⟨k, hk, hkc⟩ h
      · rw [h0, hk]

private lemma measurableSet_instr {d : ℕ} (x : Site d) (j : ℕ) (P : Instr d → Prop) :
    MeasurableSet {ω : Env d | P (ω.2 x j)} := by
  have h : Measurable fun ω : Env d => ω.2 x j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_snd)
  exact h (MeasurableSpace.measurableSet_top (s := {i | P i}))

private lemma measurable_nthJump {d : ℕ} (x : Site d) (j : ℕ) :
    Measurable fun ω : Env d => nthJump ω x j := by
  classical
  have hcount : ∀ m, Measurable fun ω : Env d => Nat.count (fun i => ω.2 x i ≠ none) m := by
    intro m
    simp_rw [Nat.count_eq_card_filter_range, Finset.card_filter]
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_instr x i (· ≠ none)) measurable_const measurable_const
  have hat : ∀ m, MeasurableSet
      {ω : Env d | ω.2 x m ≠ none ∧ Nat.count (fun i => ω.2 x i ≠ none) m = j} := fun m =>
    (measurableSet_instr x m (· ≠ none)).inter (hcount m (measurableSet_singleton j))
  have hN : Measurable fun ω : Env d => Nat.nth (fun i => ω.2 x i ≠ none) j := by
    refine measurable_to_countable' fun k => ?_
    have e : (fun ω : Env d => Nat.nth (fun i => ω.2 x i ≠ none) j) ⁻¹' {k}
        = {ω : Env d | ω.2 x k ≠ none ∧ Nat.count (fun i => ω.2 x i ≠ none) k = j}
          ∪ ({_ω : Env d | k = 0} ∩ (⋃ m,
            {ω : Env d | ω.2 x m ≠ none ∧ Nat.count (fun i => ω.2 x i ≠ none) m = j})ᶜ) := by
      ext ω
      simp [nth_eq_iff]
    rw [e]
    exact (hat k).union ((MeasurableSet.const (k = 0)).inter (MeasurableSet.iUnion hat).compl)
  have h2 : Measurable fun q : ℕ × Env d => q.2.2 x q.1 :=
    measurable_from_prod_countable_right fun n =>
      (measurable_pi_apply n).comp ((measurable_pi_apply x).comp measurable_snd)
  exact h2.comp (hN.prodMk measurable_id)

theorem NoSleepMeasurable_holds : NoSleepMeasurable := by
  intro d
  refine ⟨fun x j => measurable_nthJump x j, fun W => ?_⟩
  unfold noSleep
  refine measurable_fst.prodMk (Measurable.of_eval fun x => Measurable.of_eval fun j => ?_)
  by_cases h : x ∈ W
  · simpa [h] using measurable_nthJump x j
  · simp only [h, ite_false]
    exact (measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_snd)

end ArwThreshold
