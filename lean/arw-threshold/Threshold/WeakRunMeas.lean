/-
The measurability of the state after stabilization, of the counts of the chosen list, of the
visited sites of a finite set and of the number of jumps out of it.
-/
import Threshold.WeakRunProof

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

open Weak

variable {d : ℕ}

/-! ## Measurability -/

lemma Weak.meas_run (hM : MeasurePiece) (hd : 1 ≤ d) (l : List (Site d)) (x : Site d)
    (P : Option ℕ → Prop) : MeasurableSet {ω : Env d | P ((runList ω l).1 x)} := by
  have h := (hM d 1 0 hd one_pos ⟨le_rfl, zero_le_one⟩).2.2.2.1 l x
  have e : {ω : Env d | P ((runList ω l).1 x)}
      = ⋃ o ∈ {o | P o}, {ω : Env d | (runList ω l).1 x = o} := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.biUnion (Set.to_countable _) fun o _ => h o

lemma Weak.meas_legal (hM : MeasurePiece) (hd : 1 ≤ d) (th : Site d → ℕ∞)
    (l : List (Site d)) : MeasurableSet {ω : Env d | LegalFor th ω l} := by
  simp only [LegalFor, Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
    meas_run hM hd (l.take k) l[k] fun o => th l[k] ≤ (actives o : ℕ∞)

lemma Weak.meas_stable (hM : MeasurePiece) (hd : 1 ≤ d) (th : Site d → ℕ∞)
    (l : List (Site d)) : MeasurableSet {ω : Env d | StableFor th ω l} := by
  simp only [StableFor, Set.ofPred_forall]
  exact MeasurableSet.iInter fun x => meas_run hM hd l x fun o => (actives o : ℕ∞) < th x

/-- A function of the chosen list which has the same value on every legal stabilizing list is
measurable in each of its values. -/
private lemma meas_stab (hM : MeasurePiece) (hd : 1 ≤ d) (th : Site d → ℕ∞)
    (A : Env d → Prop) (F : List (Site d) → Env d → Prop)
    (hF : ∀ l, MeasurableSet {ω | F l ω}) (h0 : MeasurableSet {ω | F [] ω})
    (heq : ∀ ω l, LegalFor th ω l → StableFor th ω l → (A ω ↔ F l ω))
    (hno : ∀ ω, stabList th ω = [] → (A ω ↔ F [] ω)) : MeasurableSet {ω | A ω} := by
  have e : {ω | A ω}
      = (⋃ l, {ω | LegalFor th ω l} ∩ {ω | StableFor th ω l} ∩ {ω | F l ω})
        ∪ ((⋃ l, {ω | LegalFor th ω l} ∩ {ω | StableFor th ω l})ᶜ ∩ {ω | F [] ω}) := by
    ext ω
    by_cases h : ∃ l, LegalFor th ω l ∧ StableFor th ω l
    · obtain ⟨l, hl, hs⟩ := h
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      constructor
      · exact fun hA => Or.inl ⟨l, ⟨hl, hs⟩, (heq ω l hl hs).1 hA⟩
      · rintro (⟨m, ⟨hm, hms⟩, hFm⟩ | ⟨hn, _⟩)
        · exact (heq ω m hm hms).2 hFm
        · exact absurd ⟨l, hl, hs⟩ hn
    · have hnil : stabList th ω = [] := by simp [stabList, h]
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      constructor
      · exact fun hA => Or.inr ⟨h, (hno ω hnil).1 hA⟩
      · rintro (⟨m, hm, _⟩ | ⟨_, hF0⟩)
        · exact absurd ⟨m, hm⟩ h
        · exact (hno ω hnil).2 hF0
  rw [e]
  have hex := fun l => (meas_legal hM hd th l).inter (meas_stable hM hd th l)
  exact (MeasurableSet.iUnion fun l => (hex l).inter (hF l)).union
    ((MeasurableSet.iUnion hex).compl.inter h0)

private lemma meas_final (hM : MeasurePiece) (hLA : LeastActionPiece) (hd : 1 ≤ d)
    {th : Site d → ℕ∞} (h1 : ∀ x, 1 ≤ th x) (x : Site d) (o : Option ℕ) :
    MeasurableSet {ω : Env d | final th ω x = o} := by
  refine meas_stab hM hd th _ (fun l ω => (runList ω l).1 x = o)
    (fun l => meas_run hM hd l x (· = o)) (meas_run hM hd [] x (· = o)) ?_ ?_
  · intro ω l hl hs
    rw [(final_eq hLA h1 hl hs).1]
  · intro ω h
    rw [final, h]

private lemma meas_count (hM : MeasurePiece) (hLA : LeastActionPiece) (hd : 1 ≤ d)
    {th : Site d → ℕ∞} (h1 : ∀ x, 1 ≤ th x) (x : Site d) :
    Measurable fun ω : Env d => (stabList th ω).count x := by
  refine measurable_to_countable' fun n => ?_
  refine meas_stab hM hd th (fun ω => (stabList th ω).count x = n) (fun l _ => l.count x = n)
    (fun l => MeasurableSet.const _) (MeasurableSet.const _) ?_ ?_
  · intro ω l hl hs
    rw [(final_eq hLA h1 hl hs).2]
  · intro ω h
    rw [h]

private lemma meas_visK (hM : MeasurePiece) (hd : 1 ≤ d) (K : Finset (Site d)) (x : Site d) :
    MeasurableSet {ω : Env d | x ∈ visK K ω} := by
  classical
  have e : {ω : Env d | x ∈ visK K ω}
      = {_ω : Env d | x ∈ K} ∩ ⋃ l, {ω : Env d | LegalFor (thr K ∅) ω l}
          ∩ {ω : Env d | 0 < actives ((runList ω l).1 x)} := by
    ext ω
    simp [visK]
  rw [e]
  exact (MeasurableSet.const _).inter (MeasurableSet.iUnion fun l =>
    (meas_legal hM hd _ l).inter (meas_run hM hd l x fun o => 0 < actives o))

/-- The jumps out of `K` among the first `n` instructions at `v`. -/
private noncomputable def outsTo (K : Finset (Site d)) (ω : Env d) (v : Site d) (n : ℕ) : ℕ :=
  open Classical in
  ((Finset.range n).filter fun j => ∃ p, ω.2 v j = some p ∧ nbr v p ∉ K).card

private lemma meas_outs (K : Finset (Site d)) (v : Site d) (n : ℕ) :
    Measurable fun ω : Env d => outsTo K ω v n := by
  classical
  unfold outsTo
  simp_rw [Finset.card_filter]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  have h : Measurable fun ω : Env d => ω.2 v j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply v).comp measurable_snd)
  exact h (MeasurableSpace.measurableSet_top (s := {i | ∃ p, i = some p ∧ nbr v p ∉ K}))

private lemma meas_outK (hM : MeasurePiece) (hLA : LeastActionPiece) (hd : 1 ≤ d)
    (K : Finset (Site d)) (v : Site d) : Measurable fun ω : Env d => outK K ω v := by
  have h2 : Measurable fun q : ℕ × Env d => outsTo K q.2 v q.1 :=
    measurable_from_prod_countable_right fun n => meas_outs K v n
  exact h2.comp ((meas_count hM hLA hd (one_le_thr K ∅) v).prodMk measurable_id)

theorem WeakMeasurablePiece_holds : WeakMeasurablePiece :=
  ⟨fun hM hLA _ hd _ h1 x o => meas_final hM hLA hd h1 x o,
    fun hM hLA _ hd _ h1 x => meas_count hM hLA hd h1 x,
    fun hM _ hd K x => meas_visK hM hd K x,
    fun hM hLA _ hd K v => meas_outK hM hLA hd K v⟩

end ArwThreshold
