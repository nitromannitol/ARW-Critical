import ArwDensity.MissPieces
/-
Measurability of the number of instructions used on a finite network. The run along a list reads
one instruction after another, so each state it can reach is reached on a measurable set, and the
odometer is a countable supremum over lists.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal ENNReal

namespace ArwDensity

private lemma measurable_biSup_const {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (p : ι → Ω → Prop) (hp : ∀ i, MeasurableSet {ω | p i ω}) (c : ι → ℕ∞) :
    Measurable fun ω => ⨆ (i : ι) (_ : p i ω), c i := by
  have hle : ∀ a : ℕ∞, MeasurableSet {ω : Ω | (⨆ (i : ι) (_ : p i ω), c i) ≤ a} := by
    intro a
    have e : {ω : Ω | (⨆ (i : ι) (_ : p i ω), c i) ≤ a} = ⋂ i, ({ω | p i ω}ᶜ ∪ {_ω | c i ≤ a}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, iSup_le_iff, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
        imp_iff_not_or]
    rw [e]
    exact MeasurableSet.iInter fun i => (hp i).compl.union (MeasurableSet.const _)
  refine measurable_to_countable' fun b => ?_
  have e : (fun ω => ⨆ (i : ι) (_ : p i ω), c i) ⁻¹' {b} =
      {ω | (⨆ (i : ι) (_ : p i ω), c i) ≤ b} \
        ⋃ (a : ℕ∞) (_ : a < b), {ω | (⨆ (i : ι) (_ : p i ω), c i) ≤ a} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_iUnion, not_exists, not_le]
    exact ⟨fun h => ⟨h.le, fun a ha => h ▸ ha⟩,
      fun h => le_antisymm h.1 (not_lt.1 fun hc => lt_irrefl _ (h.2 _ hc))⟩
  rw [e]
  exact (hle b).diff (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => hle a)

private lemma mrun_append_singleton {V : Type} [DecidableEq V] (s : MStacks V) (η : Conf V)
    (l : List V) (i : V) :
    mrun s η (l ++ [i]) =
      (move i (s i ((mrun s η l).2 i)) (mrun s η l).1,
        Function.update (mrun s η l).2 i ((mrun s η l).2 i + 1)) := by
  simp [mrun, List.foldl_append]

private lemma measurableSet_mrun {V : Type} [Fintype V] [DecidableEq V] (η : Conf V) (l : List V) :
    ∀ v : Conf V × (V → ℕ), MeasurableSet {s : MStacks V | mrun s η l = v} := by
  induction l using List.reverseRecOn with
  | nil =>
    intro v
    exact MeasurableSet.const ((η, fun _ => 0) = v)
  | append_singleton l i ih =>
    intro v
    have e : {s : MStacks V | mrun s η (l ++ [i]) = v} =
        ⋃ (t : Conf V × (V → ℕ)) (m : Move V),
          {s | mrun s η l = t} ∩ {s | s i (t.2 i) = m} ∩
            {_s | (move i m t.1, Function.update t.2 i (t.2 i + 1)) = v} := by
      ext s
      simp only [Set.mem_ofPred_eq, mrun_append_singleton, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
      · rintro ⟨t, m, ⟨h1, h2⟩, h3⟩
        rw [h1, h2]
        exact h3
    rw [e]
    refine MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun m => ?_
    refine ((ih t).inter ?_).inter (MeasurableSet.const _)
    have hm : Measurable fun s : MStacks V => s i (t.2 i) :=
      (measurable_pi_apply (t.2 i)).comp (measurable_pi_apply i)
    exact hm (MeasurableSet.of_discrete (s := {m}))

private lemma measurableSet_mLegal {V : Type} [Fintype V] [DecidableEq V] (η : Conf V)
    (l : List V) : MeasurableSet {s : MStacks V | MLegal s η l} := by
  have e : {s : MStacks V | MLegal s η l} =
      ⋂ (k : ℕ) (h : k < l.length),
        ⋃ (t : Conf V × (V → ℕ)) (_ : 0 < actives (t.1 l[k])), {s | mrun s η (l.take k) = t} := by
    ext s
    simp only [MLegal, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    refine forall_congr' fun k => forall_congr' fun h => ?_
    exact ⟨fun hk => ⟨_, hk, rfl⟩, fun ⟨t, ht, he⟩ => he ▸ ht⟩
  rw [e]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => measurableSet_mrun η _ t

theorem odoMeas_holds : OdoMeas := by
  intro V _ _ x η
  exact measurable_biSup_const (fun l s => MLegal s η l) (fun l => measurableSet_mLegal η l)
    (fun l => (l.count x : ℕ∞))

end ArwDensity

#print axioms ArwDensity.odoMeas_holds
