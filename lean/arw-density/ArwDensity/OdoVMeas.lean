import ArwDensity.MissPieces
/-
Measurability of the number of instructions used in a finite set of `ℤ^d`. Along a list the run
reads finitely many instructions, so the state at every site is a measurable function, and the
odometer is a countable supremum over lists.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal ENNReal

namespace ArwDensity

private lemma measurable_biSup_const' {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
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

private lemma useInstr_congr {d : ℕ} (x y : Site d) (m : Instr d) (η ζ : Site d → Option ℕ)
    (hx : η x = ζ x) (hy : η y = ζ y) : useInstr d x m η y = useInstr d x m ζ y := by
  cases m with
  | none =>
    simp only [useInstr, Function.update_apply]
    split_ifs <;> simp [hx, hy]
  | some p =>
    by_cases h : y = nbr x p
    · subst h
      simp only [useInstr, Function.update_self]
      refine congrArg arrive ?_
      simp only [Function.update_apply]
      split_ifs
      · rw [hx]
      · exact hy
    · simp only [useInstr, Function.update_of_ne h, Function.update_apply]
      split_ifs
      · rw [hx]
      · exact hy

private lemma runList_append_singleton {d : ℕ} (ω : Stacks d) (l : List (Site d)) (x : Site d) :
    runList d ω (l ++ [x]) = toppleAt d ω (runList d ω l) x := by
  simp [runList, List.foldl_append]

/-- The numbers of instructions used along a list do not depend on the stacks. -/
private lemma runList_snd {d : ℕ} (ω ω' : Stacks d) (l : List (Site d)) :
    (runList d ω l).2 = (runList d ω' l).2 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    simp only [runList_append_singleton, toppleAt, ih]

private lemma measurable_runList {d : ℕ} [MeasurableSpace (Option ℕ)]
    [MeasurableSingletonClass (Option ℕ)] (l : List (Site d)) :
    ∀ y : Site d, Measurable fun ω : Stacks d => (runList d ω l).1 y := by
  induction l using List.reverseRecOn with
  | nil =>
    intro y
    have h1 : Measurable fun ω : Stacks d => ω.1 y := (measurable_pi_apply y).comp measurable_fst
    exact (measurable_of_countable (fun n : ℕ => (some n : Option ℕ))).comp h1
  | append_singleton l x ih =>
    intro y
    set n : ℕ := (runList d ((fun _ => 0, fun _ _ => none) : Stacks d) l).2 x with hn
    have e : (fun ω : Stacks d => (runList d ω (l ++ [x])).1 y) =
        (fun q : (Option ℕ × Option ℕ) × Instr d =>
            useInstr d x q.2 (Function.update (fun _ => q.1.1) y q.1.2) y) ∘
          fun ω => (((runList d ω l).1 x, (runList d ω l).1 y), ω.2 x n) := by
      funext ω
      have hc : (runList d ω l).2 x = n := by
        rw [hn]
        exact congrFun (runList_snd ω _ l) x
      simp only [runList_append_singleton, toppleAt, hc, Function.comp_apply]
      refine useInstr_congr x y _ _ _ ?_ ?_
      · rcases eq_or_ne x y with h | h
        · subst h
          simp
        · simp [h]
      · simp
    rw [e]
    have hm : Measurable fun ω : Stacks d => ω.2 x n :=
      (measurable_pi_apply n).comp ((measurable_pi_apply x).comp measurable_snd)
    exact (measurable_of_countable _).comp (((ih x).prodMk (ih y)).prodMk hm)

private lemma measurableSet_legal (d : ℕ) (V : Finset (Site d)) (l : List (Site d)) :
    MeasurableSet {ω : Stacks d | Legal d V ω l} := by
  let : MeasurableSpace (Option ℕ) := ⊤
  have e : {ω : Stacks d | Legal d V ω l} =
      ⋂ (k : ℕ) (h : k < l.length),
        ({_ω | l[k] ∈ V} ∩ {ω | 0 < actives ((runList d ω (l.take k)).1 l[k])}) := by
    ext ω
    simp only [Legal, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [e]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    (MeasurableSet.const _).inter ?_
  exact measurable_runList (l.take k) _
    (MeasurableSet.of_discrete (s := {o : Option ℕ | 0 < actives o}))

theorem odoVMeas_holds : OdoVMeas := by
  intro d V x
  exact measurable_biSup_const' (fun l ω => Legal d V ω l) (fun l => measurableSet_legal d V l)
    (fun l => (l.count x : ℕ∞))

end ArwDensity

#print axioms ArwDensity.odoVMeas_holds
