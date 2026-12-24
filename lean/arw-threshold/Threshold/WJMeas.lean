import Threshold.WJDefs

/-!
`Reach` is an event, for a fixed state and for the initial state.
-/

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ}

/-- One instruction at `x` changes a site `y` according to the states of `x` and `y` only. -/
private lemma useInstr_congr {η η' : Site d → Option ℕ} (x y : Site d) (i : Instr d)
    (hx : η x = η' x) (hy : η y = η' y) : useInstr d x i η y = useInstr d x i η' y := by
  cases i with
  | none =>
    simp only [useInstr, Function.update_apply]
    split_ifs
    exacts [by rw [hx], hy]
  | some p =>
    have hne : nbr x p ≠ x := by
      intro h
      have := congrFun h p.1
      cases hp : p.2 <;> simp [nbr, hp] at this
    simp only [useInstr]
    rcases eq_or_ne y (nbr x p) with rfl | h
    · simp only [Function.update_self, Function.update_of_ne hne, hy]
    · simp only [Function.update_of_ne h, Function.update_apply]
      split_ifs
      exacts [by rw [hx], hy]

/-- `Reach` is an event when the state and the stacks depend measurably on a parameter. -/
private lemma measurableSet_reach {Ω : Type*} [MeasurableSpace Ω] (S : Finset (Site d)) (T : ℕ) :
    ∀ (σ : Ω → Site d → Option ℕ) (ξ : Ω → Site d → ℕ → Instr d),
      (∀ x o, MeasurableSet {ω | σ ω x = o}) → Measurable ξ →
      ∀ k, MeasurableSet {ω | Reach S T (σ ω) (ξ ω) k} := by
  induction T with
  | zero => exact fun σ ξ _ _ k => MeasurableSet.const (k = 0)
  | succ T ih =>
    intro σ ξ hσ hξ k
    have hact : ∀ y, MeasurableSet {ω | 0 < actives (σ ω y)} := by
      intro y
      have e : {ω | 0 < actives (σ ω y)} = ⋃ o, {ω | σ ω y = o} ∩ {_ω | 0 < actives o} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨o, ho, h⟩ => ho ▸ h⟩
      rw [e]
      exact .iUnion fun o => (hσ y o).inter (.const _)
    have hpick : ∀ x, MeasurableSet {ω | pick S (σ ω) = some x} := by
      intro x
      have e : {ω | pick S (σ ω) = some x}
          = ⋃ A ∈ S.powerset, {ω | ∀ y ∈ S, (0 < actives (σ ω y) ↔ y ∈ A)}
              ∩ {_ω | A.toList.head? = some x} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_powerset,
          exists_prop]
        constructor
        · intro h
          refine ⟨S.filter fun y => 0 < actives (σ ω y), Finset.filter_subset _ _,
            fun y hy => ?_, h⟩
          rw [Finset.mem_filter, and_iff_right hy]
        · rintro ⟨A, hA, h1, h2⟩
          have : (S.filter fun y => 0 < actives (σ ω y)) = A := by
            ext y
            rw [Finset.mem_filter]
            exact ⟨fun h => (h1 y h.1).1 h.2, fun h => ⟨hA h, (h1 y (hA h)).2 h⟩⟩
          rw [pick, this, h2]
      rw [e]
      refine Finset.measurableSet_biUnion _ fun A _ => MeasurableSet.inter ?_ (.const _)
      simp only [Set.ofPred_forall]
      refine .iInter fun y => .iInter fun _ => ?_
      by_cases hy : y ∈ A
      · simpa only [hy, iff_true] using hact y
      · simp only [hy, iff_false]
        exact (hact y).compl
    have huse : ∀ x i y o, MeasurableSet {ω | useInstr d x i (σ ω) y = o} := by
      intro x i y o
      have e : {ω | useInstr d x i (σ ω) y = o}
          = ⋃ a, ⋃ b, ({ω | σ ω x = a} ∩ {ω | σ ω y = b})
              ∩ {_ω | useInstr d x i (fun z => if z = x then a else b) y = o} := by
        have key : ∀ ω, useInstr d x i (σ ω) y
            = useInstr d x i (fun z => if z = x then σ ω x else σ ω y) y := by
          intro ω
          refine useInstr_congr x y i (by simp) ?_
          split_ifs with h
          exacts [by rw [h], rfl]
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · exact fun h => ⟨_, _, ⟨rfl, rfl⟩, key ω ▸ h⟩
        · rintro ⟨a, b, ⟨rfl, rfl⟩, h⟩
          rw [key ω]
          exact h
      rw [e]
      exact .iUnion fun a => .iUnion fun b => ((hσ x a).inter (hσ y b)).inter (.const _)
    have hshift : ∀ x, Measurable fun ω => shiftAt x (ξ ω) := by
      intro x
      have h : Measurable fun ω => fun j => ξ ω x (j + 1) :=
        Measurable.of_eval fun j => (measurable_pi_apply (j + 1)).comp
          ((measurable_pi_apply x).comp hξ)
      exact measurable_update'.comp (hξ.prodMk h)
    have hins : ∀ x (i : Instr d), MeasurableSet {ω | ξ ω x 0 = i} := fun x i =>
      ((measurable_pi_apply 0).comp ((measurable_pi_apply x).comp hξ))
        (show MeasurableSet ({i} : Set (Instr d)) from trivial)
    have hstep : ∀ x i k', MeasurableSet
        {ω | Reach S T (useInstr d x i (σ ω)) (shiftAt x (ξ ω)) k'} := fun x i k' =>
      ih _ _ (huse x i) (hshift x) k'
    have e : {ω | Reach S (T + 1) (σ ω) (ξ ω) k}
        = {_ω | k = 0} ∪ ⋃ x, {ω | pick S (σ ω) = some x} ∩
          (({ω | ξ ω x 0 = none}
              ∩ {ω | Reach S T (useInstr d x none (σ ω)) (shiftAt x (ξ ω)) k}) ∪
            ⋃ p, ({ω | ξ ω x 0 = some p} ∩ {_ω | nbr x p ∈ S})
              ∩ {ω | Reach S T (useInstr d x (some p) (σ ω)) (shiftAt x (ξ ω)) (k - 1)}) := by
      ext ω
      simp only [Reach, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        and_assoc]
    rw [e]
    exact (MeasurableSet.const _).union (.iUnion fun x => (hpick x).inter
      (((hins x none).inter (hstep x none k)).union
        (.iUnion fun p => ((hins x (some p)).inter (.const _)).inter (hstep x (some p) (k - 1)))))

theorem WJMeasPiece_holds : WJMeasPiece := by
  intro d S T k
  refine ⟨fun σ => measurableSet_reach S T (fun _ => σ) id (fun _ _ => .const _)
    measurable_id k, ?_⟩
  refine measurableSet_reach S T (fun ω : Env d => initState ω.1) (fun ω => ω.2)
    (fun x o => ?_) measurable_snd k
  have h : Measurable fun ω : Env d => ω.1 x := (measurable_pi_apply x).comp measurable_fst
  exact h (MeasurableSet.of_discrete
    (s := {b : Bool | (if x = 0 then some 1 else if b then none else some 0) = o}))

end ArwThreshold
