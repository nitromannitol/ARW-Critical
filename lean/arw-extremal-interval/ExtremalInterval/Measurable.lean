/-
`X_n` and `Y_n` are measurable functions of the stacks.
-/
import ExtremalInterval.Pieces
import ArwDensity.OdoVMeas

open MeasureTheory

namespace ArwExtremal

open ArwDensity ArwMonotonicity

private lemma measurable_visits (hV : VisitsOdoClaim) (V : Finset (Site 1)) (z : Site 1 → ℕ)
    (x : Site 1) (hx : x ∈ V) : Measurable fun I : Instrs => Visits V I z x := by
  refine measurableSet_setOfPred.1 ?_
  have h : {I : Instrs | Visits V I z x} = (fun I => odoV 1 V (z, I) x) ⁻¹' {0}ᶜ := by
    ext I
    exact hV V I z x hx
  rw [h]
  have hm : Measurable fun I : Instrs => odoV 1 V (z, I) x :=
    (odoVMeas_holds 1 V x).comp measurable_prodMk_left
  exact hm (MeasurableSet.singleton 0).compl

/-- There are countably many inputs which put particles on sites of `V` only. -/
private lemma countable_supported (V : Finset (Site 1)) : {z | Supported V z}.Countable := by
  have : Countable {z : Site 1 → ℕ // Supported V z} := by
    refine Function.Injective.countable (f := fun z (x : V) => z.1 x) fun z w h => ?_
    refine Subtype.ext (funext fun x => ?_)
    by_cases hx : x ∈ V
    · exact congrFun h ⟨x, hx⟩
    · rw [z.2 x hx, w.2 x hx]
  exact Set.countable_coe_iff.1 this

/-- Some supported input of mass `k` has the property `P`. -/
private lemma measurable_exists_input (V : Finset (Site 1)) (k : ℕ)
    (P : (Site 1 → ℕ) → Instrs → Prop) (hP : ∀ z, Measurable (P z)) :
    Measurable fun I => ∃ z, Supported V z ∧ mass V z = k ∧ P z I := by
  have : Countable {z : Site 1 → ℕ // Supported V z} := (countable_supported V).to_subtype
  have h : (fun I => ∃ z, Supported V z ∧ mass V z = k ∧ P z I) =
      fun I => ∃ z : {z : Site 1 → ℕ // Supported V z}, mass V z.1 = k ∧ P z.1 I := by
    funext I
    simp only [Subtype.exists, exists_prop]
  rw [h]
  exact Measurable.exists fun z => measurable_const.and (hP z.1)

private lemma measurable_sInf_nat (S : Instrs → Set ℕ) (hS : ∀ k, Measurable fun I => k ∈ S I) :
    Measurable fun I => sInf (S I) := by
  refine measurable_to_countable' fun k => ?_
  have h : (fun I => sInf (S I)) ⁻¹' {k} =
      {I | (k = 0 ∧ ∀ j, j ∉ S I) ∨ (k ∈ S I ∧ ∀ j, j < k → j ∉ S I)} := by
    ext I
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro hk
      rcases (S I).eq_empty_or_nonempty with he | hne
      · rw [he, Nat.sInf_empty] at hk
        exact Or.inl ⟨hk.symm, fun j hj => by rwa [he] at hj⟩
      · subst hk
        exact Or.inr ⟨Nat.sInf_mem hne, fun j hj => Nat.notMem_of_lt_sInf hj⟩
    · rintro (⟨rfl, he⟩ | ⟨hk, hlt⟩)
      · rw [Set.eq_empty_of_forall_notMem he, Nat.sInf_empty]
      · refine le_antisymm (Nat.sInf_le hk) (le_of_not_gt fun hc => ?_)
        exact hlt _ hc (Nat.sInf_mem ⟨k, hk⟩)
  rw [h]
  refine measurableSet_setOfPred.2 ?_
  exact (measurable_const.and (Measurable.forall fun j => (hS j).not)).or
    ((hS k).and (Measurable.forall fun j => measurable_const.imp (hS j).not))

private lemma measurable_sSup_nat (S : Instrs → Set ℕ) (hS : ∀ k, Measurable fun I => k ∈ S I) :
    Measurable fun I => sSup (S I) := by
  have h : (fun I => sSup (S I)) = fun I => sInf {b | ∀ j, j ∈ S I → j ≤ b} := by
    funext I
    by_cases hb : {b | ∀ j, j ∈ S I → j ≤ b}.Nonempty
    · exact le_antisymm (csSup_le' (Nat.sInf_mem hb))
        (Nat.sInf_le fun j hj => le_csSup (show BddAbove (S I) from hb) hj)
    · rw [csSup_of_not_bddAbove (show ¬BddAbove (S I) from hb), csSup_empty,
        Set.not_nonempty_iff_eq_empty.1 hb, Nat.sInf_empty]
      rfl
  rw [h]
  exact measurable_sInf_nat _ fun b =>
    Measurable.forall fun j => (hS j).imp measurable_const

/-- In the empty interval nothing is toppled, so the visits do not depend on the stacks. -/
private lemma visits_empty (I : Instrs) (z : Site 1 → ℕ) (x : Site 1) :
    Visits (cube 1 0) I z x ↔ Visits (cube 1 0) (fun _ _ => none) z x := by
  have h : ∀ J J' : Instrs, Visits (cube 1 0) J z x → Visits (cube 1 0) J' z x := by
    rintro J J' ⟨l, hl, hx⟩
    cases l with
    | nil => exact ⟨[], fun k hk => absurd hk (Nat.not_lt_zero k), hx⟩
    | cons y l =>
      have hy := (hl 0 (Nat.succ_pos _)).1
      have := Fintype.mem_piFinset.1 hy 0
      simp at this
  exact ⟨h _ _, h _ _⟩

theorem pMeasurable_holds : pMeasurable := by
  intro hV n
  constructor
  · refine measurable_sInf_nat _ fun k => ?_
    refine measurable_exists_input _ k (fun z I => Covers (cube 1 n) I z) fun z => ?_
    exact Measurable.forall fun x => Measurable.forall fun hx =>
      measurable_visits hV _ z x hx
  · refine measurable_sSup_nat _ fun k => ?_
    refine measurable_exists_input _ k (fun z I => Avoids n I z) fun z => ?_
    unfold Avoids
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [visits_empty]
      exact measurable_const
    · have h0 : site 0 ∈ cube 1 n := Fintype.mem_piFinset.2 fun _ => by
        simp only [site, Finset.mem_Ico]
        omega
      have h1 : site (n - 1) ∈ cube 1 n := Fintype.mem_piFinset.2 fun _ => by
        simp only [site, Finset.mem_Ico]
        omega
      exact (measurable_visits hV _ z _ h0).not.and (measurable_visits hV _ z _ h1).not

end ArwExtremal
