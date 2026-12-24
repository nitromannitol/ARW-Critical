/-
The events of return are measurable up to null sets.  The chosen list `relList v κ j` is always
legal, so a run which continues it is legal iff the continuation is legal from the state reached,
on the stacks not yet used.  Each event is therefore the preimage, under the pair of the past
and the unused stacks (whose measurability is part of `FreshGoal`), of a countable union of sets
given by finite runs.
-/
import HighDimSeeded.UpperReturns

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded

namespace RetMeas

variable {d : ℕ}

private def envOf (s : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) : KEnv d :=
  ((fun _ => false, s.1), s.2)

/-- Topple `m` from the configuration `η` on the stacks `s`. -/
private def runOn (η : Site d → Option ℕ) (s : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool))
    (m : List (Site d)) : (Site d → Option ℕ) × (Site d → ℕ) :=
  m.foldl (toppleK nbr (envOf s)) (η, fun _ => 0)

private lemma run_append_shift (κ : KEnv d) (q m : List (Site d)) :
    runListK nbr (δ₀ d) κ (q ++ m) =
      ((runOn (runListK nbr (δ₀ d) κ q).1 (kShift κ (runListK nbr (δ₀ d) κ q).2) m).1,
        fun x => (runListK nbr (δ₀ d) κ q).2 x +
          (runOn (runListK nbr (δ₀ d) κ q).1 (kShift κ (runListK nbr (δ₀ d) κ q).2) m).2 x) := by
  induction m using List.reverseRecOn with
  | nil => simp [runOn]
  | append_singleton m y ih =>
    have h1 : runListK nbr (δ₀ d) κ (q ++ (m ++ [y]))
        = toppleK nbr κ (runListK nbr (δ₀ d) κ (q ++ m)) y := by
      simp only [runListK, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h2 : ∀ (η : Site d → Option ℕ) s, runOn η s (m ++ [y])
        = toppleK nbr (envOf s) (runOn η s m) y := by
      intro η s
      simp only [runOn, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [h1, h2, ih]
    refine Prod.ext rfl ?_
    funext x
    simp only [toppleK, Function.update_apply]
    split_ifs with h
    · subst h; omega
    · rfl

private lemma legal_append_iff (κ : KEnv d) (q m : List (Site d)) :
    LegalK nbr (δ₀ d) κ (q ++ m) ↔ LegalK nbr (δ₀ d) κ q ∧
      ∀ (k : ℕ) (h : k < m.length),
        0 < actives ((runListK nbr (δ₀ d) κ (q ++ m.take k)).1 m[k]) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.take_append_of_le_length hk.le, List.getElem_append_left hk] at this
    · have := h (q.length + k) (by rw [List.length_append]; omega)
      rw [List.take_length_add_append, List.getElem_append_right (by omega)] at this
      simpa only [Nat.add_sub_cancel_left] using this
  · rintro ⟨h1, h2⟩ k hk
    by_cases hq : k < q.length
    · rw [List.take_append_of_le_length hq.le, List.getElem_append_left hq]
      exact h1 k hq
    · obtain ⟨i, rfl⟩ : ∃ i, k = q.length + i := ⟨k - q.length, by omega⟩
      rw [List.length_append] at hk
      rw [List.take_length_add_append, List.getElem_append_right (by omega)]
      simpa only [Nat.add_sub_cancel_left] using h2 i (by omega)

private lemma legal_ext (κ : KEnv d) (H : Set (Site d)) (q : List (Site d))
    (hq : LegalK nbr (δ₀ d) κ q) : LegalK nbr (δ₀ d) κ (relExt H κ q) := by
  unfold relExt
  split_ifs with h
  · exact (legal_append_iff κ _ _).2
      ⟨hq, fun k hk => lt_of_le_of_lt (Nat.zero_le _) (h.choose_spec.1 k hk)⟩
  · exact hq

private lemma legal_relList (κ : KEnv d) (v : Site d) (j : ℕ) :
    LegalK nbr (δ₀ d) κ (relList v κ j) := by
  induction j with
  | zero =>
    rw [relList]
    exact legal_ext κ _ _ (fun k hk => by simp at hk)
  | succ j ih =>
    rw [relList]
    split_ifs with h
    · refine legal_ext κ _ _ ((legal_append_iff κ _ _).2 ⟨ih, fun k hk => ?_⟩)
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      simpa using h
    · exact ih

private lemma useK_congr (x y : Site d) (ins : Instr d) (keep : Bool)
    {η η' : Site d → Option ℕ} (hx : η x = η' x) (hy : η y = η' y) :
    useK nbr x ins keep η y = useK nbr x ins keep η' y := by
  cases ins with
  | none =>
    simp only [useK, Function.update_apply]
    split_ifs <;> simp_all
  | some e =>
    cases keep
    · simp only [useK, Function.update_apply, Bool.false_eq_true, ite_false]
      split_ifs <;> simp_all
    · simp only [useK, Function.update_apply, ite_true]
      split_ifs <;> simp_all

private lemma measurable_runOn (m : List (Site d)) :
    letI : MeasurableSpace (Option ℕ) := ⊤
    (∀ y, Measurable fun w : (Site d → Option ℕ) ×
        ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) => (runOn w.1 w.2 m).1 y) ∧
    (∀ y, Measurable fun w : (Site d → Option ℕ) ×
        ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) => (runOn w.1 w.2 m).2 y) := by
  let : MeasurableSpace (Option ℕ) := ⊤
  induction m using List.reverseRecOn with
  | nil =>
    exact ⟨fun y => (measurable_pi_apply y).comp measurable_fst, fun y => measurable_const⟩
  | append_singleton m x ih =>
    obtain ⟨h1, h2⟩ := ih
    have hstep : ∀ (η : Site d → Option ℕ) s, runOn η s (m ++ [x])
        = toppleK nbr (envOf s) (runOn η s m) x := by
      intro η s
      simp only [runOn, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hins : Measurable fun w : (Site d → Option ℕ) ×
        ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) =>
          w.2.1 x ((runOn w.1 w.2 m).2 x) := by
      have h : Measurable fun t : ℕ × ((Site d → Option ℕ) ×
          ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))) => t.2.2.1 x t.1 :=
        measurable_from_prod_countable_right fun n =>
          (measurable_pi_apply n).comp ((measurable_pi_apply x).comp
            (measurable_fst.comp measurable_snd))
      exact h.comp ((h2 x).prodMk measurable_id)
    have hkeep : Measurable fun w : (Site d → Option ℕ) ×
        ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) =>
          w.2.2 x ((runOn w.1 w.2 m).2 x) := by
      have h : Measurable fun t : ℕ × ((Site d → Option ℕ) ×
          ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))) => t.2.2.2 x t.1 :=
        measurable_from_prod_countable_right fun n =>
          (measurable_pi_apply n).comp ((measurable_pi_apply x).comp
            (measurable_snd.comp measurable_snd))
      exact h.comp ((h2 x).prodMk measurable_id)
    refine ⟨fun y => ?_, fun y => ?_⟩
    · let F : Instr d × Bool × Option ℕ × Option ℕ → Option ℕ := fun t =>
        useK nbr x t.1 t.2.1 (fun z => if z = x then t.2.2.1 else t.2.2.2) y
      have hF : Measurable F := measurable_of_countable F
      have h := hF.comp (hins.prodMk (hkeep.prodMk ((h1 x).prodMk (h1 y))))
      refine (congrArg Measurable (funext fun w => ?_)).mp h
      rw [hstep]
      refine useK_congr x y _ _ (by simp) ?_
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
    · simp only [hstep, toppleK, Function.update_apply]
      by_cases hyx : y = x
      · simp only [hyx, ite_true]
        exact (measurable_of_countable fun n : ℕ => n + 1).comp (h2 x)
      · simp only [hyx, ite_false]
        exact h2 y

/-- The past after `j` releases together with the unused stacks. -/
private noncomputable def Φ (v : Site d) (j : ℕ) (κ : KEnv d) :=
  (kPast v κ j, kShift κ (relCount v κ j))

private def retSet (v : Site d) (S : Set (Site d)) :
    Set ((((Site d → Option ℕ) × (Site d → ℕ)) × (Site d → Bool) ×
      (Site d → ℕ → Option (Instr d × Bool))) ×
        ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))) :=
  {z | ∃ l : List (Site d), (∀ x ∈ l, x ∈ S) ∧
    (∀ (k : ℕ) (h : k < (v :: l).length),
      0 < actives ((runOn z.1.1.1 z.2 ((v :: l).take k)).1 (v :: l)[k])) ∧
    0 < actives ((runOn z.1.1.1 z.2 (v :: l)).1 v)}

private lemma retAt_iff (v : Site d) (j : ℕ) (S : Set (Site d)) (κ : KEnv d) :
    RetAt v j S κ ↔ Φ v j κ ∈ retSet v S := by
  refine exists_congr fun l => and_congr_right fun _ => ?_
  rw [legal_append_iff, and_iff_right (legal_relList κ v j)]
  simp only [run_append_shift]
  rfl

private lemma measurableSet_retSet (v : Site d) (S : Set (Site d)) :
    letI : MeasurableSpace (Option ℕ) := ⊤
    letI : MeasurableSpace (Option (Instr d × Bool)) := ⊤
    MeasurableSet (retSet v S) := by
  let : MeasurableSpace (Option ℕ) := ⊤
  let : MeasurableSpace (Option (Instr d × Bool)) := ⊤
  have hpos : ∀ (m : List (Site d)) (y : Site d), MeasurableSet
      {z : (((Site d → Option ℕ) × (Site d → ℕ)) × (Site d → Bool) ×
        (Site d → ℕ → Option (Instr d × Bool))) ×
          ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) |
        0 < actives ((runOn z.1.1.1 z.2 m).1 y)} := by
    intro m y
    have hf : Measurable fun z : (((Site d → Option ℕ) × (Site d → ℕ)) × (Site d → Bool) ×
        (Site d → ℕ → Option (Instr d × Bool))) ×
          ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) => (z.1.1.1, z.2) :=
      (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
    have ht : MeasurableSet {o : Option ℕ | 0 < actives o} := trivial
    exact ht.preimage (((measurable_runOn m).1 y).comp hf)
  have hall : ∀ m : List (Site d), MeasurableSet
      {z : (((Site d → Option ℕ) × (Site d → ℕ)) × (Site d → Bool) ×
        (Site d → ℕ → Option (Instr d × Bool))) ×
          ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) |
        ∀ (k : ℕ) (h : k < m.length), 0 < actives ((runOn z.1.1.1 z.2 (m.take k)).1 m[k])} := by
    intro m
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun h => hpos _ _
  unfold retSet
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun l => ?_
  exact (MeasurableSet.const _).inter ((hall (v :: l)).inter (hpos _ _))

end RetMeas

open RetMeas in
theorem RetMeasStmt_holds : RetMeasStmt := by
  intro _ _ hF d lam r p hd hlam hr hp hW v
  let : MeasurableSpace (Option ℕ) := ⊤
  let : MeasurableSpace (Option (Instr d × Bool)) := ⊤
  have hΦ : ∀ j, NullMeasurable (RetMeas.Φ v j) (lawK d lam r p) := fun j =>
    (hF d lam r p hd hlam hr hp hW v j).1.nullMeasurable
  have hheld : ∀ j, NullMeasurableSet {κ : KEnv d | Held v j κ} (lawK d lam r p) := by
    intro j
    have ht : MeasurableSet {o : Option ℕ | 0 < actives o} := trivial
    exact hΦ j (ht.preimage ((measurable_pi_apply v).comp
      (measurable_fst.comp (measurable_fst.comp measurable_fst))))
  have hret : ∀ j S, NullMeasurableSet {κ : KEnv d | RetAt v j S κ} (lawK d lam r p) := by
    intro j S
    have h : {κ : KEnv d | RetAt v j S κ} = RetMeas.Φ v j ⁻¹' RetMeas.retSet v S := by
      ext κ
      exact RetMeas.retAt_iff v j S κ
    rw [h]
    exact hΦ j (RetMeas.measurableSet_retSet v S)
  refine ⟨fun j => ⟨hheld j, ?_⟩, ?_, ?_⟩
  · have h : {κ : KEnv d | TwoRet v j κ}
        = {κ | Held v j κ} ∩ ⋃ e, {κ | RetAt v j {nbr v e} κ} := by
      ext κ
      simp [TwoRet]
    rw [h]
    exact (hheld j).inter (NullMeasurableSet.iUnion fun e => hret j _)
  · have h : {κ : KEnv d | SameRet v κ}
        = {κ | Held v 0 κ} ∩ ⋃ e, ⋃ f, ⋃ (_ : nbr (nbr v e) f ≠ v),
            {κ | RetAt v 0 {nbr v e, nbr (nbr v e) f} κ} := by
      ext κ
      simp [SameRet]
    rw [h]
    exact (hheld 0).inter (NullMeasurableSet.iUnion fun e => NullMeasurableSet.iUnion fun f =>
      NullMeasurableSet.iUnion fun _ => hret 0 _)
  · have h : {κ : KEnv d | ShortRet v κ}
        = {κ | Held v 0 κ} ∩ ⋃ S : Finset (Site d), ⋃ (_ : S.card ≤ 3), ⋃ (_ : v ∉ S),
            {κ | RetAt v 0 (S : Set (Site d)) κ} := by
      ext κ
      simp only [ShortRet, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    rw [h]
    exact (hheld 0).inter (NullMeasurableSet.iUnion fun S => NullMeasurableSet.iUnion fun _ =>
      NullMeasurableSet.iUnion fun _ => hret 0 _)

end ArwHighDim.Seeded

#print axioms ArwHighDim.Seeded.RetMeasStmt_holds
