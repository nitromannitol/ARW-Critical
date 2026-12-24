import HighDimSeeded.Proofs.Shared.RetReduce

/-!
Returns after a release, by least action: if some legal continuation brings a particle back to
the held site, so does the chosen one.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded

namespace HeldRet

variable {d : ℕ} {κ : KEnv d}

lemma nbr_ne_self (x : Site d) (e : Fin d × Bool) : nbr x e ≠ x := by
  intro h
  have := congrFun h e.1
  simp only [nbr, Function.update_self] at this
  split_ifs at this <;> omega

/-- A legal continuation of a legal list, in which `x` is toppled only above `n x`. -/
private def Ext (κ : KEnv d) (n : Site d → ℕ) (q l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (hk : k < l.length),
    n l[k] < actives ((runListK nbr (δ₀ d) κ (q ++ l.take k)).1 l[k])

private lemma relExt_spec (hB : WalkBounded κ) (H : Set (Site d)) {q : List (Site d)}
    (hq : LegalK nbr (δ₀ d) κ q) :
    ∃ l, relExt H κ q = q ++ l ∧ Ext κ (keepsW H) q l ∧
      ∀ x, actives ((runListK nbr (δ₀ d) κ (q ++ l)).1 x) ≤ keepsW H x := by
  have h : ∃ l : List (Site d),
      (∀ (k : ℕ) (hk : k < l.length),
        keepsW H l[k] < actives ((runListK nbr (δ₀ d) κ (q ++ l.take k)).1 l[k])) ∧
      (∀ x, actives ((runListK nbr (δ₀ d) κ (q ++ l)).1 x) ≤ keepsW H x) :=
    by
      obtain ⟨N, hN⟩ := hB
      exact RunK.exists_ext (keepsW H) N hN q hq
  refine ⟨h.choose, ?_, h.choose_spec.1, h.choose_spec.2⟩
  unfold relExt
  exact dite_eq_left h

/-- Toppling a site does not take the last active particle from a held site. -/
private lemma topple_keeps {v y : Site d} (s : (Site d → Option ℕ) × (Site d → ℕ))
    (hv : 0 < actives (s.1 v)) (hy : y = v → 1 < actives (s.1 v)) :
    0 < actives ((toppleK nbr κ s y).1 v) := by
  have harr : ∀ t : Option ℕ, 0 < actives (arrive t) := fun t => by
    rcases t with _ | n
    · simp [arrive, actives]
    · simp [arrive, actives]
  simp only [toppleK]
  cases κ.1.2 y (s.2 y) with
  | none =>
    simp only [useK]
    by_cases h : y = v
    · subst h
      have h1 := hy rfl
      obtain ⟨a, ha⟩ : ∃ a, s.1 y = some (a + 2) := by
        cases hc : s.1 y with
        | none => simp [hc, actives] at h1
        | some m =>
          simp only [hc, actives, Option.getD_some] at h1
          exact ⟨m - 2, congrArg some (by omega)⟩
      simp [ha, sleepTry, actives]
    · rwa [Function.update_of_ne (Ne.symm h)]
  | some e =>
    have h0 : 0 < actives
        (Function.update s.1 y (some (actives (s.1 y) - 1)) v) := by
      by_cases h : y = v
      · subst h
        rw [Function.update_self]
        have := hy rfl
        simp only [actives, Option.getD_some] at this ⊢
        omega
      · rwa [Function.update_of_ne (Ne.symm h)]
    simp only [useK]
    split
    · rw [Function.update_apply]
      split
      · exact harr _
      · exact h0
    · exact h0

private lemma keeps {v : Site d} {q l : List (Site d)} (hl : Ext κ (keepsW {v}) q l)
    (hv : 0 < actives ((runListK nbr (δ₀ d) κ q).1 v)) :
    0 < actives ((runListK nbr (δ₀ d) κ (q ++ l)).1 v) := by
  induction l using List.reverseRecOn with
  | nil => simpa using hv
  | append_singleton l y ih =>
    have h1 : Ext κ (keepsW {v}) q l := fun k hk => by
      have := hl k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    have h2 := hl l.length (by simp)
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
      List.take_left] at h2
    rw [← List.append_assoc, RunK.run_snoc]
    refine topple_keeps _ (ih h1) fun h => ?_
    subst h
    simpa [keepsW] using h2

lemma held_prev {v : Site d} {j : ℕ} (h : Held v (j + 1) κ) : Held v j κ := by
  by_contra h0
  have eq1 : relList v κ (j + 1) = relList v κ j := ite_eq_right h0
  unfold Held at h h0
  rw [eq1] at h
  exact h0 h

/-- A return along any legal list is seen by the chosen lists (least action). -/
lemma held_next (least : LeastWStmt) (hB : WalkBounded κ) {v : Site d} {j : ℕ}
    {S : Set (Site d)} (h0 : Held v j κ) (hr : RetAt v j S κ) : Held v (j + 1) κ := by
  obtain ⟨l, -, hleg, hact⟩ := hr
  obtain ⟨q0leg, -⟩ := RetReduce.relList_spec hB v j
  unfold Held at h0
  have q0v := RunK.legalK_snoc q0leg h0
  obtain ⟨h, e1, x1, st⟩ := relExt_spec hB {v} q0v
  have eq1 : relList v κ (j + 1) = relList v κ j ++ [v] ++ h := by
    rw [← e1]
    exact ite_eq_left h0
  unfold Held
  rw [eq1]
  generalize relList v κ j = l0 at hleg hact q0v x1 st ⊢
  by_contra hnot
  have hzero : actives ((runListK nbr (δ₀ d) κ (l0 ++ [v] ++ h)).1 v) = 0 := by omega
  have hv : v ∉ h := by
    intro hm
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 hm
    have h1 := x1 k hk
    rw [hkv] at h1
    have hrest : Ext κ (keepsW {v}) (l0 ++ [v] ++ h.take k) (h.drop k) := by
      intro j hj
      rw [List.length_drop] at hj
      have := x1 (k + j) (by omega)
      rw [List.getElem_drop, List.append_assoc (l0 ++ [v]), ← List.take_add]
      exact this
    have := keeps hrest (lt_of_le_of_lt (Nat.zero_le _) h1)
    rw [List.append_assoc (l0 ++ [v]), List.take_append_drop] at this
    omega
  have q1W : LegalW nbr Set.univ ∅ (δ₀ d) κ (l0 ++ [v] ++ h) := by
    intro k hk
    refine ⟨Set.mem_univ _, ?_⟩
    have := RunK.legalK_append q0v (fun k hk => lt_of_le_of_lt (Nat.zero_le _) (x1 k hk)) k hk
    simpa [keepsW] using this
  have q1S : StableW nbr Set.univ ∅ (δ₀ d) κ (l0 ++ [v] ++ h) := by
    intro x _
    have : actives ((runListK nbr (δ₀ d) κ (l0 ++ [v] ++ h)).1 x) ≤ 0 := by
      by_cases hx : x = v
      · rw [hx, hzero]
      · simpa [keepsW, hx] using st x
    simpa [keepsW] using this
  have lW : LegalW nbr Set.univ ∅ (δ₀ d) κ (l0 ++ v :: l ++ [v]) := by
    intro k hk
    refine ⟨Set.mem_univ _, ?_⟩
    have := RunK.legalK_snoc hleg hact k hk
    simpa [keepsW] using this
  have := (least (Site d) d nbr Set.univ ∅ (δ₀ d) κ _ q1W q1S).1 _ lW v
  simp only [List.count_append, List.count_cons_self, List.count_nil,
    List.count_eq_zero_of_not_mem hv] at this
  omega

lemma split_real {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (P Q : α → Prop) (hQ : NullMeasurableSet {x | Q x} μ) :
    μ.real {x | P x} = μ.real {x | P x ∧ Q x} + μ.real {x | P x ∧ ¬Q x} := by
  simp only [measureReal_def]
  rw [← measure_inter_add_sdiff₀ {x | P x} hQ,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rfl

end HeldRet

end ArwHighDim.Seeded
