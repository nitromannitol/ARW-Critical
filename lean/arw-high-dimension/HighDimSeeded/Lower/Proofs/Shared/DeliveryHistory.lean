/-
Which retained jumps have been used: a site `j` is in the list of pending deliveries if and only if
a retained jump into `j` is among the instructions used in the meantime. Any vertex set, any map of
neighbours, any held set.
-/
import HighDimSeeded.Lower.Defs

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- Instruction `i` at `y` is a retained jump into `j`. -/
def Ret (nxt : V → Fin d × Bool → V) (κ : KEnvV V d) (j y : V) (i : ℕ) : Prop :=
  ∃ e, κ.1.2 y i = some e ∧ κ.2 y i = true ∧ nxt y e = j

/-- The counts go from `c` to `c'`, and `j` is in `L` exactly if one of the instructions used on
the way is a retained jump into `j`. -/
def Hist (nxt : V → Fin d × Bool → V) (κ : KEnvV V d) (j : V) (c c' : V → ℕ) (L : List V) : Prop :=
  (∀ y, c y ≤ c' y) ∧ (j ∈ L ↔ ∃ y i, c y ≤ i ∧ i < c' y ∧ Ret nxt κ j y i)

variable {nxt : V → Fin d × Bool → V} {κ : KEnvV V d} {j : V} {H : Set V}

omit [DecidableEq V] in
lemma hist_refl (c : V → ℕ) : Hist nxt κ j c c [] :=
  ⟨fun _ => le_rfl, by
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨y, i, h1, h2, -⟩
    omega⟩

omit [DecidableEq V] in
lemma hist_trans {c c' c'' : V → ℕ} {L M : List V}
    (h : Hist nxt κ j c c' L) (h' : Hist nxt κ j c' c'' M) : Hist nxt κ j c c'' (L ++ M) := by
  refine ⟨fun y => (h.1 y).trans (h'.1 y), ?_⟩
  rw [List.mem_append, h.2, h'.2]
  constructor
  · rintro (⟨y, i, h1, h2, h3⟩ | ⟨y, i, h1, h2, h3⟩)
    · exact ⟨y, i, h1, h2.trans_le (h'.1 y), h3⟩
    · exact ⟨y, i, (h.1 y).trans h1, h2, h3⟩
  · rintro ⟨y, i, h1, h2, h3⟩
    rcases lt_or_ge i (c' y) with h4 | h4
    · exact Or.inl ⟨y, i, h1, h4, h3⟩
    · exact Or.inr ⟨y, i, h4, h2, h3⟩

/-- One instruction. -/
lemma emit_hist (y : V) (q : (Conf V × (V → ℕ)) × List V) :
    ∃ M, (emitW nxt κ y q).2 = q.2 ++ M ∧ Hist nxt κ j q.1.2 (emitW nxt κ y q).1.2 M := by
  have hc : (emitW nxt κ y q).1.2 = Function.update q.1.2 y (q.1.2 y + 1) := by
    unfold emitW
    dsimp only
    cases κ.1.2 y (q.1.2 y) <;> rfl
  refine ⟨if κ.2 y (q.1.2 y) then
    (match κ.1.2 y (q.1.2 y) with | some e => [nxt y e] | none => []) else [], ?_, ?_, ?_⟩
  · unfold emitW
    dsimp only
    cases κ.1.2 y (q.1.2 y) <;> cases κ.2 y (q.1.2 y) <;> simp
  · intro z
    rw [hc]
    by_cases h : z = y
    · subst h
      simp
    · rw [Function.update_of_ne h]
  · rw [hc]
    have key : (∃ z i, q.1.2 z ≤ i ∧ i < Function.update q.1.2 y (q.1.2 y + 1) z
        ∧ Ret nxt κ j z i) ↔ Ret nxt κ j y (q.1.2 y) := by
      constructor
      · rintro ⟨z, i, h1, h2, h3⟩
        by_cases h : z = y
        · subst h
          rw [Function.update_self] at h2
          obtain rfl : i = q.1.2 z := by omega
          exact h3
        · rw [Function.update_of_ne h] at h2
          omega
      · intro h
        exact ⟨y, _, le_rfl, by simp, h⟩
    rw [key]
    unfold Ret
    cases κ.1.2 y (q.1.2 y) <;> cases κ.2 y (q.1.2 y) <;> simp [eq_comm]

/-- Several instructions at one site. -/
lemma iter_hist (y : V) (q : (Conf V × (V → ℕ)) × List V) (m : ℕ) :
    ∃ M, ((emitW nxt κ y)^[m] q).2 = q.2 ++ M
      ∧ Hist nxt κ j q.1.2 ((emitW nxt κ y)^[m] q).1.2 M := by
  induction m with
  | zero => exact ⟨[], (List.append_nil _).symm, hist_refl _⟩
  | succ m ih =>
    obtain ⟨M, h1, h2⟩ := ih
    obtain ⟨N, h3, h4⟩ := emit_hist (nxt := nxt) (κ := κ) (j := j) y ((emitW nxt κ y)^[m] q)
    rw [Function.iterate_succ_apply']
    exact ⟨M ++ N, by rw [h3, h1, List.append_assoc], hist_trans h2 h4⟩

/-- The toppling of one site. -/
lemma local_hist (y : V) (s : Conf V × (V → ℕ)) :
    Hist nxt κ j s.2 (localW nxt κ H y s).1.2 (localW nxt κ H y s).2 := by
  unfold localW
  split_ifs with h
  · obtain ⟨M, h1, h2⟩ := iter_hist (nxt := nxt) (κ := κ) (j := j) y (s, []) (Nat.find h)
    rw [h1]
    exact h2
  · exact hist_refl _

/-- A list of deliveries. -/
lemma fold_hist (l : List V) : ∀ q : (Conf V × (V → ℕ)) × List V,
    ∃ M, (l.foldl (deliverW nxt κ H) q).2 = q.2 ++ M
      ∧ Hist nxt κ j q.1.2 (l.foldl (deliverW nxt κ H) q).1.2 M := by
  induction l with
  | nil => exact fun q => ⟨[], (List.append_nil _).symm, hist_refl _⟩
  | cons y l ih =>
    intro q
    obtain ⟨M, h1, h2⟩ := ih (deliverW nxt κ H q y)
    have h3 := local_hist (nxt := nxt) (κ := κ) (j := j) (H := H) y
      (Function.update q.1.1 y (arrive (q.1.1 y)), q.1.2)
    refine ⟨(localW nxt κ H y (Function.update q.1.1 y (arrive (q.1.1 y)), q.1.2)).2 ++ M,
      ?_, hist_trans h3 h2⟩
    rw [List.foldl_cons, h1, ← List.append_assoc]
    rfl

/-- Levels of deliveries, each delivering the pending list of the one before (`levelW`, `contW`):
`j` is pending at some level `≤ k` exactly if it is at level `0` or a retained jump into `j` has
been used since. -/
lemma cont_hist (q : ℕ → (Conf V × (V → ℕ)) × List V)
    (hq : ∀ k, q (k + 1) = (q k).2.foldl (deliverW nxt κ H) ((q k).1, [])) (k : ℕ) :
    (∃ m ≤ k, j ∈ (q m).2) ↔
      j ∈ (q 0).2 ∨ ∃ y i, (q 0).1.2 y ≤ i ∧ i < (q k).1.2 y ∧ Ret nxt κ j y i := by
  have step : ∀ k, Hist nxt κ j (q k).1.2 (q (k + 1)).1.2 (q (k + 1)).2 := by
    intro k
    obtain ⟨M, h1, h2⟩ := fold_hist (nxt := nxt) (κ := κ) (j := j) (H := H) (q k).2 ((q k).1, [])
    rw [List.nil_append] at h1
    rw [← hq k] at h1 h2
    rw [h1]
    exact h2
  have mono : ∀ k y, (q 0).1.2 y ≤ (q k).1.2 y := by
    intro k y
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans ((step k).1 y)
  induction k with
  | zero =>
    constructor
    · rintro ⟨m, hm, h⟩
      obtain rfl := Nat.le_zero.1 hm
      exact Or.inl h
    · rintro (h | ⟨y, i, h1, h2, -⟩)
      · exact ⟨0, le_rfl, h⟩
      · omega
  | succ k ih =>
    have hs : (∃ m ≤ k + 1, j ∈ (q m).2) ↔ (∃ m ≤ k, j ∈ (q m).2) ∨ j ∈ (q (k + 1)).2 := by
      constructor
      · rintro ⟨m, hm, h⟩
        rcases Nat.le_succ_iff.1 hm with hm | rfl
        · exact Or.inl ⟨m, hm, h⟩
        · exact Or.inr h
      · rintro (⟨m, hm, h⟩ | h)
        · exact ⟨m, hm.trans (Nat.le_succ _), h⟩
        · exact ⟨_, le_rfl, h⟩
    refine hs.trans ((or_congr ih (step k).2).trans (or_assoc.trans (or_congr_right ?_)))
    refine ⟨?_, ?_⟩
    · rintro (⟨y, i, h1, h2, h3⟩ | ⟨y, i, h1, h2, h3⟩)
      · exact ⟨y, i, h1, h2.trans_le ((step k).1 y), h3⟩
      · exact ⟨y, i, (mono k y).trans h1, h2, h3⟩
    · rintro ⟨y, i, h1, h2, h3⟩
      rcases lt_or_ge i ((q k).1.2 y) with h4 | h4
      · exact Or.inl ⟨y, i, h1, h4, h3⟩
      · exact Or.inr ⟨y, i, h4, h2, h3⟩

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.cont_hist
