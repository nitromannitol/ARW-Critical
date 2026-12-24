/-
`WJLegalPiece`: the chosen order of toppling is legal, stays in `S`, and if it ends early nothing
in `S` is active. Everything is proved after an arbitrary prefix `m`: the state is that after `m`
and the unread instructions are `rest ω m`.
-/
import Threshold.WJDefs
import Threshold.RunFacts

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ}

/-- The instructions which are unread after the topplings `m`. -/
def rest (ω : Env d) (m : List (Site d)) : Site d → ℕ → Instr d :=
  fun y j => ω.2 y (m.count y + j)

lemma rest_nil (ω : Env d) : rest ω [] = ω.2 := by
  funext y j
  simp [rest]

lemma shiftAt_rest (ω : Env d) (m : List (Site d)) (x : Site d) :
    shiftAt x (rest ω m) = rest ω (m ++ [x]) := by
  funext y j
  unfold shiftAt rest
  rcases eq_or_ne y x with rfl | h
  · rw [Function.update_self, List.count_append, List.count_singleton_self, add_assoc,
      add_comm 1 j]
  · rw [Function.update_of_ne h, List.count_append, List.count_singleton,
      ite_eq_right (by simpa using h.symm), add_zero]

lemma useInstr_rest (ω : Env d) (m : List (Site d)) (x : Site d) :
    useInstr d x (rest ω m x 0) (runList ω m).1 = (runList ω (m ++ [x])).1 := by
  rw [runList_snoc_fst]
  rfl

lemma pick_some {S : Finset (Site d)} {σ : Site d → Option ℕ} {x : Site d}
    (h : pick S σ = some x) : x ∈ S ∧ 0 < actives (σ x) :=
  Finset.mem_filter.1 (Finset.mem_toList.1 (List.mem_of_mem_head? h))

lemma pick_none {S : Finset (Site d)} {σ : Site d → Option ℕ} (h : pick S σ = none) :
    ∀ x ∈ S, actives (σ x) = 0 := by
  intro x hx
  by_contra c
  have h0 : (S.filter fun x => 0 < actives (σ x)).toList = [] := List.head?_eq_none_iff.1 h
  rw [Finset.toList_eq_nil] at h0
  exact Finset.notMem_empty x (h0 ▸ Finset.mem_filter.2 ⟨hx, Nat.pos_of_ne_zero c⟩)

lemma chosen_length_le (S : Finset (Site d)) (T : ℕ) :
    ∀ σ ξ, (chosen S T σ ξ).length ≤ T := by
  induction T with
  | zero => exact fun σ ξ => Nat.le_refl 0
  | succ T ih =>
    intro σ ξ
    cases h : pick S σ with
    | none => simp [chosen, h]
    | some x => simpa [chosen, h] using ih _ _

lemma chosen_mem (S : Finset (Site d)) (T : ℕ) : ∀ σ ξ, ∀ x ∈ chosen S T σ ξ, x ∈ S := by
  induction T with
  | zero => simp [chosen]
  | succ T ih =>
    intro σ ξ y hy
    cases h : pick S σ with
    | none => simp [chosen, h] at hy
    | some x =>
      simp only [chosen, h, List.mem_cons] at hy
      rcases hy with rfl | hy
      exacts [(pick_some h).1, ih _ _ _ hy]

private lemma chosen_after (ω : Env d) (S : Finset (Site d)) (T : ℕ) :
    ∀ m : List (Site d), LegalFor (fun _ => 1) ω m →
      LegalFor (fun _ => 1) ω (m ++ chosen S T (runList ω m).1 (rest ω m)) ∧
        ((chosen S T (runList ω m).1 (rest ω m)).length < T →
          ∀ x ∈ S,
            actives ((runList ω (m ++ chosen S T (runList ω m).1 (rest ω m))).1 x) = 0) := by
  induction T with
  | zero => exact fun m hm => ⟨by simpa [chosen] using hm, fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ T ih =>
    intro m hm
    cases h : pick S (runList ω m).1 with
    | none =>
      have e : chosen S (T + 1) (runList ω m).1 (rest ω m) = [] := by simp [chosen, h]
      rw [e, List.append_nil]
      exact ⟨hm, fun _ => pick_none h⟩
    | some x =>
      have e : chosen S (T + 1) (runList ω m).1 (rest ω m)
          = x :: chosen S T (runList ω (m ++ [x])).1 (rest ω (m ++ [x])) := by
        simp only [chosen, h]
        rw [useInstr_rest, shiftAt_rest]
      have hm' : LegalFor (fun _ => 1) ω (m ++ [x]) :=
        (legalFor_snoc _ ω m x).2 ⟨hm, Nat.one_le_cast.2 (pick_some h).2⟩
      have h2 := ih (m ++ [x]) hm'
      rw [e, List.append_cons]
      exact ⟨h2.1, fun hlen => h2.2 (Nat.lt_of_succ_lt_succ hlen)⟩

theorem wjLegal_holds : WJLegalPiece := by
  intro d ω S T
  have h := chosen_after ω S T [] (legalFor_nil _ ω)
  have e : (runList ω ([] : List (Site d))).1 = initState ω.1 := rfl
  simp only [List.nil_append, rest_nil, e] at h
  exact ⟨legal_iff_legalFor.2 h.1, chosen_length_le S T _ _, chosen_mem S T _ _, h.2⟩

end ArwThreshold
