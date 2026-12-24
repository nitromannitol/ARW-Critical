/-
After the weak stabilization a held site which was visited keeps one active particle; every other
site is empty or holds a sleeper (o.116-122).
-/
import HighDimSeeded.Lower.Cuts.Interp

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

section
variable {V : Type} [DecidableEq V] {d : ℕ}

private lemma actives_arrive_pos (o : Option ℕ) : 0 < actives (arrive o) := by
  cases o <;> simp [arrive, actives]

/-- A legal toppling never removes the last active particle of a held site. -/
private lemma topple_keeps (nxt : V → Fin d × Bool → V) (κ : KEnvV V d)
    (s : (V → Option ℕ) × (V → ℕ)) (x y : V) (hx : 0 < actives (s.1 x))
    (hy : x = y → 1 < actives (s.1 y)) : 0 < actives ((toppleK nxt κ s y).1 x) := by
  unfold toppleK useK
  dsimp only
  cases κ.1.2 y (s.2 y) with
  | none =>
    dsimp only
    rw [Function.update_apply]
    split_ifs with h
    · have h1 := hy h
      match hs : s.1 y, h1 with
      | some (k + 2), _ => simp [sleepTry, actives]
    · exact hx
  | some e =>
    have h1 : 0 < actives (Function.update s.1 y (some (actives (s.1 y) - 1)) x) := by
      rw [Function.update_apply]
      split_ifs with h
      · have := hy h
        simp only [actives, Option.getD_some] at this ⊢
        omega
      · exact hx
    dsimp only
    split
    · rw [Function.update_apply]
      split_ifs
      · exact actives_arrive_pos _
      · exact h1
    · exact h1

/-- A held site which had an active particle at some time of a legal list has one at its end. -/
lemma held_keeps (nxt : V → Fin d × Bool → V) (D H : Set V) (α : V →₀ ℕ)
    (κ : KEnvV V d) (l : List V) (hl : LegalW nxt D H α κ l) (x : V) (hx : x ∈ H) (k : ℕ)
    (hk : k ≤ l.length) (h0 : 0 < actives ((runListK nxt α κ (l.take k)).1 x)) :
    0 < actives ((runListK nxt α κ l).1 x) := by
  have key : ∀ m, k ≤ m → m ≤ l.length → 0 < actives ((runListK nxt α κ (l.take m)).1 x) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => h0
    | succ m _ ih =>
      intro hm
      have hm' : m < l.length := hm
      have e : runListK nxt α κ (l.take (m + 1))
          = toppleK nxt κ (runListK nxt α κ (l.take m)) l[m] := by
        rw [List.take_succ_eq_append_getElem hm']
        simp only [runListK, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [e]
      refine topple_keeps nxt κ _ x _ (ih hm'.le) fun h => ?_
      have h1 := (hl m hm').2
      have h2 : keepsW H l[m] = 1 := by
        unfold keepsW
        rw [ite_eq_left (h ▸ hx)]
      omega
  simpa using key l.length hk le_rfl

end

theorem HeldStateStmt_holds : HeldStateStmt := by
  classical
  intro least d n lam r p hd hlam hr hp α S
  filter_upwards [least d n lam r p hd hlam hr hp α S] with κ hκ
  obtain ⟨l, hl, hs, he, -, -, hvis⟩ := hκ
  funext x
  have hstab := hs x (Set.mem_univ x)
  rw [← he] at hstab
  unfold hitState
  split_ifs with h1 h2
  · obtain ⟨hxS, hxv⟩ := (mem_hitE α S κ x).1 h1
    obtain ⟨k, hk, hpos⟩ := (hvis x).1 hxv
    have h3 := held_keeps tstep Set.univ ↑S α κ l hl x (Finset.mem_coe.2 hxS) k hk hpos
    rw [← he] at h3
    have h4 : keepsW (↑S : Set (Torus d n)) x = 1 := by
      unfold keepsW
      rw [ite_eq_left (Finset.mem_coe.2 hxS)]
    have h5 : actives ((holdT α S κ).1 x) = 1 := by omega
    cases h6 : (holdT α S κ).1 x with
    | none => simp [h6, actives] at h5
    | some m =>
      simp only [h6, actives, Option.getD_some] at h5
      rw [h5]
  · simpa [sleepB] using h2
  · have h3 : actives ((holdT α S κ).1 x) = 0 := by
      by_cases hxS : x ∈ S
      · by_contra hne
        refine h1 ((mem_hitE α S κ x).2 ⟨hxS, (hvis x).2 ⟨l.length, le_rfl, ?_⟩⟩)
        rw [List.take_length, ← he]
        exact Nat.pos_of_ne_zero hne
      · have h4 : keepsW (↑S : Set (Torus d n)) x = 0 := by
          unfold keepsW
          rw [ite_eq_right (mt Finset.mem_coe.1 hxS)]
        omega
    cases h6 : (holdT α S κ).1 x with
    | none => exact absurd (by simp [sleepB, h6]) h2
    | some m =>
      simp only [h6, actives, Option.getD_some] at h3
      rw [h3]

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.HeldStateStmt_holds
