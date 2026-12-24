/-
Whether a site is toppled more than `j` times does not depend on its instruction `j`.
-/
import LongRange.Model.KeepLimitPiece
import LongRange.StageBStrong

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace Forest

/-- A beginning of a legal list is legal. -/
private lemma legal_left (hR : RunPiece) {V : Type} [DecidableEq V] {s : MStacks V} {η : Conf V}
    {l m : List V} (h : TLegal (fun _ => 1) s η (l ++ m)) : TLegal (fun _ => 1) s η l := by
  induction m using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton m a ih =>
    rw [← List.append_assoc] at h
    exact ih (((hR V s η).2.2.1 _ _ a).1 h).1

/-- A list which uses `x` more than `j` times, cut before the use number `j + 1`. -/
private lemma split_at_use {V : Type} [DecidableEq V] (x : V) (j : ℕ) (l : List V)
    (h : j < l.count x) : ∃ l₁ l₂, l = l₁ ++ x :: l₂ ∧ l₁.count x = j := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l a ih =>
    by_cases hj : j < l.count x
    · obtain ⟨l₁, l₂, e, hc⟩ := ih hj
      exact ⟨l₁, l₂ ++ [a], by rw [e]; simp, hc⟩
    · have ha : a = x := by
        by_contra hne
        rw [List.count_append, List.count_singleton] at h
        simp [hne] at h
        omega
      subst ha
      refine ⟨l, [], rfl, ?_⟩
      rw [List.count_append, List.count_singleton_self] at h
      omega

/-- One direction: change the instruction `j` at `x`, and `x` is still toppled more than `j`
times. -/
private lemma lt_odometer_of_agree (hR : RunPiece) {V : Type} [DecidableEq V] (η : Conf V)
    (s s' : MStacks V) (x : V) (j : ℕ) (hs : ∀ y i, ¬(y = x ∧ i = j) → s y i = s' y i)
    (h : (j : ℕ∞) < odometer (fun _ => 1) s η x) :
    (j : ℕ∞) < odometer (fun _ => 1) s' η x := by
  unfold odometer at h ⊢
  obtain ⟨l, h⟩ := lt_iSup_iff.1 h
  obtain ⟨hl, h⟩ := lt_iSup_iff.1 h
  obtain ⟨l₁, l₂, rfl, hc⟩ := split_at_use x j l (Nat.cast_lt.1 h)
  have hx : TLegal (fun _ => 1) s η (l₁ ++ [x]) :=
    legal_left hR (m := l₂) (by simpa using hl)
  have h1 := ((hR V s η).2.2.1 _ l₁ x).1 hx
  have hc' := KeepLimit.run_congr hR s s' η l₁ fun y i hi =>
    hs y i fun ⟨hy, hij⟩ => by subst hy; omega
  have hx' : TLegal (fun _ => 1) s' η (l₁ ++ [x]) :=
    ((hR V s' η).2.2.1 _ l₁ x).2 ⟨hc'.2 h1.1, hc'.1 ▸ h1.2⟩
  refine lt_of_lt_of_le ?_ (le_iSup₂ (l₁ ++ [x]) hx')
  rw [List.count_append, List.count_singleton_self, hc]
  exact_mod_cast Nat.lt_succ_self j

theorem KeptReadPiece_holds : KeptReadPiece := by
  intro hR V _ η s s' x j hs
  exact ⟨lt_odometer_of_agree hR η s s' x j hs,
    lt_odometer_of_agree hR η s' s x j fun y i h => (hs y i h).symm⟩

end Forest
end ArwLongrange
