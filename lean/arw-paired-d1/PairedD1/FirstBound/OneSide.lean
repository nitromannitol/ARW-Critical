/-
The one-sided comparison of the two responses of an interval with those of its first and of its
last `r` sites (lines 503-512 of the source). It uses only that the least solution is monotone in
the inputs and that it restricts to subintervals.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

namespace ArwHyper

private lemma P1_OneSide_left (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    (outS h ω u m a c).1 = cutL h ω u m a c 0 := by
  unfold outS cutL
  by_cases hm : 0 < m
  · rw [dite_eq_left hm, dite_eq_left hm]
    simp
  · rw [dite_eq_right hm, dite_eq_right hm]

private lemma P1_OneSide_right (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    (outS h ω u m a c).2 = cutR h ω u m a c m := by
  unfold outS cutR
  rcases m with _ | m
  · simp
  · rw [dite_eq_left (Nat.succ_pos m), ite_eq_right (Nat.succ_ne_zero m),
      dite_eq_left (show m + 1 - 1 < m + 1 by omega)]

theorem P1_OneSide_holds : P1_OneSide := by
  intro mono restrict ω hω h u n r a a' c c' hr haa hcc
  have outMono : ∀ (u : ℤ) (m : ℕ) (a a' c c' : ℤ), a ≤ a' → c ≤ c' →
      (outS h ω u m a c).1 ≤ (outS h ω u m a' c').1 ∧
        (outS h ω u m a c).2 ≤ (outS h ω u m a' c').2 := by
    intro u m a a' c c' ha hc
    simp only [P1_OneSide_left, P1_OneSide_right]
    exact ⟨(mono ω hω h u m a a' c c' ha hc 0 (Nat.zero_le _)).2,
      (mono ω hω h u m a a' c c' ha hc m le_rfl).1⟩
  have left : ∀ a c : ℤ, outS h ω u r a (cutL h ω u n a c r)
      = ((outS h ω u n a c).1, cutR h ω u n a c r) := by
    intro a c
    have H := restrict ω hω h u n a c 0 r (Nat.zero_le _) hr
    have h0 : cutR h ω u n a c 0 = a := ite_eq_left rfl
    rw [h0, Nat.cast_zero, add_zero, Nat.sub_zero] at H
    rw [P1_OneSide_left h ω u n]
    exact H
  have right : ∀ a c : ℤ, outS h ω (u + (n - r : ℕ)) r (cutR h ω u n a c (n - r)) c
      = (cutL h ω u n a c (n - r), (outS h ω u n a c).2) := by
    intro a c
    have H := restrict ω hω h u n a c (n - r) n (Nat.sub_le _ _) le_rfl
    have hn : cutL h ω u n a c n = c := dite_eq_right (lt_irrefl _)
    rw [hn, Nat.sub_sub_self hr] at H
    rw [P1_OneSide_right h ω u n]
    exact H
  constructor
  · intro v hv
    have hv' : v = cutL h ω u n a c r ∨ v = cutL h ω u n a' c' r := by simpa using hv
    have hm : cutL h ω u n a c r ≤ cutL h ω u n a' c' r :=
      (mono ω hω h u n a a' c c' haa hcc r hr).2
    have key : (outS h ω u r a' v).1 - (outS h ω u r a v).1
        ≤ (outS h ω u n a' c').1 - (outS h ω u n a c).1 := by
      rcases hv' with rfl | rfl
      · have h1 := (outMono u r a' a' _ _ le_rfl hm).1
        rw [left a' c'] at h1
        rw [left a c]
        dsimp only at h1 ⊢
        omega
      · have h1 := (outMono u r a a _ _ le_rfl hm).1
        rw [left a c] at h1
        rw [left a' c']
        dsimp only at h1 ⊢
        omega
    have key' := (Int.cast_le (R := ℝ)).2 key
    simp only [respS]
    push_cast at key' ⊢
    linarith
  · intro v hv
    have hv' : v = cutR h ω u n a c (n - r) ∨ v = cutR h ω u n a' c' (n - r) := by simpa using hv
    have hm : cutR h ω u n a c (n - r) ≤ cutR h ω u n a' c' (n - r) :=
      (mono ω hω h u n a a' c c' haa hcc (n - r) (Nat.sub_le _ _)).1
    have key : (outS h ω (u + (n - r : ℕ)) r v c').2 - (outS h ω (u + (n - r : ℕ)) r v c).2
        ≤ (outS h ω u n a' c').2 - (outS h ω u n a c).2 := by
      rcases hv' with rfl | rfl
      · have h1 := (outMono (u + (n - r : ℕ)) r _ _ c' c' hm le_rfl).2
        rw [right a' c'] at h1
        rw [right a c]
        dsimp only at h1 ⊢
        omega
      · have h1 := (outMono (u + (n - r : ℕ)) r _ _ c c hm le_rfl).2
        rw [right a c] at h1
        rw [right a' c']
        dsimp only at h1 ⊢
        omega
    have key' := (Int.cast_le (R := ℝ)).2 key
    simp only [respS]
    push_cast at key' ⊢
    linarith

end ArwHyper

#print axioms ArwHyper.P1_OneSide_holds
