/-
The distance of the forest is a distance, and a child is at distance `1` from its parent
(`PropTriStmt`). The triangle inequality comes from two facts on common prefixes: they are no
longer than either address, and two of the three pairs cannot both share more than the third.
-/
import HighDimSeeded.Lower.Cuts.Propag
import HighDimSeeded.Lower.Proofs.Shared.Distg

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower.LowerCut

open Distg

private lemma cpl_le_left (a b : List ℕ) : cpl a b ≤ a.length := by
  induction a generalizing b with
  | nil => simp [cpl]
  | cons x a ih =>
    cases b with
    | nil => simp [cpl]
    | cons y b =>
      simp only [cpl, List.length_cons]
      split_ifs
      · exact Nat.succ_le_succ (ih b)
      · exact Nat.zero_le _

private lemma min_cpl_le (a b c : List ℕ) : min (cpl a b) (cpl b c) ≤ cpl a c := by
  induction a generalizing b c with
  | nil => simp [cpl]
  | cons x a ih =>
    cases b with
    | nil => simp [cpl]
    | cons y b =>
      cases c with
      | nil => simp [cpl]
      | cons z c =>
        by_cases hxy : x = y
        · by_cases hyz : y = z
          · simp only [cpl, ite_eq_left hxy, ite_eq_left hyz, ite_eq_left (hxy.trans hyz)]
            have := ih b c
            omega
          · simp [cpl, hyz]
        · simp [cpl, hxy]

private lemma cpl_append (a l : List ℕ) : cpl a (a ++ l) = a.length := by
  induction a with
  | nil => simp [cpl]
  | cons x a ih => simp [cpl, ih]

theorem PropTriStmt_holds : PropTriStmt := by
  refine ⟨fun a b c => ?_, distg_comm, fun a => ?_, fun a => ?_⟩
  · by_cases hab : a.1 = b.1
    swap
    · have h : distg a b = ⊤ := by
        unfold distg
        rw [ite_eq_right hab]
      rw [h, top_add]
      exact le_top
    by_cases hbc : b.1 = c.1
    swap
    · have h : distg b c = ⊤ := by
        unfold distg
        rw [ite_eq_right hbc]
      rw [h, add_top]
      exact le_top
    rw [distg_of_eq hab, distg_of_eq hbc, distg_of_eq (hab.trans hbc), ← Nat.cast_add,
      Nat.cast_le]
    have h1 := cpl_le_left a.2 b.2
    have h2 := cpl_le_left b.2 a.2
    have h3 := cpl_le_left b.2 c.2
    have h4 := cpl_le_left c.2 b.2
    have h5 := cpl_le_left a.2 c.2
    have h6 := cpl_le_left c.2 a.2
    rw [cpl_comm b.2 a.2] at h2
    rw [cpl_comm c.2 b.2] at h4
    rw [cpl_comm c.2 a.2] at h6
    have h7 := min_cpl_le a.2 b.2 c.2
    omega
  · have h := cpl_append a.2 []
    rw [List.append_nil] at h
    rw [distg_of_eq rfl, h, Nat.sub_self, Nat.add_zero, Nat.cast_zero]
  · rw [distg_of_eq (a := a) (b := (a.1, a.2 ++ [0])) rfl]
    simp [cpl_append]

end ArwHighDim.Seeded.Lower.LowerCut
