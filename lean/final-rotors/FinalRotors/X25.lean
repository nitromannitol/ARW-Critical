/-
Symmetry in final rotors: a path from inside the grid cannot leave it.

If `k` differs from `c` at a vertex whose faces are in `S`, follow the top arrow of `v` (if the value is `1`)
or of `u` (if it is `0`). The directions with a given value form a cyclic interval, so the faces beside the
edges of the path stay in `S`. The path then stays in a finite set, against acyclicity.
-/
import FinalRotors.X1

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

namespace X25

/-- The top arrow is the last departure. -/
private lemma dep_top (m : ℤ) : dep (topDir m) m = dep (topDir m) (m - 1) + 1 := by
  have h : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [topDir, dep, h] <;> omega

private lemma dep_mono (d : Fin 4) {m n : ℤ} (h : m ≤ n) : dep d m ≤ dep d n := by
  unfold dep; omega

private lemma dep_four (d : Fin 4) (m : ℤ) : dep d (m + 4) = dep d m + 1 := by
  unfold dep; omega

/-- With at most one full turn between the two counts, the value in a direction is `0` or `1`. -/
private lemma val_bounds (d : Fin 4) {m n : ℤ} (h : m ≤ n) (h' : n ≤ m + 4) :
    0 ≤ dep d n - dep d m ∧ dep d n - dep d m ≤ 1 := by
  have h1 := dep_mono d h
  have h2 := dep_mono d h'
  rw [dep_four] at h2
  omega

private lemma val_sum (m n : ℤ) : ∑ d : Fin 4, (dep d n - dep d m) = n - m := by
  rw [Finset.sum_sub_distrib, sum_dep, sum_dep]

private lemma dep_vals (m : ℤ) :
    dep 0 m = (m + 3) / 4 ∧ dep 1 m = (m + 0) / 4 ∧ dep 2 m = (m + 1) / 4 ∧ dep 3 m = (m + 2) / 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma top_one (d : Fin 4) {m n : ℤ} (h : m ≤ n) (h' : n ≤ m + 4) (hd : dep d n - dep d m = 1) :
    dep (topDir n) n - dep (topDir n) m = 1 := by
  have hmn : m ≠ n := by rintro rfl; omega
  have h1 := dep_top n
  have h2 := dep_mono (topDir n) (show m ≤ n - 1 by omega)
  have h3 := (val_bounds (topDir n) h h').2
  omega

private lemma top_zero (d : Fin 4) {m n : ℤ} (h : m ≤ n) (h' : n ≤ m + 4) (hd : dep d n - dep d m = 0) :
    dep (topDir m) n - dep (topDir m) m = 0 := by
  have hmn : n ≠ m + 4 := by rintro rfl; rw [dep_four] at hd; omega
  have h1 := dep_top m
  have h2 := dep_mono (topDir m) (show n ≤ m - 1 + 4 by omega)
  rw [dep_four] at h2
  have h3 := dep_mono (topDir m) h
  omega

/-- The directions with a given value are a cyclic interval: two opposite ones have a third beside them. -/
private lemma val_interval (d : Fin 4) {m n b : ℤ} (h : m ≤ n) (h' : n ≤ m + 4)
    (h0 : dep d n - dep d m = b) (h2 : dep (d + 2) n - dep (d + 2) m = b) :
    dep (d + 1) n - dep (d + 1) m = b ∨ dep (d + 3) n - dep (d + 3) m = b := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  obtain ⟨a0, a1, a2, a3⟩ := dep_vals m
  obtain ⟨b0, b1, b2, b3⟩ := dep_vals n
  have e : (1 : Fin 4) + 2 = 3 ∧ (2 : Fin 4) + 2 = 0 ∧ (3 : Fin 4) + 2 = 1 ∧ (1 : Fin 4) + 1 = 2 ∧
      (2 : Fin 4) + 1 = 3 ∧ (3 : Fin 4) + 1 = 0 ∧ (1 : Fin 4) + 3 = 0 ∧ (2 : Fin 4) + 3 = 1 ∧
      (3 : Fin 4) + 3 = 2 := by decide
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := e
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp only [zero_add, e1, e2, e3, e4, e5, e6, e7, e8, e9] at h0 h2 ⊢ <;>
    simp only [a0, a1, a2, a3, b0, b1, b2, b3] at h0 h2 ⊢ <;> omega

/-- Faces around a vertex that agree across the edges of an interval agree on all of them. -/
private lemma faces_interval : ∀ I M : Fin 4 → Bool,
    (∀ d, I d = true → I (d + 2) = true → I (d + 1) = true ∨ I (d + 3) = true) →
    (∀ d, I d = true → M d = M (d - 1)) →
    ∀ d t, I d = true → I t = true → M d = true → M t = true ∧ M (t - 1) = true := by
  decide

private lemma face_rev (x : Z2) (d : Fin 4) : Loop.face (x + step d) (d + 2) = Loop.face x (d - 1) := by
  have h : ∀ d : Fin 4, step d - (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (d + 2)
      = -(![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (d - 1) := by decide
  unfold Loop.face
  rw [add_sub_assoc, h, ← sub_eq_add_neg]

end X25

open X25 in
/-- **A path from inside the grid cannot leave it** (`eq_of_faces`). -/
theorem eq_of_faces_holds : eq_of_faces := by
  classical
  intro u v R c S hS hle hcur hu hv hbd y hy
  have hyR : y ∈ R := hS y 0 (hy 0)
  have key : ∀ d0 : Fin 4, dep d0 (v y) - dep d0 (u y) = c := by
    intro d0
    by_contra hne
    set b := dep d0 (v y) - dep d0 (u y) with hb
    have hb01 : b = 0 ∨ b = 1 := by
      have := val_bounds d0 (hle y hyR).1 (hle y hyR).2
      omega
    -- the counts whose top arrow keeps the value `b`
    set w : Z2 → ℤ := if b = 1 then v else u with hw
    have hac : AcyclicOn w R := by
      rw [hw]; split_ifs
      · exact hv
      · exact hu
    have htop : ∀ x ∈ R, ∀ d, dep d (v x) - dep d (u x) = b →
        dep (topDir (w x)) (v x) - dep (topDir (w x)) (u x) = b := by
      intro x hx d hd
      rcases hb01 with h | h
      · have hwx : w x = u x := by rw [hw, if_neg (by omega)]
        rw [hwx, h]
        exact top_zero d (hle x hx).1 (hle x hx).2 (by omega)
      · have hwx : w x = v x := by rw [hw, if_pos h]
        rw [hwx, h]
        exact top_one d (hle x hx).1 (hle x hx).2 (by omega)
    set V : Set Z2 := {x | x ∈ R ∧ ∃ d : Fin 4, dep d (v x) - dep d (u x) = b ∧
      Loop.face x d ∈ S ∧ Loop.face x (d - 1) ∈ S} with hV
    have hfin : V.Finite := by
      have h : (⋃ q : Fin 4, (fun x => Loop.face x q) ⁻¹' (S : Set Z2)).Finite :=
        Set.finite_iUnion fun q => S.finite_toSet.preimage fun a _ a' _ h => by
          unfold Loop.face at h
          exact sub_left_injective h
      refine h.subset fun x hx => ?_
      obtain ⟨-, d, -, h1, -⟩ := hx
      exact Set.mem_iUnion.2 ⟨d, h1⟩
    have hne' : V.Nonempty := ⟨y, hyR, d0, hb.symm, hy _, hy _⟩
    refine not_acyclicOn_of_closed V hfin hne' (fun x hx => hx.1) (fun x hx => ?_) hac
    obtain ⟨hxR, d, hd, h1, -⟩ := hx
    set t := topDir (w x) with ht
    have htb := htop x hxR d hd
    rw [← ht] at htb
    -- an edge of value `b` does not separate `S` from its complement
    have hsame : ∀ e : Fin 4, dep e (v x) - dep e (u x) = b →
        (Loop.face x e ∈ S ↔ Loop.face x (e - 1) ∈ S) := by
      intro e he
      by_contra hsep
      have hz : x + step e ∈ R := by
        by_cases h : Loop.face x e ∈ S
        · exact hS _ (e + 1) (by rw [Loop.face_step]; exact h)
        · have h' : Loop.face x (e - 1) ∈ S := by tauto
          exact hS _ (e + 2) (by rw [face_rev]; exact h')
      exact hne (he.symm.trans (hbd x hxR e hz hsep))
    have hfaces := faces_interval (fun e => decide (dep e (v x) - dep e (u x) = b))
      (fun e => decide (Loop.face x e ∈ S))
      (fun e h0 h2 => by
        simp only [decide_eq_true_eq] at h0 h2 ⊢
        exact val_interval e (hle x hxR).1 (hle x hxR).2 h0 h2)
      (fun e he => by
        simp only [decide_eq_true_eq] at he
        exact decide_eq_decide.2 (hsame e he))
      d t (decide_eq_true hd) (decide_eq_true htb) (decide_eq_true h1)
    simp only [decide_eq_true_eq] at hfaces
    have hzR : x + step t ∈ R := hS _ (t + 1) (by rw [Loop.face_step]; exact hfaces.1)
    change x + step t ∈ V
    have e1 : ∀ t : Fin 4, t + 2 - 1 = t + 1 := by decide
    refine ⟨hzR, t + 2, ?_, ?_, ?_⟩
    · rw [← hcur x hxR t hzR]
      exact htb
    · rw [face_rev]
      exact hfaces.2
    · rw [e1, Loop.face_step]
      exact hfaces.1
  have h := val_sum (u y) (v y)
  rw [Finset.sum_congr rfl fun d _ => key d] at h
  simp at h
  omega

end FinalRotors

#print axioms FinalRotors.eq_of_faces_holds
