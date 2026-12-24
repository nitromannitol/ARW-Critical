import FinalRotorPaths.RowsPaths

/-!
# A circuit of the second flow traps a set of sites

The statement `rowP4`. On the turned lattice a step of the original lattice is the diagonal of one
face, the face to the left of the turned step one quarter turn before it. The set is that of the sites on the circuit
together with those of winding number one. At a site on the circuit the top arrow is the diagonal of the face to the
left of the outgoing step; at a site inside all four faces are inside.
-/

set_option autoImplicit false

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

private theorem diagVertex_injective : Function.Injective diagVertex := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [diagVertex] at h0 h1
  funext i
  fin_cases i <;> simp <;> omega

private theorem diagVertex_add_nsmul (y s : Z2) (t : ℕ) : diagVertex (y + t • s) = diagVertex y + t • diagVertex s := by
  funext i
  fin_cases i <;> simp [diagVertex] <;> ring

/-- A step of the original lattice on the turned lattice. -/
private theorem diagVertex_add_step (y : Z2) (e : Fin 4) :
    diagVertex (y + step e) = diagVertex y + step (e - 1) + step (e - 1 + 1) := by
  have h : ∀ e : Fin 4, diagVertex (step e) = step (e - 1) + step (e - 1 + 1) := by decide
  have add : ∀ a b : Z2, diagVertex (a + b) = diagVertex a + diagVertex b := by
    intro a b
    funext i
    fin_cases i <;> simp [diagVertex] <;> ring
  rw [add, h, add_assoc]

/-- Opposite corners of one face. -/
private theorem face_diag (v : Z2) (a : Fin 4) : Loop.face (v + step a + step (a + 1)) (a + 2) = Loop.face v a := by
  have h : a + 2 = a + 1 + 1 := by
    rw [add_assoc]
    rfl
  rw [h, Loop.face_step, Loop.face_step]

variable {m : ℕ} (l : Loop m) [NeZero m]

/-- Opposite corners of a face, both off the circuit, have the same winding number. -/
private theorem wind_diag (v : Z2) (a : Fin 4) (hv : ∀ k, l.x k ≠ v) (hz : ∀ k, l.x k ≠ v + step a + step (a + 1)) :
    l.wind (v + step a + step (a + 1)) = l.wind v := by
  rw [← l.wind_off _ hz (a + 2), face_diag, l.wind_off _ hv]

/-- From a vertex of nonzero winding number every diagonal ray meets the circuit. -/
private theorem ray_meets {p q v : Z2} (hmem : ∀ k, l.x k ∈ Set.Icc p q) (hv : l.wind v ≠ 0)
    (a : Fin 4) : ∃ (t : ℕ) (k : ZMod m), l.x k = v + t • (step a + step (a + 1)) := by
  by_contra h
  push Not at h
  have const : ∀ t : ℕ, l.wind (v + t • (step a + step (a + 1))) = l.wind v := by
    intro t
    induction t with
    | zero => rw [zero_smul, add_zero]
    | succ t ih =>
      have e : v + (t + 1) • (step a + step (a + 1))
          = v + t • (step a + step (a + 1)) + step a + step (a + 1) := by
        rw [succ_nsmul]
        abel
      rw [e, wind_diag l _ a (fun k => h t k) (fun k => e ▸ h (t + 1) k), ih]
  have key : ∀ a : Fin 4, (step a + step (a + 1) : Z2) 0 = 1 ∨ (step a + step (a + 1) : Z2) 0 = -1 := by decide
  set t : ℕ := (q 0 - p 0).toNat + 1 with ht
  have far := l.wind_box hmem (f := v + t • (step a + step (a + 1))) (by rw [const]; exact hv)
  have near := l.wind_box hmem hv
  have f1 : p 0 ≤ v 0 + t • (step a + step (a + 1) : Z2) 0 := far.1 0
  have f2 : v 0 + t • (step a + step (a + 1) : Z2) 0 ≤ q 0 := far.2 0
  have n1 : p 0 ≤ v 0 := near.1 0
  have n2 : v 0 ≤ q 0 := near.2 0
  rcases key a with hs | hs <;> rw [hs, nsmul_eq_mul] at f1 f2 <;> omega

theorem rowP4_holds : rowP4 := by
  intro u w m l hl
  have : NeZero m := ⟨by have := l.three; omega⟩
  obtain ⟨p, hp⟩ := (Set.finite_range l.x).bddBelow
  obtain ⟨q, hq⟩ := (Set.finite_range l.x).bddAbove
  have hmem : ∀ k, l.x k ∈ Set.Icc p q := fun k => ⟨hp ⟨k, rfl⟩, hq ⟨k, rfl⟩⟩
  refine ⟨{y | (∃ k, l.x k = diagVertex y) ∨ l.wind (diagVertex y) = 1}, ?_, ?_, ?_, ?_⟩
  · refine Set.Finite.subset
      (((Set.finite_range l.x).union (Set.finite_Icc p q)).preimage diagVertex_injective.injOn) ?_
    rintro y (h | h)
    · exact Or.inl h
    · exact Or.inr (l.wind_box hmem (by omega))
  · -- one of the first two vertices of the circuit is a vertex of the original lattice
    obtain ⟨k, hk⟩ : ∃ k, Even (l.x k 0 + l.x k 1) := by
      rcases Int.even_or_odd (l.x 0 0 + l.x 0 1) with h | h
      · exact ⟨0, h⟩
      · refine ⟨0 + 1, ?_⟩
        rw [l.next, l.east]
        have e : (l.x 0 + step 0) 0 + (l.x 0 + step 0) 1 = l.x 0 0 + l.x 0 1 + 1 := by
          simp [step]
          ring
        rw [e]
        exact h.add_one
    obtain ⟨c, hc⟩ := hk
    refine ⟨![c - l.x k 1, c], Or.inl ⟨k, ?_⟩⟩
    funext i
    fin_cases i <;> simp [diagVertex]
    omega
  · intro y hy
    have hT : diagVertex (topSite u y)
        = diagVertex y + step (topDir (u y) - 1) + step (topDir (u y) - 1 + 1) :=
      diagVertex_add_step y _
    change (∃ k, l.x k = diagVertex (topSite u y)) ∨ l.wind (diagVertex (topSite u y)) = 1
    by_cases hon : ∃ k, l.x k = diagVertex (topSite u y)
    · exact Or.inl hon
    refine Or.inr ?_
    push Not at hon
    have left : l.wind (Loop.face (diagVertex y) (topDir (u y) - 1)) = 1 := by
      by_cases hc : ∃ k, l.x k = diagVertex y
      · obtain ⟨j, hj⟩ := hc
        rw [← hj, ← (hl.1 j y hj).2, l.wind_left, l.wind_right, zero_add]
      · have hw : l.wind (diagVertex y) = 1 := hy.resolve_left hc
        push Not at hc
        rw [l.wind_off _ hc, hw]
    rw [hT] at hon ⊢
    rw [← l.wind_off _ hon (topDir (u y) - 1 + 2), face_diag]
    exact left
  · intro y hy
    by_cases hc : ∃ k, l.x k = diagVertex y
    · exact ⟨y, y, hc, hc, rfl, rfl, le_rfl, le_rfl⟩
    have hw : l.wind (diagVertex y) = 1 := hy.resolve_left hc
    have east : diagVertex (step 0) = step 3 + step (3 + 1) := by decide
    have west : diagVertex (step 2) = step 1 + step (1 + 1) := by decide
    obtain ⟨tb, kb, hb⟩ := ray_meets l (v := diagVertex y) hmem (by omega) 3
    obtain ⟨ta, ka, ha⟩ := ray_meets l (v := diagVertex y) hmem (by omega) 1
    refine ⟨y + ta • step 2, y + tb • step 0, ⟨ka, ?_⟩, ⟨kb, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [ha, diagVertex_add_nsmul, west]
    · rw [hb, diagVertex_add_nsmul, east]
    · simp [step]
    · simp [step]
    · simp [step]
    · simp [step]

end FinalRotors

#print axioms FinalRotors.rowP4_holds
