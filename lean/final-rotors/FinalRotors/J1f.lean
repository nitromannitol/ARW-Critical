/- The marks at an interior site of the arc are the marks of the disk lemma. -/
import FinalRotors.J1Aux

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

/-- The sign of a direction. -/
private def sg (d : Fin 4) : ℤ := if d = 0 ∨ d = 1 then 1 else -1

private lemma flowZ_edge (F : Fin 2 → Z2 → ℤ) (v : Z2) (d : Fin 4) :
    flowZ F v d = sg d * F (edgeOf v d).2 (edgeOf v d).1 := by
  fin_cases d <;> simp [flowZ, edgeOf, sg]

private lemma edgeOf_eq_iff (x v : Z2) (d' d : Fin 4) :
    edgeOf x d' = edgeOf v d ↔ (x = v ∧ d' = d) ∨ (x = v + step d ∧ d' = d + 2) := by
  have e0 : ∀ a b : Z2, a - unitStep 0 = b ↔ a = b + unitStep 0 := fun a b => sub_eq_iff_eq_add
  have e1 : ∀ a b : Z2, a - unitStep 1 = b ↔ a = b + unitStep 1 := fun a b => sub_eq_iff_eq_add
  have f0 : ∀ a b : Z2, a = b - unitStep 0 ↔ a = b + -unitStep 0 := fun a b => by rw [sub_eq_add_neg]
  have f1 : ∀ a b : Z2, a = b - unitStep 1 ↔ a = b + -unitStep 1 := fun a b => by rw [sub_eq_add_neg]
  fin_cases d <;> fin_cases d' <;>
    simp [edgeOf, step0_eq, step1_eq, step2_eq, step3_eq, Prod.ext_iff, e0, e1, f0, f1,
      show (0 : Fin 4) + 2 = 2 by decide, show (1 : Fin 4) + 2 = 3 by decide,
      show (2 : Fin 4) + 2 = 0 by decide, show (3 : Fin 4) + 2 = 1 by decide]

private lemma sg_mul (d : Fin 4) : sg d * sg d = 1 ∧ sg d * sg (d + 2) = -1 := by
  fin_cases d <;> decide

private lemma step_back (d : Fin 4) : step d + step (d + 2) = 0 := by
  fin_cases d <;> decide

private lemma flowZ_back (F : Fin 2 → Z2 → ℤ) (v : Z2) (d : Fin 4) :
    flowZ F (v + step d) (d + 2) = -flowZ F v d := by
  have h : edgeOf (v + step d) (d + 2) = edgeOf v d :=
    (edgeOf_eq_iff _ _ _ _).2 (Or.inr ⟨rfl, rfl⟩)
  rw [flowZ_edge, flowZ_edge F v d, h]
  have : sg (d + 2) = -sg d := by fin_cases d <;> decide
  rw [this, neg_mul]

/-- The marks at one vertex, for a circuit that comes in along `i` and leaves along `j`. -/
private lemma marked_iff (i j : Fin 4) (hne : j ≠ i + 2) (C A : Fin 4 → ℝ)
    (hC : ∀ d, C d = (if d = j then 1 else 0) - (if d = i + 2 then 1 else 0)) :
    Marked C A ↔
      (¬ ((A (i + 2) = 0 ∧ A j = 0) ∨ (A (i + 2) = -1 ∧ A j = 1)) ∨
        (j = i ∧ A (j + 1) ≠ 0 ∧ A (j + 3) ≠ 0) ∨
        (j = i - 1 ∧ A (i + 2) = -1 ∧ A (i + 1) = -1 ∧ A i = 1 ∧ A (i - 1) = 1)) := by
  have hj : C j = 1 := by rw [hC, if_pos rfl, if_neg hne, sub_zero]
  have hi : C (i + 2) = -1 := by rw [hC, if_pos rfl, if_neg hne.symm, zero_sub]
  have hsupp : ∀ d, C d ≠ 0 ↔ d = j ∨ d = i + 2 := by
    intro d
    constructor
    · intro h
      by_contra hc
      rw [not_or] at hc
      exact h (by rw [hC, if_neg hc.1, if_neg hc.2, sub_zero])
    · rintro (rfl | rfl)
      · rw [hj]; norm_num
      · rw [hi]; norm_num
  have hex : ∀ P : Fin 4 → Prop, (∃ d, C d ≠ 0 ∧ P d) ↔ P j ∨ P (i + 2) := by
    intro P
    simp only [hsupp]
    constructor
    · rintro ⟨d, rfl | rfl, h⟩
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨j, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr rfl, h⟩
  have h1 : MarkI C A ↔ ¬ ((A (i + 2) = 0 ∧ A j = 0) ∨ (A (i + 2) = -1 ∧ A j = 1)) := by
    unfold MarkI
    rw [hex, hex, hj, hi]
    simp only [ne_eq]
    tauto
  have h2 : MarkII C A ↔ (j = i ∧ A (j + 1) ≠ 0 ∧ A (j + 3) ≠ 0) := by
    unfold MarkII
    rw [hex (fun d => C (d + 2) ≠ 0 ∧ A (d + 1) ≠ 0 ∧ A (d + 3) ≠ 0)]
    simp only [hsupp]
    have k1 : ∀ a : Fin 4, a + 2 ≠ a := by decide
    have k2 : ∀ a b : Fin 4, a + 2 = b + 2 ↔ a = b := by decide
    have k3 : ∀ a b : Fin 4, a ≠ b + 2 → (a + 2 = b + 2 ↔ a = b) := fun a b _ => k2 a b
    have k4 : ∀ a : Fin 4, a + 2 + 2 = a := by decide
    have k5 : ∀ a : Fin 4, a + 2 + 1 = a + 3 := by decide
    have k6 : ∀ a : Fin 4, a + 2 + 3 = a + 1 := by decide
    constructor
    · rintro (⟨h | h, a, b⟩ | ⟨h | h, a, b⟩)
      · exact absurd h (k1 j)
      · exact ⟨(k2 _ _).1 h, a, b⟩
      · rw [k4] at h
        have hji : j = i := h.symm
        subst hji
        rw [k5] at a; rw [k6] at b
        exact ⟨rfl, b, a⟩
      · exact absurd h (k1 _)
    · rintro ⟨h, a, b⟩
      exact Or.inl ⟨Or.inr ((k2 _ _).2 h), a, b⟩
  have h3 : MarkIII C A ↔
      (j = i - 1 ∧ A (i + 2) = -1 ∧ A (i + 1) = -1 ∧ A i = 1 ∧ A (i - 1) = 1) := by
    have k1 : ∀ a : Fin 4, a + 2 + 1 = a - 1 := by decide
    have k2 : ∀ a : Fin 4, a + 2 + 2 = a := by decide
    have k3 : ∀ a : Fin 4, a + 2 + 3 = a + 1 := by decide
    have k4 : ∀ a : Fin 4, a - 1 ≠ a + 2 + 0 ∨ True := fun _ => Or.inr trivial
    constructor
    · rintro ⟨d, c0, c1, a0, a3, a2, a1⟩
      have hd : d = i + 2 := by
        rcases (hsupp d).1 (by rw [c0]; norm_num) with h | h
        · rw [h, hj] at c0; norm_num at c0
        · exact h
      subst hd
      have hj' : j = i - 1 := by
        rcases (hsupp _).1 (by rw [c1]; norm_num) with h | h
        · rw [k1] at h; exact h.symm
        · rw [h, hi] at c1; norm_num at c1
      rw [k3] at a3; rw [k2] at a2; rw [k1] at a1
      exact ⟨hj', a0, a3, a2, a1⟩
    · rintro ⟨h, a0, a3, a2, a1⟩
      refine ⟨i + 2, hi, ?_, a0, ?_, ?_, ?_⟩
      · rw [k1, ← h]; exact hj
      · rwa [k3]
      · rwa [k2]
      · rwa [k1]
  unfold Marked
  rw [h1, h2, h3]
  refine and_iff_right ⟨j, ?_⟩
  rw [hj]; norm_num

theorem j1_marks_holds : j1_marks := by
  intro X hX j hj0 hjn
  set i := X.d (j - 1) with hi
  set o := X.d j with ho
  have hj1 : j - 1 + 1 = j := by omega
  have hstep : X.c j = X.c (j - 1) + step i := by
    have := hX.next (j - 1) (by omega)
    rwa [hj1] at this
  have mem : ∀ k, k ≤ X.n → k ∈ Set.Iic X.n := fun k h => h
  have hne : o ≠ i + 2 := by
    intro h
    have h2 : X.c (j + 1) = X.c (j - 1) := by
      rw [hX.next j hjn, ← ho, h, hstep, add_assoc, step_back, add_zero]
    have := hX.inj (mem (j + 1) (by omega)) (mem (j - 1) (by omega)) h2
    omega
  -- the flow of the arc at the site `c j`
  have hC : ∀ d, flowZ X.C (X.c j) d = (if d = o then 1 else 0) - (if d = i + 2 then 1 else 0) := by
    intro d
    set f : ℕ → ℤ := fun k => if edgeOf (X.c k) (X.d k) = edgeOf (X.c j) d then sg d * sg (X.d k) else 0
      with hf
    have h1 : flowZ X.C (X.c j) d = ∑ k ∈ Finset.range X.n, f k := by
      rw [flowZ_edge]
      unfold DiskData.C
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hf]
      simp only [Prod.mk.eta, mul_ite, mul_zero, sg]
    have hz : ∀ k ∈ Finset.range X.n, k ≠ j ∧ k ≠ j - 1 → f k = 0 := by
      intro k hk ⟨k1, k2⟩
      rw [Finset.mem_range] at hk
      refine if_neg fun h => ?_
      rcases (edgeOf_eq_iff _ _ _ _).1 h with ⟨h, _⟩ | ⟨h, hd⟩
      · exact k1 (hX.inj (mem k hk.le) (mem j hjn.le) h)
      · have : X.c (k + 1) = X.c j := by
          rw [hX.next k hk, h, hd, add_assoc, step_back, add_zero]
        have := hX.inj (mem (k + 1) (by omega)) (mem j hjn.le) this
        omega
    have h2 : ∑ k ∈ Finset.range X.n, f k = f j + f (j - 1) :=
      Finset.sum_eq_add j (j - 1) (by omega) hz
        (fun h => absurd (Finset.mem_range.2 hjn) h)
        (fun h => absurd (Finset.mem_range.2 (by omega)) h)
    have h3 : f j = if d = o then 1 else 0 := by
      by_cases h : d = o
      · rw [if_pos h, hf]
        simp only [← ho, h, if_pos]
        exact (sg_mul _).1
      · rw [if_neg h]
        refine if_neg fun e => ?_
        rcases (edgeOf_eq_iff _ _ _ _).1 e with ⟨_, e⟩ | ⟨e, _⟩
        · exact h e.symm
        · have z : step d = 0 := by simpa using e.symm
          revert z; clear e h h1 h2 hz
          fin_cases d <;> decide
    have h4 : f (j - 1) = if d = i + 2 then -1 else 0 := by
      have k2 : ∀ a : Fin 4, a + 2 + 2 = a := by decide
      by_cases h : d = i + 2
      · have e : edgeOf (X.c (j - 1)) (X.d (j - 1)) = edgeOf (X.c j) d := by
          refine (edgeOf_eq_iff _ _ _ _).2 (Or.inr ⟨?_, ?_⟩)
          · rw [h, hstep, add_assoc, step_back, add_zero]
          · rw [h, k2]
        rw [if_pos h, hf]
        simp only [e, if_true]
        rw [← hi, h]
        have := (sg_mul (i + 2)).2
        rwa [k2] at this
      · rw [if_neg h]
        refine if_neg fun e => ?_
        rcases (edgeOf_eq_iff _ _ _ _).1 e with ⟨e, _⟩ | ⟨_, e⟩
        · have := hX.inj (mem (j - 1) (by omega)) (mem j hjn.le) e
          omega
        · rw [← hi] at e
          exact h (by rw [e, k2])
    rw [h1, h2, h3, h4]
    split_ifs <;> ring
  rw [marked_iff i o hne (fun d => (flowZ X.C (X.c j) d : ℝ)) (fun d => (flowZ X.A (X.c j) d : ℝ))
    (fun d => by rw [hC]; push_cast; rfl)]
  have hin : flowZ X.A (X.c j) (i + 2) = -flowZ X.A (X.c (j - 1)) i := by
    rw [hstep]; exact flowZ_back _ _ _
  unfold DiskData.Mark DiskData.Corner
  rw [← hi, ← ho]
  have c0 : ∀ z : ℤ, ((z : ℝ) = 0 ↔ z = 0) := fun z => Int.cast_eq_zero
  have c1 : ∀ z : ℤ, ((z : ℝ) = 1 ↔ z = 1) := fun z => Int.cast_eq_one
  have cm : ∀ z : ℤ, ((z : ℝ) = -1 ↔ z = -1) := fun z => by
    rw [← Int.cast_one, ← Int.cast_neg, Int.cast_inj]
  simp only [c0, c1, cm, ne_eq, hin, neg_eq_zero, neg_inj]

#print axioms j1_marks_holds

end FinalRotors
