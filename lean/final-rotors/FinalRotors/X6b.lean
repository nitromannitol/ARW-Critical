/-
If arrows of the turned field lead arbitrarily far from every face, the field has no counterclockwise circuit.

Let the field be positive along a simple counterclockwise circuit. An arrow of the turned field never crosses an
edge of the circuit from its left to its right, so the winding number of the circuit does not decrease along such
arrows. The face on the left of an edge of the circuit has winding number one, so all that is reached from it has
positive winding number and stays in a box.
-/
import FinalRotors.C

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace X6b

/-- The corners of the unit square, counterclockwise. -/
private def unitCorner : Fin 4 → Z2 := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]

private theorem face_eq (v : Z2) (q : Fin 4) : Loop.face v q = v - unitCorner q := rfl

/-- The value of the turned field across an edge, from its left to its right. -/
private theorem dual_across (η : Fin 2 → Z2 → ℝ) (v : Z2) (d : Fin 4) :
    stepVal (dualRot η) (Loop.face v d) (d - 1) = -stepVal η v d := by
  have fin4 : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  have c0 : unitCorner 0 = 0 := by decide
  have c1 : unitCorner 1 = unitStep 0 := by decide
  have c2 : unitCorner 2 = unitStep 0 + unitStep 1 := by decide
  have c3 : unitCorner 3 = unitStep 1 := by decide
  have m0 : (0 : Fin 4) - 1 = 3 := by decide
  have m1 : (1 : Fin 4) - 1 = 0 := by decide
  have m2 : (2 : Fin 4) - 1 = 1 := by decide
  have m3 : (3 : Fin 4) - 1 = 2 := by decide
  have n10 : (1 : Fin 4) ≠ 0 := by decide
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n21 : (2 : Fin 4) ≠ 1 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  have n32 : (3 : Fin 4) ≠ 2 := by decide
  have t10 : (1 : Fin 2) ≠ 0 := by decide
  rcases fin4 d with rfl | rfl | rfl | rfl
  · simp only [m0, face_eq, c0, sub_zero, stepVal, dualRot, if_neg n30, if_neg n31, if_neg n32,
      if_neg t10, if_true, sub_add_cancel]
  · simp only [m1, face_eq, c1, stepVal, dualRot, if_neg n10, if_true, sub_add_cancel]
  · have e : v - (unitStep 0 + unitStep 1) + unitStep 1 = v - unitStep 0 := by abel
    simp only [m2, face_eq, c2, stepVal, dualRot, if_neg n10, if_neg t10, if_neg n20, if_neg n21,
      if_true, neg_neg, e]
  · simp only [m3, face_eq, c3, stepVal, dualRot, if_neg n20, if_neg n21, if_neg n30, if_neg n31,
      if_neg n32, if_true, neg_neg, sub_add_cancel]

/-- The same edge walked backwards has the opposite value. -/
private theorem reversed (η : Fin 2 → Z2 → ℝ) (v : Z2) (d : Fin 4) :
    stepVal η (v + step d) (d + 2) = -stepVal η v d := by
  have fin4 : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  have a0 : (0 : Fin 4) + 2 = 2 := by decide
  have a1 : (1 : Fin 4) + 2 = 3 := by decide
  have a2 : (2 : Fin 4) + 2 = 0 := by decide
  have a3 : (3 : Fin 4) + 2 = 1 := by decide
  have n10 : (1 : Fin 4) ≠ 0 := by decide
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n21 : (2 : Fin 4) ≠ 1 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  have n32 : (3 : Fin 4) ≠ 2 := by decide
  rcases fin4 d with rfl | rfl | rfl | rfl
  · simp only [a0, step_unit0, stepVal, if_neg n20, if_neg n21, if_true, add_sub_cancel_right]
  · simp only [a1, step_unit1, stepVal, if_neg n30, if_neg n31, if_neg n32, if_neg n10, if_true,
      add_sub_cancel_right]
  · simp only [a2, step_two, stepVal, if_neg n20, if_neg n21, if_true, neg_neg]
  · simp only [a3, step_three, stepVal, if_neg n30, if_neg n31, if_neg n32, if_neg n10, if_true, neg_neg]

end X6b

open X6b in
theorem escapeNoCcw_holds : escapeNoCcw := by
  intro η far ⟨n, l, pos⟩
  have n3 := l.three
  have : NeZero n := ⟨by omega⟩
  -- the winding number does not decrease along an arrow of the turned field
  have mono : ∀ a b, DStep (dualRot η) a b → l.wind a ≤ l.wind b := by
    rintro a b ⟨e, rfl, he⟩
    set d : Fin 4 := e + 1 with hd
    have ed : e = d - 1 := by rw [hd, add_sub_cancel_right]
    set v : Z2 := a + unitCorner d with hv
    have fa : Loop.face v d = a := by rw [face_eq, hv, add_sub_cancel_right]
    have fb : Loop.face v (d - 1) = a + step e := by
      have h : ∀ d : Fin 4, unitCorner d - unitCorner (d - 1) = step (d - 1) := by decide
      rw [face_eq, hv, add_sub_assoc, h, ← ed]
    have neg : stepVal η v d < 0 := by
      have h := dual_across η v d
      rw [fa, ← ed] at h
      linarith
    have jump := l.wind_jump v d
    rw [fa, fb] at jump
    have le : ∑ k, ((if l.d k = d ∧ l.x k = v then 1 else 0)
        - (if l.d k = d + 2 ∧ l.x k = v + step d then (1 : ℤ) else 0)) ≤ 0 := by
      refine Finset.sum_nonpos fun k _ => ?_
      have no : ¬ (l.d k = d ∧ l.x k = v) := by
        rintro ⟨h1, h2⟩
        have := pos k
        rw [h1, h2] at this
        linarith
      rw [if_neg no]
      split_ifs <;> omega
    omega
  have along : ∀ a b, Relation.ReflTransGen (DStep (dualRot η)) a b → l.wind a ≤ l.wind b := by
    intro a b p
    induction p with
    | refl => exact le_rfl
    | tail _ s ih => exact ih.trans (mono _ _ s)
  set f0 : Z2 := Loop.face (l.x 0) (l.d 0) with hf0
  have w0 : l.wind f0 = 1 := by
    rw [hf0, l.wind_left, l.wind_right, zero_add]
  set B : ℤ := ∑ k, (|l.x k 0| + |l.x k 1|) with hB
  have hmem : ∀ k, l.x k ∈ Set.Icc (fun _ : Fin 2 => -B) (fun _ => B) := by
    intro k
    have le : |l.x k 0| + |l.x k 1| ≤ B :=
      Finset.single_le_sum (f := fun k => |l.x k 0| + |l.x k 1|)
        (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
    have a0 := abs_nonneg (l.x k 0)
    have a1 := abs_nonneg (l.x k 1)
    have b : ∀ i, |l.x k i| ≤ B := by
      intro i
      fin_cases i
      · change |l.x k 0| ≤ B
        omega
      · change |l.x k 1| ≤ B
        omega
    exact ⟨fun i => (abs_le.1 (b i)).1, fun i => (abs_le.1 (b i)).2⟩
  obtain ⟨g, big, path⟩ := far f0 (((B + |f0 0| : ℤ) : ℝ) + ((B + |f0 1| : ℤ) : ℝ))
  have wg : l.wind g ≠ 0 := by
    have := along f0 g path
    omega
  have box := l.wind_box hmem wg
  have coord : ∀ i, |((g - f0) i : ℝ)| ≤ ((B + |f0 i| : ℤ) : ℝ) := by
    intro i
    have h1 : -B ≤ g i := box.1 i
    have h2 : g i ≤ B := box.2 i
    have h : |(g - f0) i| ≤ B + |f0 i| := by
      have a := le_abs_self (f0 i)
      have b := neg_le_abs (f0 i)
      rw [abs_le, Pi.sub_apply]
      omega
    exact_mod_cast h
  have norm : ‖toC (g - f0)‖ ≤ |((g - f0) 0 : ℝ)| + |((g - f0) 1 : ℝ)| :=
    Complex.norm_le_abs_re_add_abs_im _
  have c0 := coord 0
  have c1 := coord 1
  linarith

end FinalRotors

#print axioms FinalRotors.escapeNoCcw_holds
