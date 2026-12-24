/-
The distance `distg` of two vertices of the forest. The number counted in its definition is one
more than the length `cpl` of the common prefix of the two addresses. This gives a formula for the
distance inside one tree, and its symmetry.
-/
import HighDimSeeded.Lower.Defs2

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower.Distg

/-- The length of the common prefix of two addresses. -/
def cpl : List ℕ → List ℕ → ℕ
  | x :: a, y :: b => if x = y then cpl a b + 1 else 0
  | _, _ => 0

/-- The prefixes of `a` which are prefixes of `b` are counted by `cpl a b + 1`. -/
lemma count_eq (a b : List ℕ) :
    ((List.range (a.length + 1)).filter fun k => decide (a.take k <+: b)).length
      = cpl a b + 1 := by
  induction a generalizing b with
  | nil => simp [cpl]
  | cons x a ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons_of_pos (by simp),
      List.length_cons, List.filter_map, List.length_map]
    cases b with
    | nil => simp [cpl, Function.comp_def]
    | cons y b =>
      by_cases h : x = y
      · simp [cpl, h, Function.comp_def, List.cons_prefix_cons, ih b]
      · simp [cpl, h, Function.comp_def, List.cons_prefix_cons]

lemma cpl_comm (a b : List ℕ) : cpl a b = cpl b a := by
  induction a generalizing b with
  | nil => cases b <;> simp [cpl]
  | cons x a ih =>
    cases b with
    | nil => simp [cpl]
    | cons y b => simp only [cpl, ih b, eq_comm]

/-- The distance inside one tree. -/
lemma distg_of_eq {a b : Vtx} (h : a.1 = b.1) :
    distg a b = (((a.2.length - cpl a.2 b.2) + (b.2.length - cpl a.2 b.2) : ℕ) : ℕ∞) := by
  unfold distg
  simp only [ite_eq_left h, count_eq, Nat.add_sub_cancel]

lemma distg_comm (a b : Vtx) : distg a b = distg b a := by
  by_cases h : a.1 = b.1
  · rw [distg_of_eq h, distg_of_eq h.symm, cpl_comm a.2 b.2, Nat.add_comm]
  · unfold distg
    rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

end ArwHighDim.Seeded.Lower.Distg
