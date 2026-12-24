/-
The coefficient `cf ρ` of a factor at one site times a function in which the bit at that site has
been set (lines 213 and 215).
-/
import LongRange.StageBReleaseSupport

set_option autoImplicit false

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Averaging over one coordinate which the second factor does not read. -/
lemma two_mul_sum_coord (y : V) (φ : Bool → ℝ) (K : (V → Bool) → ℝ)
    (hK : ∀ x c, K (Function.update x y c) = K x) :
    2 * ∑ x : V → Bool, φ (x y) * K x = (φ true + φ false) * ∑ x, K x := by
  have hinv : Function.Involutive fun x : V → Bool => Function.update x y (!x y) := by
    intro x
    simp
  have h : ∑ x : V → Bool, φ (x y) * K x = ∑ x : V → Bool, φ (!x y) * K x := by
    rw [← Equiv.sum_comp (hinv.toPerm _) fun x => φ (x y) * K x]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hK]
  rw [two_mul]
  nth_rewrite 2 [h]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases x y <;> simp <;> ring

/-- A factor at `y` times a function in which the bit at `y` has been set to `b`. -/
lemma cf_update (ρ : V → ℝ) (G : (V → Bool) → ℝ) (h : Bool → ℝ) (y : V) (b : Bool)
    (B : Finset V) :
    cf ρ (fun a => h (a y) * G (Function.update a y b)) B =
      (h true * (if y ∈ B then 1 else ρ y) + h false * (if y ∈ B then -1 else 1 - ρ y)) *
        (cf ρ G (B.erase y) + ((if b then 1 else 0) - ρ y) * cf ρ G (insert y B)) := by
  set wt : Finset V → V → Bool → ℝ := fun C i t =>
    if i ∈ C then (if t then 1 else -1) else (if t then ρ i else 1 - ρ i) with hwt
  have hcf : ∀ (f : (V → Bool) → ℝ) (C : Finset V),
      cf ρ f C = ∑ x : V → Bool, f x * ∏ i, wt C i (x i) := fun _ _ => rfl
  set R : (V → Bool) → ℝ := fun x => ∏ i ∈ Finset.univ.erase y, wt B i (x i) with hR
  have hsplit : ∀ (C : Finset V), (∀ i, i ≠ y → (i ∈ C ↔ i ∈ B)) → ∀ x : V → Bool,
      ∏ i, wt C i (x i) = wt C y (x y) * R x := by
    intro C hC x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y)]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hwt, hC i (Finset.ne_of_mem_erase hi)]
  set K : (V → Bool) → ℝ := fun x => G (Function.update x y b) * R x with hKdef
  have hK : ∀ x c, K (Function.update x y c) = K x := by
    intro x c
    simp only [hKdef, Function.update_idem]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hL : 2 * cf ρ (fun a => h (a y) * G (Function.update a y b)) B =
      (h true * wt B y true + h false * wt B y false) * ∑ x, K x := by
    rw [← two_mul_sum_coord y (fun t => h t * wt B y t) K hK, hcf]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hsplit B (fun _ _ => Iff.rfl)]
    simp only [hKdef]
    ring
  have hM : cf ρ G (B.erase y) + ((if b then 1 else 0) - ρ y) * cf ρ G (insert y B) =
      ∑ x : V → Bool, (if x y = b then (1 : ℝ) else 0) * K x := by
    rw [hcf, hcf, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hsplit (B.erase y) (fun i hi => by simp [hi]),
      hsplit (insert y B) (fun i hi => by simp [hi])]
    have h1 : wt (B.erase y) y (x y) + ((if b then 1 else 0) - ρ y) * wt (insert y B) y (x y)
        = if x y = b then 1 else 0 := by
      simp only [hwt, Finset.mem_erase, Finset.mem_insert_self, ne_eq, not_true_eq_false,
        false_and, ite_false, ite_true]
      cases x y <;> cases b <;> simp
    have h2 : (if x y = b then (1 : ℝ) else 0) * K x =
        (if x y = b then (1 : ℝ) else 0) * (G x * R x) := by
      by_cases hx : x y = b
      · simp only [hKdef, ← hx, Function.update_eq_self]
      · rw [ite_eq_right hx, zero_mul, zero_mul]
    rw [h2, ← h1]
    ring
  have hM2 := two_mul_sum_coord y (fun t => if t = b then (1 : ℝ) else 0) K hK
  have hone : ((if true = b then (1 : ℝ) else 0) + if false = b then (1 : ℝ) else 0) = 1 := by
    cases b <;> simp
  rw [hone, one_mul, ← hM] at hM2
  rw [← hM2] at hL
  have htrue : wt B y true = if y ∈ B then 1 else ρ y := rfl
  have hfalse : wt B y false = if y ∈ B then -1 else 1 - ρ y := rfl
  rw [htrue, hfalse] at hL
  linear_combination hL / 2

end Release
end StageB
end ArwLongrange
