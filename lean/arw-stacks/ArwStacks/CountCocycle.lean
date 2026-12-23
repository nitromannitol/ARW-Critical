/-
Signed counts add along a shift.
-/
import ArwStacks.Sampler

namespace ArwStacks

universe u v

open scoped Classical in
lemma count_succ {α : Type*} (s : ℤ → α) (S : Set α) (ℓ : ℤ) :
    count s S (ℓ + 1) = count s S ℓ + if s (ℓ + 1) ∈ S then 1 else 0 := by
  classical
  unfold count
  by_cases h : 0 ≤ ℓ
  · have h1 : Finset.Ioc 0 (ℓ + 1) = insert (ℓ + 1) (Finset.Ioc 0 ℓ) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [h1, Finset.sum_insert (by simp), Finset.Ioc_eq_empty (show ¬ ℓ + 1 < 0 by omega),
      Finset.Ioc_eq_empty (show ¬ ℓ < 0 by omega)]
    simp only [Finset.sum_empty, sub_zero]
    rw [add_comm]
  · have h1 : Finset.Ioc ℓ 0 = insert (ℓ + 1) (Finset.Ioc (ℓ + 1) 0) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [h1, Finset.sum_insert (by simp), Finset.Ioc_eq_empty (show ¬ (0 : ℤ) < ℓ by omega),
      Finset.Ioc_eq_empty (show ¬ (0 : ℤ) < ℓ + 1 by omega)]
    simp only [Finset.sum_empty, zero_sub]
    have e : ∀ x y : ℤ, -y = -(x + y) + x := fun x y => by ring
    exact e _ _

/-- `CountCocycle`. -/
theorem CountCocycle_holds : CountCocycle.{v} := by
  classical
  intro α s S a b
  have h0 : ∀ t : ℤ → α, count t S 0 = 0 := fun t => by simp [count]
  induction b using Int.induction_on with
  | zero => rw [add_zero, h0, add_zero]
  | succ n ih =>
    rw [← add_assoc, count_succ, ih, count_succ (fun k => s (a + k)), add_assoc a]
    ring
  | pred n ih =>
    have h1 := count_succ s S (a + (-(n : ℤ) - 1))
    have h2 := count_succ (fun k => s (a + k)) S (-(n : ℤ) - 1)
    have e1 : a + (-(n : ℤ) - 1) + 1 = a + -(n : ℤ) := by ring
    have e2 : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by ring
    rw [e1] at h1
    rw [e2] at h2
    omega

end ArwStacks
