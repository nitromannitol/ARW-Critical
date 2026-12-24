/-
Parity on the tree of the walk: with unit steps, the position of a vertex has the parity of its
generation. In particular a vertex at the start point has even generation.
-/
import HighDimSeeded.Model

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded

namespace Parity

variable {d : ℕ}

private lemma gen_succ_parent {k : ℕ} (hk : k ≠ 0) : gen k = gen (parent k) + 1 := by
  unfold gen parent
  rw [Nat.log2_def, ite_eq_left (by omega)]
  congr 2
  omega

/-- The sum of the coordinates of a position is the generation modulo two. -/
theorem sum_pos_eq_gen {ω : Marks d} (h : ∀ n, (ω n).1 ∈ Set.range (nbr (0 : Site d))) (k : ℕ) :
    (∑ c, (pos ω k c : ZMod 2)) = (gen k : ZMod 2) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k = 0
    · subst hk
      simp [pos, gen, Nat.log2_def]
    obtain ⟨e, he⟩ := h k
    have hstep : (∑ c, ((nbr (0 : Site d) e c : ℤ) : ZMod 2)) = 1 := by
      rw [Finset.sum_eq_single e.1]
      · simp only [nbr, Function.update_self, Pi.zero_apply, zero_add]
        cases e.2 <;> decide
      · intro c _ hc
        simp [nbr, Function.update_of_ne hc]
      · simp
    have hpos : pos ω k = pos ω (parent k) + (ω k).1 := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [pos]
    rw [hpos, gen_succ_parent hk, ← he]
    simp only [Pi.add_apply, Int.cast_add, Finset.sum_add_distrib, Nat.cast_add, Nat.cast_one,
      hstep]
    rw [ih (parent k) (by unfold parent; omega)]

/-- With unit steps a vertex at the start point has even generation. -/
theorem even_gen {ω : Marks d} (h : ∀ n, (ω n).1 ∈ Set.range (nbr (0 : Site d))) {k : ℕ}
    (hk : pos ω k = 0) : Even (gen k) := by
  rw [← ZMod.natCast_eq_zero_iff_even, ← sum_pos_eq_gen h k, hk]
  simp

end Parity

end ArwHighDim.Seeded
