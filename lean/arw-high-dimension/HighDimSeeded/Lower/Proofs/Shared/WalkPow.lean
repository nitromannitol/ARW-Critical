/-
Powers of the walk on the torus: `(walkT d n ^ ℓ) v w` is the fraction of the words of `ℓ` steps
which lead from `v` to `w`, and so it is not negative.
-/
import HighDimSeeded.Lower.Defs

set_option autoImplicit false

open ArwMonotonicity

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- The powers of the walk count the sequences of steps. -/
lemma walk_pow (w : Torus d n) : ∀ (ℓ : ℕ) (v : Torus d n),
    (walkT d n ^ ℓ) v w
      = (∑ g : Fin ℓ → Fin d × Bool, if (List.ofFn g).foldl tstep v = w then (1 : ℝ) else 0)
          * (1 / (2 * d : ℝ)) ^ ℓ := by
  intro ℓ
  induction ℓ with
  | zero => intro v; simp [Matrix.one_apply]
  | succ ℓ ih =>
    intro v
    have step : ∀ f : Torus d n → ℝ,
        ∑ u, walkT d n v u * f u = (∑ e, f (tstep v e)) * (1 / (2 * d : ℝ)) := by
      intro f
      unfold walkT
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        div_mul_eq_mul_div, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_div, Finset.sum_comm]
      simp [div_eq_mul_inv, Finset.sum_mul]
    rw [← (Fin.consEquiv fun _ : Fin (ℓ + 1) => Fin d × Bool).sum_comp, Fintype.sum_prod_type,
      pow_succ', Matrix.mul_apply, step]
    simp only [ih, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.foldl_cons]
    rw [← Finset.sum_mul, pow_succ]
    ring

lemma walk_nonneg (v w : Torus d n) (ℓ : ℕ) : 0 ≤ (walkT d n ^ ℓ) v w := by
  rw [walk_pow]
  exact mul_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)

end ArwHighDim.Seeded.Lower.LowerCut
