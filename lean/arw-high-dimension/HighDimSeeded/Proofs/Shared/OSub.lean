/-
The numbering of a subtree inside the heap: `osub v` is increasing, and its range is the set of
vertices below `v`.
-/
import HighDimSeeded.Cuts.ManyToOne

set_option autoImplicit false

namespace ArwHighDim.Seeded.OSub

lemma gen_lt_iff (a n : ℕ) : gen a < n ↔ a < 2 ^ n - 1 := by
  unfold gen
  rw [Nat.log2_lt (Nat.succ_ne_zero a)]
  omega

lemma osub_strictMono (v : ℕ) : StrictMono (osub v) := by
  intro j k hjk
  have h1 : gen j ≤ gen k := by
    unfold gen
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)
  have h2 : v * 2 ^ gen j ≤ v * 2 ^ gen k :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h1)
  unfold osub
  omega

lemma below_iff (v a : ℕ) : Below v a ↔ ∃ j, osub v j = a := by
  constructor
  · rintro ⟨h1, h2⟩
    have key : ∀ t a, gen a = gen v + t → parent^[t] a = v → ∃ j, gen j = t ∧ osub v j = a := by
      intro t
      induction t with
      | zero =>
          intro a _ h0
          exact ⟨0, gen_zero, by rw [osub_zero]; exact h0.symm⟩
      | succ t ih =>
          intro a ha h0
          have ha0 : a ≠ 0 := by
            rintro rfl
            rw [gen_zero] at ha
            omega
          have h3 := mto_gen_parent ha0
          rw [Function.iterate_succ_apply] at h0
          obtain ⟨i, hi, e⟩ := ih (parent a) (by omega) h0
          obtain ⟨c, hc⟩ := child_parent ha0
          exact ⟨2 * i + 1 + c.val, by rw [gen_child, hi], by rw [osub_child, e, ← hc]⟩
    obtain ⟨j, -, hj⟩ := key (gen a - gen v) a (by omega) h2
    exact ⟨j, hj⟩
  · rintro ⟨j, rfl⟩
    refine ⟨by rw [gen_osub rfl]; omega, ?_⟩
    rw [gen_osub rfl, Nat.add_sub_cancel_left]
    exact parent_iter_osub_top rfl

end ArwHighDim.Seeded.OSub
