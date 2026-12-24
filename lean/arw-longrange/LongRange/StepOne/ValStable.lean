/-
The release, one delivery at a time: a delivery lowers the fuel, so any number of steps at least
equal to the fuel gives the same value.
-/
import LongRange.StageBStepOne

namespace ArwLongrange.StepOne

universe u

section

variable {V : Type u}

/-- A delivery from depth `k` puts back at most two jumps of depth `k + 1`. -/
theorem fuel_step {D k i : ℕ} {q : List (V × ℕ)} {x : V} (y : V)
    (h : q.find? (fun e => decide (e.2 ≤ D)) = some (x, k)) (hi : i ≤ 2) :
    fuel D (q.eraseP (fun e => decide (e.2 ≤ D)) ++ List.replicate i (y, k + 1)) < fuel D q := by
  obtain ⟨hk, as, bs, rfl, has⟩ := List.find?_eq_some_iff_append.1 h
  rw [List.eraseP_append_right _ (by simpa using has), List.eraseP_cons_of_pos (by exact hk)]
  simp only [fuel, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hk' : k ≤ D := by simpa using hk
  have h2 : 2 ^ (D + 1 - k) = 2 * 2 ^ (D + 1 - (k + 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  have h1 : 1 ≤ 2 ^ (D + 1 - (k + 1)) := Nat.one_le_two_pow
  have h3 : i * (2 ^ (D + 1 - (k + 1)) - 1) ≤ 2 * (2 ^ (D + 1 - (k + 1)) - 1) :=
    Nat.mul_le_mul_right _ hi
  omega

end

/-- **R2a.** -/
theorem ValStable_holds : ValStable.{u} := by
  intro V _ _ P s p D w g n a q hn
  have hnone : ∀ (n : ℕ) (a : V → Bool) (q : List (V × ℕ)),
      q.find? (fun e => decide (e.2 ≤ D)) = none → val P s p D w g n a q = g a q := by
    intro n a q h
    cases n with
    | zero => rfl
    | succ n => simp only [val, h]
  have hpos : ∀ (q : List (V × ℕ)) (x : V) (k : ℕ),
      q.find? (fun e => decide (e.2 ≤ D)) = some (x, k) → 0 < fuel D q := by
    intro q x k h
    have := fuel_step x h (i := 0) (by omega)
    omega
  have key : ∀ (n m : ℕ) (a : V → Bool) (q : List (V × ℕ)), fuel D q ≤ n → fuel D q ≤ m →
      val P s p D w g n a q = val P s p D w g m a q := by
    intro n
    induction n with
    | zero =>
      intro m a q h0 _
      have h : q.find? (fun e => decide (e.2 ≤ D)) = none := by
        by_contra h
        obtain ⟨⟨x, k⟩, he⟩ := Option.ne_none_iff_exists'.1 h
        have := hpos q x k he
        omega
      rw [hnone _ a q h, hnone _ a q h]
    | succ n ih =>
      intro m a q hn hm
      cases h : q.find? (fun e => decide (e.2 ≤ D)) with
      | none => rw [hnone _ a q h, hnone _ a q h]
      | some e =>
        obtain ⟨x, k⟩ := e
        have := hpos q x k h
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp only [val, h]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun i hi => ?_
        have := fuel_step y h (i := i) (by have := Finset.mem_range.1 hi; omega)
        congr 1
        exact ih _ _ _ (by omega) (by omega)
  exact key _ _ a q hn le_rfl

end ArwLongrange.StepOne
