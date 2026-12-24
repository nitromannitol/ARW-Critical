/-
Minimality is increasing in the bits at time zero: with more particles present, taking `w` back
needs no fewer jumps to be undone.
-/
import ArwStacks.LeastSolves

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [Fintype V] [DecidableEq V] in
private lemma dL_mono (b b' : Bits V) (h0 : ∀ i, b i 0 ≤ b' i 0)
    (h : ∀ i k, k ≠ 0 → b' i k = b i k) (w : V → ℕ) :
    dep b (fun i => -(w i : ℤ)) - dep b 0 ≤ dep b' (fun i => -(w i : ℤ)) - dep b' 0 := by
  intro i
  simp only [dep, bit, Pi.sub_apply, Pi.zero_apply]
  rcases Nat.eq_zero_or_pos (w i) with hw | hw
  · simp [hw]
  have h1 : b' i (-(w i : ℤ)) = b i (-(w i : ℤ)) := h i _ (by omega)
  have h2 := h0 i
  rw [h1]
  revert h2
  cases b i 0 <;> cases b' i 0 <;> simp

theorem GevMonoZeroBits_holds (net : Net V A) : GevMonoZeroBits net := by
  intro ω b h0 h hG w hw
  obtain ⟨j, hj⟩ := hG w hw
  refine ⟨j, lt_of_le_of_lt (neg_le_neg ?_) hj⟩
  exact Least.arr_mono net ω.1 (dL_mono ω.2 b h0 h w) j

end ArwStacks
