/-
Two shifts of the environment compose, and `H` changes by its value at the first shift.
-/
import ArwStacks.Sampler

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [DecidableEq V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
/-- `ShiftAction`, given the cocycle property of the counts. -/
theorem ShiftAction_holds (hc : CountCocycle.{v}) : ShiftAction net := by
  intro ω z z'
  have hdL : ∀ y : V → ℤ, dL (T ω z).2 y = dL ω.2 (z + y) - dL ω.2 z := by
    intro y
    funext i
    have h1 : bit (T ω z).2 y i = bit ω.2 (z + y) i := rfl
    have h2 : bit (T ω z).2 0 i = bit ω.2 z i := by
      change (if ω.2 i (z i + 0) then (1 : ℤ) else 0) = if ω.2 i (z i) then 1 else 0
      rw [add_zero]
    simp only [dL, dep, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, h1, h2]
    ring
  have hT : T (T ω z) z' = T ω (z + z') := by
    unfold T shift
    change (_, _) = (_, _)
    have h := hdL z'
    unfold T shift at h
    refine Prod.ext (funext fun i => funext fun k => ?_) (funext fun i => funext fun k => ?_)
    · dsimp only
      rw [h]
      simp only [Pi.sub_apply]
      ring_nf
    · simp only [shiftBits, Pi.add_apply, add_assoc]
  refine ⟨hT, ?_⟩
  funext j
  have harr : ∀ m y : V → ℤ,
      net.arr (T ω z).1 y j = net.arr ω.1 (dL ω.2 z + y) j - net.arr ω.1 (dL ω.2 z) j := by
    intro _ y
    unfold Net.arr
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, hc (ω.1 i) _ (dL ω.2 z i) (y i)]
    change count (fun k => ω.1 i (dL ω.2 z i + k)) _ (y i) = _
    ring
  unfold Net.H
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, harr 0, hdL,
    add_sub_cancel, Pi.add_apply]
  ring

end ArwStacks
