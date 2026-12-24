/-
The environment after `z` arrivals is selected exactly when `z` is the least point with at least its
own source.
-/
import ArwStacks.LeastExists

open MeasureTheory

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A) (ν : Measure (Bits V))

/-- `Selection`, given the shift action (B1). -/
theorem Selection_holds (hshift : ShiftAction net) : Selection net ν := by
  intro hν h
  filter_upwards [LeastExists_holds net ν hν h] with ω hω z
  have key : ∀ w : V → ℕ, ∀ j,
      (-net.arr (T ω z).1 (dep (T ω z).2 (fun i => -(w i : ℤ)) - dep (T ω z).2 0) j < w j ↔
        net.H ω (z + fun i => -(w i : ℤ)) j < net.H ω z j) := by
    intro w j
    have h1 := congrFun (hshift ω z (fun i => -(w i : ℤ))).2 j
    rw [Pi.sub_apply] at h1
    have h2 : net.H (T ω z) (fun i => -(w i : ℤ)) j = -(w j : ℤ)
        - net.arr (T ω z).1 (dep (T ω z).2 (fun i => -(w i : ℤ)) - dep (T ω z).2 0) j := rfl
    omega
  obtain ⟨m, hm⟩ := (hω (net.H ω z)).2.2
  constructor
  · intro hG
    have hmz : m ≤ z := hm.2 (show net.H ω z ≤ net.H ω z from le_rfl)
    have hzm : z = m := by
      by_contra hne
      set w : V → ℕ := fun i => (z i - m i).toNat with hw
      have hzw : (z + fun i => -(w i : ℤ)) = m := by
        funext i
        have h2 : m i ≤ z i := hmz i
        simp only [Pi.add_apply, hw]
        omega
      have hw0 : w ≠ 0 := by
        intro h0
        apply hne
        rw [← hzw, h0]
        funext i
        simp
      obtain ⟨j, hj⟩ := hG w hw0
      rw [key, hzw] at hj
      exact absurd (hm.1 j) (not_le.2 hj)
    rw [← hzm] at hm
    exact hm
  · intro hz w hw
    by_contra hcon
    push Not at hcon
    have hmem : (z + fun i => -(w i : ℤ)) ∈ {x | net.H ω z ≤ net.H ω x} := by
      intro j
      exact not_lt.1 fun hlt => absurd ((key w j).2 hlt) (not_lt.2 (hcon j))
    apply hw
    funext i
    have h2 : z i ≤ z i + -(w i : ℤ) := hz.2 hmem i
    simp only [Pi.zero_apply]
    omega

end ArwStacks
