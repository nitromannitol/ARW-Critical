/-
On `Gev` the least supersolution of `0 <= H z` is `0` (l.350).
-/
import ArwStacks.Statements
import ArwStacks.LeastSolves
import ArwStacks.PopCompare

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

theorem ZeroAtZero_holds (net : Net V A) : ZeroAtZero net := by
  intro ω hG
  refine ⟨fun j => ?_, fun z hz => ?_⟩
  · have h0 : dL ω.2 0 = 0 := sub_self _
    have h1 : net.arr ω.1 0 j = 0 := by simp [Net.arr, Compare.count_zero]
    show (0 : ℤ) ≤ (0 : V → ℤ) j - net.arr ω.1 (dL ω.2 0) j
    rw [h0, h1]
    simp
  -- `min z 0` is again a supersolution, and `Gev` allows none below `0` but `0`
  by_contra hcon
  set w : V → ℕ := fun i => (-(min (z i) 0)).toNat with hw
  have hneg : ∀ i, -(w i : ℤ) = min (z i) 0 := fun i => by simp only [hw]; omega
  have hw0 : w ≠ 0 := by
    refine fun h => hcon fun i => ?_
    have h1 := hneg i
    rw [h] at h1
    simp only [Pi.zero_apply, Nat.cast_zero, neg_zero] at h1 ⊢
    omega
  obtain ⟨j, hj⟩ := hG w hw0
  have hm : (fun i => -(w i : ℤ)) = fun i => min (z i) 0 := funext hneg
  rw [hm] at hj
  have h1 : net.arr ω.1 (dep ω.2 (fun i => min (z i) 0) - dep ω.2 0) j
      ≤ net.arr ω.1 (dL ω.2 z) j :=
    Least.arr_mono net ω.1
      (sub_le_sub_right (Compare.dep_mono ω.2 (z := fun i => min (z i) 0) (w := z)
        fun i => min_le_left _ _) _) j
  have h2 : (0 : ℤ) ≤ z j - net.arr ω.1 (dL ω.2 z) j := hz j
  have h3 : net.arr ω.1 (dep ω.2 (fun i => min (z i) 0) - dep ω.2 0) j
      ≤ net.arr ω.1 0 j := by
    refine Least.arr_mono net ω.1 (sub_nonpos.2 (Compare.dep_mono ω.2 ?_)) j
    exact fun i => min_le_right _ _
  have h4 : net.arr ω.1 0 j = 0 := by simp [Net.arr, Compare.count_zero]
  have h5 := hneg j
  rcases le_total (z j) 0 with h | h
  · rw [min_eq_left h] at h5
    omega
  · rw [min_eq_right h] at h5
    omega

end ArwStacks
