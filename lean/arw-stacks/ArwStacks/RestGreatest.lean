/-
The backward response. The arrivals for the source `-t` are not positive, and their negative is
the greatest number of jumps which can be taken back.
-/
import ArwStacks.LeastExists
import ArwStacks.ShiftBijection

open MeasureTheory ProbabilityTheory

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [DecidableEq V] [(i : V) → MeasurableSpace (A i)] in
omit [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private lemma le_H_neg (ω : Env A) (t a : V → ℕ) :
    (fun i => -(t i : ℤ)) ≤ net.H ω (fun i => -(a i : ℤ)) ↔
      ∀ j, (a j : ℤ) ≤ t j - net.arr ω.1 (dL ω.2 fun i => -(a i : ℤ)) j := by
  refine forall_congr' fun j => ?_
  simp only [Net.H, Pi.sub_apply]
  omega

theorem GreatestBackward_holds (net : Net V A) (ν : Measure (Bits V)) : GreatestBackward net ν := by
  intro hν htr
  refine (cond_absolutelyContinuous (μ := net.law ν) (s := net.Gev)).ae_le ?_
  filter_upwards [LeastExists_holds net ν hν htr] with ω hω t
  intro z
  obtain ⟨x, hx⟩ := (hω fun i => -(t i : ℤ)).2.2
  have hz : z = x := by
    change least _ = x
    unfold least
    rw [dite_eq_left ⟨x, hx⟩]
    exact (Exists.choose_spec (⟨x, hx⟩ : ∃ z, IsLeast _ z)).unique hx
  rw [hz]
  have h0 : (fun i => -(t i : ℤ)) ≤ net.H ω 0 := by
    intro j
    have hdL : dL ω.2 (0 : V → ℤ) = 0 := sub_self _
    simp only [Net.H, hdL, Bij.arr_zero, sub_zero, Pi.zero_apply]
    omega
  have hx0 : x ≤ 0 := hx.2 h0
  have hcast : (fun i => -(((-(x i)).toNat : ℕ) : ℤ)) = x := by
    funext i
    have : x i ≤ 0 := hx0 i
    omega
  refine ⟨hx0, ?_, fun a ha i => ?_⟩
  · refine (le_H_neg net ω t _).1 ?_
    rw [hcast]
    exact hx.1
  · have h1 : x i ≤ -(a i : ℤ) := hx.2 ((le_H_neg net ω t a).2 ha) i
    change a i ≤ (-(x i)).toNat
    omega

end ArwStacks
