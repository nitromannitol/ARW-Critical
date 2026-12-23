/-
After the shift by the least solution `z`, the negative of the jumps is the least solution of the
equation without bits, when the letters at index zero have no cycle.
-/
import ArwStacks.LeastExists
import ArwStacks.ZeroBitTest
import ArwStacks.PopCompare

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A) (ν : Measure (Bits V))

theorem InverseEquation_holds : InverseEquation net ν := by
  intro hstat htr
  have h1 : ∀ᵐ ω ∂net.lawF ν, ∀ t : V → ℤ,
      (∃ z, IsLeast {z | net.Super ω t z} z) ∧
      (∃ q, IsLeast {q | net.Super0 ω.1 t q} q) ∧
      (∃ z, IsLeast {z | t ≤ net.H ω z} z) :=
    cond_absolutelyContinuous.ae_le (LeastExists_holds net ν hstat htr)
  have hF : MeasurableSet net.Fev := by
    have hm : Measurable fun (ω : Env A) i => ω.1 i 0 :=
      Measurable.of_eval fun i => (measurable_pi_apply (0 : ℤ)).comp
        ((measurable_pi_apply i).comp measurable_fst)
    exact hm (Set.toFinite {a : ∀ i, A i | net.Acyclic a}).measurableSet
  have h2 : ∀ᵐ ω ∂net.lawF ν, ω ∈ net.Fev := ae_cond_mem hF
  filter_upwards [h1, h2] with ω hex hω t
  have hz : IsLeast {z | net.Super ω t z} (net.zsol ω t) := by
    have h := (hex t).1
    simp only [Net.zsol, least, dite_eq_left h]
    exact h.choose_spec
  have hsol := (LeastSolves_holds net ω t (net.zsol ω t)).1 hz
  set z := net.zsol ω t with hzdef
  set y := net.ysol ω t with hydef
  have hy : y = dep ω.2 z := rfl
  have harr : ∀ j, net.arr (net.Phi t ω).1 (-y) j = -net.arr ω.1 y j := by
    intro j
    simp only [Net.arr]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := Compare.count_shift (ω.1 i) {a | net.head i a = some j} (-(y i)) (-(y i))
    rw [show -y i - -y i = 0 by ring, show - -y i = y i by ring, Compare.count_zero] at h
    rw [zero_sub] at h
    have hfun : (net.Phi t ω).1 i = fun l => ω.1 i (l - -(y i)) := by
      funext l
      show ω.1 i (y i + l) = _
      ring_nf
    rw [hfun]
    exact h
  have hq : ∀ j, (-y) j = (bit ω.2 z - t) j + net.arr (net.Phi t ω).1 (-y) j := by
    intro j
    have h := hsol j
    rw [← hy] at h
    have hd : y j = z j - bit ω.2 z j := rfl
    rw [harr]
    simp only [Pi.neg_apply, Pi.sub_apply]
    omega
  refine (ZeroBitTest_holds net _ _ _ hq).2 ?_
  have hsame : (fun i => (net.Phi t ω).1 i ((-y) i)) = fun i => ω.1 i 0 := by
    funext i
    show ω.1 i (y i + -y i) = _
    rw [add_neg_cancel]
  rw [hsame]
  exact hω

end ArwStacks
