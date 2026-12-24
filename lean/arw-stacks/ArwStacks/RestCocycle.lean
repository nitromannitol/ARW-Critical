/-
The cocycle of additions. After the addition of `t` the environment is again minimal, and the
numbers of arrivals for `t + h` are those for `t` plus those for `h` after the addition.
-/
import ArwStacks.CountCocycle
import ArwStacks.ShiftAction
import ArwStacks.LeastExists
import ArwStacks.LeastSolves
import ArwStacks.Selection

open MeasureTheory ProbabilityTheory

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [Fintype V] [DecidableEq V] in
private lemma least_eq_of {S : Set (V → ℤ)} {x : V → ℤ} (h : IsLeast S x) : least S = x := by
  unfold least
  rw [dite_eq_left ⟨x, h⟩]
  exact (Exists.choose_spec (⟨x, h⟩ : ∃ z, IsLeast S z)).unique h

omit [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
private lemma zL_isLeast {ω : Env A} {t : V → ℤ} (h : ∃ z, IsLeast {z | t ≤ net.H ω z} z) :
    IsLeast {z | t ≤ net.H ω z} (net.zL ω t) := by
  obtain ⟨z, hz⟩ := h
  rw [show net.zL ω t = z from least_eq_of hz]
  exact hz

private lemma cocycle_at (ω : Env A) (hex : ∀ t, ∃ z, IsLeast {z | t ≤ net.H ω z} z)
    (hsel : ∀ z, (T ω z ∈ net.Gev ↔ IsLeast {x | net.H ω z ≤ net.H ω x} z)) (t h : V → ℤ) :
    net.U t ω ∈ net.Gev ∧ net.zL ω (t + h) = net.zL ω t + net.zL (net.U t ω) h := by
  have ht := zL_isLeast net (hex t)
  have hth := zL_isLeast net (hex (t + h))
  set x := net.zL ω t with hx
  set y := net.zL ω (t + h) with hy
  have hH : net.H ω x = t := (LeastSolves_holds net ω t x).2.2 ht
  have hU : net.U t ω = T ω x := rfl
  refine ⟨?_, ?_⟩
  · rw [hU, hsel, hH]
    exact ht
  have hiff : ∀ z, h ≤ net.H (T ω x) z ↔ t + h ≤ net.H ω (x + z) := by
    intro z
    rw [(ShiftAction_holds net CountCocycle_holds ω x z).2, hH]
    exact le_sub_iff_add_le'
  have hz : net.zL (T ω x) h = y - x := by
    refine least_eq_of ⟨?_, fun z hz => ?_⟩
    · rw [Set.mem_ofPred_eq, hiff, add_sub_cancel]
      exact hth.1
    · exact sub_le_iff_le_add'.2 (hth.2 ((hiff z).1 hz))
  rw [hU, hz, add_sub_cancel]

theorem AdditionCocycle_holds (net : Net V A) (ν : Measure (Bits V)) : AdditionCocycle net ν := by
  intro hν htr
  refine (cond_absolutelyContinuous (μ := net.law ν) (s := net.Gev)).ae_le ?_
  filter_upwards [LeastExists_holds net ν hν htr,
    Selection_holds net ν (ShiftAction_holds net CountCocycle_holds) hν htr] with ω hω hs t h
  exact cocycle_at net ω (fun t => (hω t).2.2) hs t h

end ArwStacks
