/-
Two ordinary translations compose to the translation by the sum of the sources.
-/
import ArwStacks.RestCut
import ArwStacks.OrdinaryAction
import ArwStacks.OrdinaryTranslate
import ArwStacks.LeastExists
import ArwStacks.LeastSolves

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

theorem OrdinaryCompose_holds (net : Net V A) (ν : Measure (Bits V)) : OrdinaryCompose net ν := by
  intro hstat htr
  filter_upwards [LeastExists_holds net ν hstat htr] with ω h s s'
  obtain ⟨q, hq⟩ := (h s).2.1
  obtain ⟨r, hr⟩ := (h (s + s')).2.1
  have hsol : ∀ j, s j + net.arr ω.1 q j = q j := (LeastSolves_holds net ω s q).2.1 hq
  have hR : net.R s ω = shift q q ω := by
    unfold Net.R
    rw [Ord.qsol_eq net hq]
  have hiff : ∀ x : V → ℤ, net.Super0 (shift q q ω).1 s' x ↔ net.Super0 ω.1 (s + s') (q + x) := by
    intro x
    refine forall_congr' fun j => ?_
    have h1 := congrFun (Ord.arr_add net ω.1 q x) j
    have h2 : (fun i k => ω.1 i (q i + k)) = (shift q q ω).1 := rfl
    rw [h2] at h1
    simp only [Pi.add_apply] at h1 ⊢
    have := hsol j
    omega
  have hL : IsLeast {x | net.Super0 (shift q q ω).1 s' x} (r - q) := by
    refine ⟨?_, fun x hx => ?_⟩
    · refine (hiff _).2 ?_
      rw [add_sub_cancel]
      exact hr.1
    · have h1 : r ≤ q + x := hr.2 ((hiff x).1 hx)
      exact sub_le_iff_le_add'.2 h1
  rw [hR]
  unfold Net.R
  rw [Ord.qsol_eq net hL, Ord.qsol_eq net hr, Ord.shift_shift, add_sub_cancel]

end ArwStacks
