/-
The walk on a translate of a finite set is the walk on the set, moved, with the same product laws.
-/
import ArwStacks.GridRestrict

open MeasureTheory ProbabilityTheory
open ArwMonotonicity ArwDensity
open scoped Topology ENNReal Classical

namespace ArwStacks

lemma nbr_add {d : ℕ} (x z : Site d) (a : Fin d × Bool) : nbr (x + z) a = nbr x a + z := by
  funext k
  unfold nbr
  by_cases h : k = a.1
  · subst h
    simp only [Function.update_self, Pi.add_apply]
    ring
  · simp only [Function.update_of_ne h, Pi.add_apply]

theorem GridTranslate_holds : GridTranslate := by
  intro d _ V z
  have hmem : ∀ x : Site d, x + z ∈ ArwDensity.shift d z V ↔ x ∈ V := fun x =>
    Finset.mem_map' (Equiv.addRight z).toEmbedding
  let e : V ≃ ArwDensity.shift d z V :=
    (Equiv.addRight z).subtypeEquiv fun x => (hmem x).symm
  have hrel : ∀ (ν : Measure (Bits V)), Measure.map (relabel e) ν
      = Measure.map (fun (b : Bits V) j => b (e.symm j)) ν := fun _ => rfl
  refine ⟨e, fun _ => rfl, ⟨fun i => (PMF.map_id _).symm, fun i a => ?_⟩, fun s => ?_, ?_⟩
  · have hx : ((e i : ArwDensity.shift d z V) : Site d) = (i : Site d) + z := rfl
    simp only [gridNet, Equiv.refl_apply, hx, nbr_add]
    by_cases h : nbr (i : Site d) a ∈ V
    · rw [dite_eq_left ((hmem _).2 h), dite_eq_left h]
      rfl
    · rw [dite_eq_right (mt (hmem _).1 h), dite_eq_right h]
      rfl
  · rw [hrel, iidBits_comp _ e.symm.injective]
  · rw [hrel, parityBits_comp _ e.symm.injective]

end ArwStacks
