/-
A least supersolution is a solution: the right side of the inequality is again a supersolution.
-/
import ArwStacks.PopCompare

open scoped Classical

namespace ArwStacks

universe u v

namespace Least

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

lemma count_mono {α : Type*} (s : ℤ → α) (S : Set α) : Monotone (count s S) := by
  refine monotone_int_of_le_succ fun n => ?_
  rw [Compare.count_succ]
  split_ifs <;> omega

omit [DecidableEq V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma arr_mono (e : Dirs A) : Monotone (net.arr e) := fun _ _ h _ =>
  Finset.sum_le_sum fun i _ => count_mono _ _ (h i)

end Least

open Least

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

theorem LeastSolves_holds : LeastSolves net := by
  intro ω t z
  refine ⟨fun hz j => ?_, fun hz j => ?_, fun hz => ?_⟩
  · have hw : (fun j => t j + net.arr ω.1 (dep ω.2 z) j) ≤ z := hz.1
    have hmem : net.Super ω t fun j => t j + net.arr ω.1 (dep ω.2 z) j := fun j =>
      add_le_add le_rfl (arr_mono net _ (Compare.dep_mono _ hw) j)
    exact le_antisymm (hw j) (hz.2 hmem j)
  · have hw : (fun j => t j + net.arr ω.1 z j) ≤ z := hz.1
    have hmem : net.Super0 ω.1 t fun j => t j + net.arr ω.1 z j := fun j =>
      add_le_add le_rfl (arr_mono net _ hw j)
    exact le_antisymm (hw j) (hz.2 hmem j)
  · set w : V → ℤ := fun j => t j + net.arr ω.1 (dL ω.2 z) j with hwdef
    have hw : w ≤ z := fun j => by
      have h := hz.1 j
      simp only [Net.H, Pi.sub_apply] at h
      simp only [hwdef]
      omega
    have hmem : t ≤ net.H ω w := fun j => by
      have hd : dL ω.2 w ≤ dL ω.2 z := sub_le_sub_right (Compare.dep_mono _ hw) _
      have h := arr_mono net ω.1 hd j
      simp only [Net.H, Pi.sub_apply, hwdef] at h ⊢
      omega
    have he : z = w := le_antisymm (hz.2 hmem) hw
    funext j
    have h := congrFun he j
    simp only [hwdef] at h
    simp only [Net.H, Pi.sub_apply]
    omega

end ArwStacks
