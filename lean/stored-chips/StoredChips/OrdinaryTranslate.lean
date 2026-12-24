import StoredChips.Network
import ArwStacks.OrdinaryTranslate
import StoredChips.LeastSolutions
import ArwStacks.CountCocycle

/-
Taken from `lean/arw-stacks/ArwStacks/OrdinaryTranslate.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
The least solution after a translation by the ordinary walk solution.
-/

open MeasureTheory

open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

namespace Ord

variable (net : Net V A)

omit [Fintype V] [DecidableEq V] [(i : V) → Fintype (A i)]
  [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma dep_add (ω : Env Ht A) (q x : V → ℤ) :
    dep ω.2 (q + x) = q + dep (shift q q ω).2 x := by
  funext i
  simp only [dep, bit, shift, shiftBits, Pi.sub_apply, Pi.add_apply]
  exact add_sub_assoc _ _ _

/-- Supersolutions for the source `t + s` are the translates by `q` of those for `t`. -/
lemma super_add (ω : Env Ht A) (s t q x : V → ℤ) (hq : ∀ j, s j + net.arr ω.1 q j = q j) :
    net.Super ω (t + s) (q + x) ↔ net.Super (shift q q ω) t x := by
  refine forall_congr' fun j => ?_
  rw [dep_add, ArwStacks.Ord.arr_add]
  have h : (fun i k => ω.1 i (q i + k)) = (shift q q ω).1 := rfl
  rw [h]
  have := hq j
  simp only [Pi.add_apply]
  omega

end Ord

theorem OrdinaryTranslate_holds {net : Net V A} : OrdinaryTranslate Ht net := by
  intro ω s t q z hq hz
  have hsol := (LeastSolves_holds net ω s q).2.1 hq
  have hqs : net.qsol ω.1 s = q := by
    have hex : ∃ x, IsLeast {x | net.Super0 ω.1 s x} x := ⟨q, hq⟩
    unfold Net.qsol least
    rw [dite_eq_left hex]
    exact hex.choose_spec.unique hq
  have hR : net.R s ω = shift q q ω := by rw [Net.R, hqs]
  rw [hR] at hz ⊢
  have hlz : IsLeast {x | net.Super ω (t + s) x} (q + z) := by
    refine ⟨(Ord.super_add net ω s t q z hsol).2 hz.1, fun x hx => ?_⟩
    have hx' : net.Super ω (t + s) (q + (x - q)) := by rwa [add_sub_cancel]
    have := hz.2 ((Ord.super_add net ω s t q _ hsol).1 hx')
    intro i
    have h := this i
    simp only [Pi.add_apply, Pi.sub_apply] at h ⊢
    omega
  have hex : ∃ x, IsLeast {x | net.Super ω (t + s) x} x := ⟨_, hlz⟩
  have h1 : net.zsol ω (t + s) = q + z := by
    unfold Net.zsol least
    rw [dite_eq_left hex]
    exact hex.choose_spec.unique hlz
  have h2 : net.zsol (shift q q ω) t = z := by
    have hex' : ∃ x, IsLeast {x | net.Super (shift q q ω) t x} x := ⟨z, hz⟩
    unfold Net.zsol least
    rw [dite_eq_left hex']
    exact hex'.choose_spec.unique hz
  refine ⟨h1, ?_⟩
  rw [Net.ysol, Net.ysol, h1, h2, Ord.dep_add]

end HeightStacks
