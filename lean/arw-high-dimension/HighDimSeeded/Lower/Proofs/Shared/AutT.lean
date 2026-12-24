/-
The symmetries `autT` of the torus: they are injective, and they take one step of the walk to one
step, in the direction with the permuted axis and the adjusted sign.
-/
import HighDimSeeded.Lower.Defs2

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower

variable {d n : ℕ}

lemma autT_inj (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (w : Torus d n) :
    Function.Injective (autT σ ε w) := by
  intro z z' h
  funext a
  have := add_left_cancel (congrFun h (σ.symm a))
  rw [σ.apply_symm_apply] at this
  split_ifs at this
  · exact this
  · exact neg_injective this

lemma autT_tstep (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (w z : Torus d n)
    (e : Fin d × Bool) :
    autT σ ε w (tstep z e) = tstep (autT σ ε w z) (σ.symm e.1, e.2 == ε (σ.symm e.1)) := by
  funext a
  unfold autT tstep
  simp only [Function.update_apply]
  by_cases h : a = σ.symm e.1
  · subst h
    simp only [σ.apply_symm_apply, ite_true]
    cases ε (σ.symm e.1) <;> cases e.2 <;> simp <;> ring
  · have : σ a ≠ e.1 := fun h' => h (by rw [← h', σ.symm_apply_apply])
    rw [ite_eq_right this, ite_eq_right h]

end ArwHighDim.Seeded.Lower
