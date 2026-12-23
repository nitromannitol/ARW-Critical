/-
The walk on a finite set of `Z^d` as a network: its matrix is that of the killed walk, and it is
transient.
-/
import ArwStacks.Statements

open Filter
open scoped Topology Classical
open ArwMonotonicity ArwDensity

namespace ArwStacks

private lemma nbr_injective {d : ℕ} (x : Site d) : Function.Injective (nbr x) := by
  rintro ⟨k, s⟩ ⟨l, u⟩ h
  have hk := congrFun h k
  by_cases hkl : k = l
  · subst hkl
    simp only [nbr, Function.update_self] at hk
    cases s <;> cases u <;> simp_all
  · simp only [nbr, Function.update_self, Function.update_of_ne hkl] at hk
    cases s <;> simp at hk

private lemma adj_nbr {d : ℕ} (x : Site d) (a : Fin d × Bool) : Adj x (nbr x a) := by
  obtain ⟨k, s⟩ := a
  unfold Adj
  rw [Finset.sum_eq_single k]
  · cases s <;> simp [nbr]
  · intro j _ hj
    simp [nbr, Function.update_of_ne hj]
  · simp

/-- The network of the walk has the matrix of the killed walk. -/
theorem GridNetWalk_holds : GridNetWalk := by
  intro d _ V
  ext i j
  have hhead : ∀ a, ((gridNet d V).head i a = some j) ↔ nbr (i : Site d) a = (j : Site d) := by
    intro a
    simp only [gridNet]
    constructor
    · intro h
      split at h
      · simp only [Option.some.injEq] at h
        exact congrArg Subtype.val h
      · exact absurd h (by simp)
    · intro h
      rw [dite_eq_left (h ▸ j.2)]
      exact congrArg some (Subtype.ext h)
  have hp : ∀ a, ((gridNet d V).p i a).toReal = 1 / (2 * (d : ℝ)) := by
    intro a
    simp [gridNet, PMF.uniformOfFintype_apply, mul_comm]
  simp only [Net.P, walk, Matrix.of_apply, hhead, hp]
  by_cases h : Adj (i : Site d) (j : Site d)
  · rw [ite_eq_left h]
    obtain ⟨b, hb⟩ := exists_nbr_of_adj h
    rw [Finset.sum_eq_single b]
    · rw [ite_eq_left hb.symm]
    · intro a _ ha
      rw [ite_eq_right fun h' => ha (nbr_injective _ (h'.trans hb))]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right fun h' => h ?_
    rw [← h']
    exact adj_nbr _ _

/-- The walk on a finite set of `Z^d` leaves it: the powers of its matrix tend to `0`. -/
theorem GridTransient_holds : GridTransient := by
  intro d _ V
  have htr : Tendsto (fun n : ℕ => walk d V ^ n) atTop (𝓝 0) :=
    (gridAdmissible d (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) 1 one_pos V).transient
  unfold Net.Transient
  rw [GridNetWalk_holds d V]
  exact htr

end ArwStacks
