/-
The maximum principle on a finite set of the lattice: a function which is at most the average of
its neighbours on `V` and at most `c` next to `V` is at most `c` on `V`.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

theorem DiscreteMax_holds : DiscreteMax := by
  intro d _ V w c hsub hbd x hx
  by_contra hxc
  obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image V w ⟨x, hx⟩
  have hc : c < w x0 := lt_of_lt_of_le (not_le.1 hxc) (hmax x hx)
  -- next to a maximum every site is again a maximum inside `V`
  have hstep : ∀ y ∈ V, w y = w x0 → ∀ e, nbr y e ∈ V ∧ w (nbr y e) = w x0 := by
    intro y hy hyM e
    have hle : ∀ e', w (nbr y e') ≤ w x0 := by
      intro e'
      by_cases h : nbr y e' ∈ V
      · exact hmax _ h
      · exact (hbd y hy e' h).trans hc.le
    have heq : w (nbr y e) = w x0 := by
      refine le_antisymm (hle e) (le_of_not_gt fun hlt => ?_)
      have hsum : ∑ e' : Fin d × Bool, w (nbr y e') < ∑ _e' : Fin d × Bool, w x0 :=
        Finset.sum_lt_sum (fun e' _ => hle e') ⟨e, Finset.mem_univ _, hlt⟩
      have hd0 : (0 : ℝ) < 2 * (d : ℝ) := by
        have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
        positivity
      have h1 := hsub y hy
      rw [nbrAvg, le_div_iff₀ hd0] at h1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul] at hsum
      push_cast at hsum
      rw [hyM] at h1
      linarith
    refine ⟨?_, heq⟩
    by_contra h
    exact absurd (hbd y hy e h) (not_le.2 (heq ▸ hc))
  -- so the walk in one direction never leaves `V`
  let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hline : ∀ n : ℕ, (fun y => nbr y (i, true))^[n] x0 ∈ V ∧
      w ((fun y => nbr y (i, true))^[n] x0) = w x0 ∧
      (fun y => nbr y (i, true))^[n] x0 i = x0 i + n := by
    intro n
    induction n with
    | zero => exact ⟨hx0, rfl, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h := hstep _ ih.1 ih.2.1 (i, true)
      refine ⟨h.1, h.2, ?_⟩
      rw [nbr, Function.update_self, ih.2.2, ite_eq_left rfl]
      push_cast
      ring
  have hinj : Function.Injective fun n : ℕ => (fun y => nbr y (i, true))^[n] x0 := by
    intro n m h
    have h1 : (fun y => nbr y (i, true))^[n] x0 i = (fun y => nbr y (i, true))^[m] x0 i :=
      congrFun h i
    rw [(hline n).2.2, (hline m).2.2] at h1
    omega
  exact Set.infinite_of_injective_forall_mem (s := (V : Set (Site d))) hinj
    (fun n => (hline n).1) V.finite_toSet

end ArwPoint
