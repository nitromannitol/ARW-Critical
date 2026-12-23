import FinalRotors.D0
import AlignedRotor.Comparison

/-!
# The inflow of the second count list
-/

namespace FinalRotors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

/-- A site which has made a departure is occupied at the end. -/
theorem used_mem {n : ℕ} {A : Set (Fin 2 → ℤ)} {u : (Fin 2 → ℤ) → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) (z : (Fin 2 → ℤ)) (hz : 0 < u z) :
    z ∈ A := by
  obtain ⟨l, hl, hc, hA, rfl⟩ := h
  have hzl : z ∈ l := List.count_pos_iff.1 hz
  obtain ⟨l₁, l₂, rfl, hz2⟩ := exists_eq_append_cons_last hzl
  have hfin := hc z
  rw [isLegalSeq_append] at hl
  have h2 : 2 ≤ (moveList alignedStack (StackState.init (Pi.single 0 (n : ℤ))) l₁).σ z := hl.2.1
  have h1 : 1 ≤ (moveList alignedStack (StackState.init (Pi.single 0 (n : ℤ)))
      (l₁ ++ z :: l₂)).σ z := by
    rw [moveList_append, moveList_cons]
    refine le_trans ?_ (le_moveList_σ_of_notMem _ _ _ hz2)
    set s := moveList alignedStack (StackState.init (Pi.single 0 (n : ℤ))) l₁
    show 1 ≤ s.σ z - (Pi.single z 1 : (Fin 2 → ℤ) → ℤ) z
      + (Pi.single ((zd 2).head z (alignedStack z (s.used z))) 1 : (Fin 2 → ℤ) → ℤ) z
    have h0 : (0 : ℤ) ≤ (Pi.single ((zd 2).head z (alignedStack z (s.used z))) 1 : (Fin 2 → ℤ) → ℤ) z :=
      (Pi.single_nonneg.2 zero_le_one : (0 : (Fin 2 → ℤ) → ℤ) ≤ Pi.single _ 1) z
    rw [Pi.single_eq_same]
    omega
  rw [hA]
  exact le_antisymm hfin h1

theorem mulI_sub_step (x : (Fin 2 → ℤ)) (d : Fin 4) : mulI (x - step d) = mulI x - step (d + 1) := by
  funext i
  fin_cases d <;> fin_cases i <;> simp [mulI, step] <;> ring

theorem mulI_eq_zero (x : (Fin 2 → ℤ)) : mulI x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [mulI] at h0 h1
    funext i
    fin_cases i <;> simpa
  · rintro rfl
    funext i
    fin_cases i <;> simp [mulI]

/-- The shift of the direction by one in the count of departures. -/
theorem dep_rot (e : Fin 4) (m a : ℕ) (ha : a ≤ 1) (hm : a = 0 → m = 0) :
    dep (e - 1) ((m + a : ℕ) : ℤ) = dep e (m : ℤ) + if e = 1 then (a : ℤ) else 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl
  · rw [hm rfl]
    revert e
    decide
  · fin_cases e <;> simp [dep] <;> omega

theorem inflow_rotCount_holds : inflow_rotCount := by
  intro n A u hagg x
  have hin := AggregateInflow_holds n A u hagg
  have hmem := used_mem hagg
  set a : (Fin 2 → ℤ) → ℕ := A.indicator 1 with ha
  have hale : ∀ z, a z ≤ 1 := fun z => by
    rw [ha]; exact Set.indicator_le_self' (fun _ _ => Nat.zero_le _) z
  have haz : ∀ z, a z = 0 → u z = 0 := by
    intro z hz
    by_contra h
    have hzA := hmem z (Nat.pos_of_ne_zero h)
    rw [ha, Set.indicator_of_mem hzA] at hz
    exact one_ne_zero hz
  have haZ : ∀ z, A.indicator (fun _ => (1 : ℤ)) z = (a z : ℤ) := by
    intro z
    rw [ha]
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]; rfl
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]; rfl
  set y := mulI x with hy
  have hrot : ∀ z, rotCount A u z = u (mulI z) + a (mulI z) := fun z => rfl
  have hsum : ∑ d : Fin 4, dep d (rotCount A u (x - step d) : ℤ)
      = ∑ e : Fin 4, (dep e (u (y - step e) : ℤ) + if e = 1 then (a (y - step e) : ℤ) else 0) := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : Fin 4)) _ _ fun d => ?_
    have h := dep_rot (d + 1) (u (y - step (d + 1))) (a (y - step (d + 1))) (hale _) (haz _)
    rw [add_sub_cancel_right] at h
    rw [hrot, mulI_sub_step, ← hy]
    exact h
  have hy1 : mulI (x - ![1, 0]) = y - step 1 := by
    have h := mulI_sub_step x 0
    rw [show step 0 = ![1, 0] from rfl] at h
    exact h
  have hiny := hin y
  unfold inflow at hiny ⊢
  beta_reduce at hiny ⊢
  rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (1 : Fin 4),
    if_pos (Finset.mem_univ _), hrot, ← hy, hy1, haZ]
  rw [haZ] at hiny
  have h0 : (y = 0) = (x = 0) := propext (by rw [hy]; exact mulI_eq_zero x)
  simp only [h0] at hiny
  push_cast
  omega

end FinalRotors

#print axioms FinalRotors.inflow_rotCount_holds
