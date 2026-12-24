import FinalRotorPaths.RowsCardinal
import FinalRotors.S2
import FinalRotors.S3
import FinalRotors.S7

/-!
# The difference of the currents: the link between its two forms, where it vanishes, and two boundary facts
(`rowL1`, `rowH1`, `rowK2`)
-/

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

theorem rowL1_holds : rowL1 := by
  intro A u
  have s0 : step 0 = unitStep 0 := by funext j; fin_cases j <;> simp [step, unitStep]
  have s1 : step 1 = unitStep 1 := by funext j; fin_cases j <;> simp [step, unitStep]
  have s2 : step 2 = -unitStep 0 := by funext j; fin_cases j <;> simp [step, unitStep]
  have s3 : step 3 = -unitStep 1 := by funext j; fin_cases j <;> simp [step, unitStep]
  have flow : ∀ x d, flowZ (fun i y => cur (fun z => (rotCount A u z : ℤ)) i y - cur (fun z => (u z : ℤ)) i y) x d
      = diffF A u x d := by
    intro x d
    obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    all_goals
      simp [flowZ, diffF, rotK, cur, s0, s1, s2, s3, ← sub_eq_add_neg]
      ring
  refine ⟨fun x d => ?_, flow, fun x => ?_⟩
  · have h2 : d + 2 + 2 = d := by revert d; decide
    have h3 : step (d + 2) + step d = 0 := by revert d; decide
    unfold diffF
    rw [h2, add_assoc, h3, add_zero]
    ring
  · simp only [Fin.sum_univ_four, ← flow, divg, Fin.sum_univ_two, flowZ]
    simp only [Fin.reduceEq, if_true, if_false]
    push_cast
    ring

private lemma cff_ind (A : Set Z2) (y : Z2) :
    0 ≤ A.indicator (fun _ => (1 : ℤ)) y ∧ A.indicator (fun _ => (1 : ℤ)) y ≤ 1 := by
  by_cases h : y ∈ A
  · simp [h]
  · simp [h]

/-- Every departure lands in the aggregate. -/
private lemma cff_arrival {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (hagg : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) (y : Z2) (d : Fin 4)
    (h : 0 < dep d (u y)) : y + step d ∈ A := by
  by_contra hz
  have hu : u (y + step d) = 0 := Nat.eq_zero_of_not_pos fun h => hz (used_mem hagg _ h)
  have hin := AggregateInflow_holds n A u hagg (y + step d)
  unfold inflow at hin
  dsimp only at hin
  rw [Set.indicator_of_notMem hz, hu] at hin
  have h0 : ∀ e : Fin 4, dep e 0 = 0 := by decide
  have h1 : dep d (u y) ≤ ∑ e, dep e (u (y + step d - step e) : ℤ) := by
    refine le_trans (le_of_eq (by rw [add_sub_cancel_right]))
      (Finset.single_le_sum (f := fun e => dep e (u (y + step d - step e) : ℤ)) (fun e _ => ?_)
        (Finset.mem_univ d))
    exact (h0 e).symm.le.trans (dep_mono e (Int.natCast_nonneg _))
  push_cast at hin h1 h
  split_ifs at hin <;> omega

private lemma cff_sum (hL : rowL1) {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (hagg : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) (x : Z2) :
    ∑ d, diffF A u x d
      = A.indicator (fun _ => (1 : ℤ)) x - A.indicator (fun _ => (1 : ℤ)) (mulI (x - ![1, 0])) := by
  have h := (hL A u).2.2 x
  rw [(diffCurrent_holds n A u hagg).2 x] at h
  have hc : ∀ z, A.indicator (fun _ => (1 : ℝ)) z = ((A.indicator (fun _ => (1 : ℤ)) z : ℤ) : ℝ) := by
    intro z
    by_cases hz : z ∈ A
    · simp [hz]
    · simp [hz]
  rw [hc, hc] at h
  exact_mod_cast h

theorem rowH1_of (hL : rowL1) : rowH1 := by
  intro n A u hagg
  have hb := (rotCount_bounds_holds n A u hagg).1
  have k01 : ∀ y e, 0 ≤ rotK A u y e ∧ rotK A u y e ≤ 1 := by
    intro y e
    have h := hb y
    have h1 := dep_mono e (show (u y : ℤ) ≤ rotCount A u y by omega)
    have h2 := dep_mono e (show (rotCount A u y : ℤ) ≤ u y + 4 * 1 by omega)
    rw [dep_add_four] at h2
    unfold rotK
    omega
  have k4 : ∀ x, rotCount A u x = u x + 4 → ∀ e, rotK A u x e = 1 := by
    intro x h4 e
    have h := dep_add_four e (u x) 1
    rw [mul_one] at h
    unfold rotK
    rw [h4]
    push_cast
    omega
  have zero : ∀ x, (rotCount A u x = u x + 4 ∨ (rotCount A u x = u x ∧ x ∈ A)) → ∀ d, diffF A u x d = 0 := by
    intro x h d
    rcases h with h4 | ⟨h0, hx⟩
    · have nn : ∀ e ∈ Finset.univ, 0 ≤ diffF A u x e := by
        intro e _
        have h1 := k4 x h4 e
        have h2 := (k01 (x + step e) (e + 2)).2
        unfold diffF
        omega
      have hS : mulI (x - ![1, 0]) ∈ A := by
        have hi : A.indicator 1 (mulI x) ≤ 1 := Set.indicator_le_self' (fun _ _ => Nat.zero_le _) _
        have h3 : 3 ≤ u (mulI x) := by
          unfold rotCount at h4
          omega
        have e : mulI (x - ![1, 0]) = mulI x + step 3 := by
          funext i
          fin_cases i <;> simp [mulI, step, sub_eq_add_neg]
        rw [e]
        refine cff_arrival hagg _ _ ?_
        have c : (![3, 0, 1, 2] : Fin 4 → ℤ) 3 = 2 := by decide
        unfold dep
        rw [c]
        omega
      have le : ∑ e, diffF A u x e ≤ 0 := by
        rw [cff_sum hL hagg, Set.indicator_of_mem hS]
        have := (cff_ind A x).2
        omega
      exact (Finset.sum_eq_zero_iff_of_nonneg nn).1 (le_antisymm le (Finset.sum_nonneg nn)) d
        (Finset.mem_univ _)
    · have np : ∀ e ∈ Finset.univ, diffF A u x e ≤ 0 := by
        intro e _
        have h1 : rotK A u x e = 0 := by
          unfold rotK
          rw [h0, sub_self]
        have h2 := (k01 (x + step e) (e + 2)).1
        unfold diffF
        omega
      have ge : 0 ≤ ∑ e, diffF A u x e := by
        rw [cff_sum hL hagg, Set.indicator_of_mem hx]
        have := (cff_ind A (mulI (x - ![1, 0]))).2
        omega
      exact (Finset.sum_eq_zero_iff_of_nonpos np).1 (le_antisymm (Finset.sum_nonpos np) ge) d
        (Finset.mem_univ _)
  refine ⟨zero, fun x d h4 h => ?_⟩
  have h0 := zero x (Or.inl h4) d
  have h1 := k4 x h4 d
  have h2 : rotK A u (x + step d) (d + 2) = 0 := by
    unfold rotK
    rw [h, sub_self]
  unfold diffF at h0
  omega

theorem rowK2_of (hL : rowL1) (hH : rowH1) : rowK2 := by
  intro n A u hagg
  have hz := (hH n A u hagg).1
  have hb := rotCount_bounds_holds n A u hagg
  have first : ∀ x ∈ A, rotCount A u x = u x → 0 < u (x - step 0) := by
    intro x hx h0
    by_contra hc
    have hu : u (x - step 0) = 0 := by omega
    have F := hz x (Or.inr ⟨h0, hx⟩)
    have hS : mulI (x - ![1, 0]) ∈ A := by
      by_contra hn
      have h := cff_sum hL hagg x
      rw [Finset.sum_eq_zero (fun d _ => F d), Set.indicator_of_mem hx, Set.indicator_of_notMem hn] at h
      omega
    have hv : 0 < rotCount A u (x - step 0) := by
      have e : x - step 0 = x - ![1, 0] := rfl
      rw [e]
      unfold rotCount
      rw [Set.indicator_of_mem hS, Pi.one_apply]
      omega
    have h1 : 0 < rotK A u (x - step 0) 0 := by
      have c : (![3, 0, 1, 2] : Fin 4 → ℤ) 0 = 3 := by decide
      unfold rotK dep
      rw [c, hu]
      omega
    have h2 : rotK A u x 2 = 0 := by
      unfold rotK
      rw [h0, sub_self]
    have h3 : x + step 2 = x - step 0 := by
      have : step 2 = -step 0 := by decide
      rw [this, ← sub_eq_add_neg]
    have h4 := F 2
    have h5 : (2 : Fin 4) + 2 = 0 := by decide
    unfold diffF at h4
    rw [h3, h5, h2] at h4
    omega
  refine ⟨first, fun z h4 => ?_⟩
  set w := mulI (mulI (mulI z)) with hw
  have horb : ((rotCount A u z : ℤ) - (u z : ℤ)) + ((rotCount A u (mulI z) : ℤ) - (u (mulI z) : ℤ))
      + ((rotCount A u (mulI (mulI z)) : ℤ) - (u (mulI (mulI z)) : ℤ)) + ((rotCount A u w : ℤ) - (u w : ℤ))
      = A.indicator (fun _ => (1 : ℤ)) z + A.indicator (fun _ => (1 : ℤ)) (mulI z)
        + A.indicator (fun _ => (1 : ℤ)) (mulI (mulI z)) + A.indicator (fun _ => (1 : ℤ)) w := by
    have h := hb.2 z
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_succ,
      Function.iterate_zero, Function.comp_apply, id_eq] at h
    exact h
  have i0 := cff_ind A z
  have i1 := cff_ind A (mulI z)
  have i2 := cff_ind A (mulI (mulI z))
  have i3 := cff_ind A w
  have d1 := (hb.1 (mulI z)).1
  have d2 := (hb.1 (mulI (mulI z))).1
  have d3 := (hb.1 w).1
  have hwA : w ∈ A := by
    by_contra hn
    rw [Set.indicator_of_notMem hn] at horb
    omega
  have hw0 : rotCount A u w = u w := by omega
  have hpos := first w hwA hw0
  have hv : 0 < rotCount A u (w - step 0) := hpos.trans_le (hb.1 _).1
  have e : mulI (w - step 0) = z - step 1 := by
    funext i
    fin_cases i <;> simp [hw, mulI, step]
  unfold rotCount at hv
  rw [e] at hv
  by_contra hn
  have hu : u (z - step 1) = 0 := Nat.eq_zero_of_not_pos fun h => hn (used_mem hagg _ h)
  rw [hu, Set.indicator_of_notMem hn] at hv
  omega

end FinalRotors

#print axioms FinalRotors.rowL1_holds
#print axioms FinalRotors.rowH1_of
#print axioms FinalRotors.rowK2_of
