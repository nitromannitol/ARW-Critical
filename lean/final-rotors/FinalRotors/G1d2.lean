import FinalRotors.X5
import FinalRotors.G1a0
import FinalRotors.G1c2

/-!
Two minimisers that reach the grid from every dual vertex are equal (`canonUnique`).
-/

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace G1d2

lemma half_step {β : Fin 2 → Z2 → ℝ} (h : Half β) (x : Z2) (d : Fin 4) :
    stepVal β x d = 1 / 2 ∨ stepVal β x d = -(1 / 2) := by
  unfold stepVal
  split_ifs
  · exact h _ _
  · exact h _ _
  · rcases h 0 (x - unitStep 0) with a | a <;> rw [a] <;> norm_num
  · rcases h 1 (x - unitStep 1) with a | a <;> rw [a] <;> norm_num

lemma half_dual {η : Fin 2 → Z2 → ℝ} (h : Half η) : Half (dualRot η) := by
  intro i f
  unfold dualRot
  split_ifs
  · rcases h 1 (f + unitStep 0) with a | a <;> rw [a] <;> norm_num
  · exact h _ _

lemma dual_sub (q k ℓ : Z2) (F1 F2 a : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal (dualRot (fun i y => F2 i y - F1 i y)) x d
      = stepVal (dualRot (etaOf q k ℓ F2 a)) x d - stepVal (dualRot (etaOf q k ℓ F1 a)) x d := by
  unfold stepVal dualRot etaOf
  split_ifs <;> first | ring1 | contradiction

lemma dual_sub' (F G : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal (dualRot (fun i y => F i y - G i y)) x d
      = stepVal (dualRot F) x d - stepVal (dualRot G) x d := by
  unfold stepVal dualRot
  split_ifs <;> first | ring1 | contradiction

lemma stepVal_grad (H : Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal (gradF H) x d = H (x + step d) - H x := by
  have h0 : step 0 = unitStep 0 := by decide
  have h1 : step 1 = unitStep 1 := by decide
  have h2 : step 2 = -unitStep 0 := by decide
  have h3 : step 3 = -unitStep 1 := by decide
  fin_cases d
  · simp [stepVal, gradF, h0]
  · simp [stepVal, gradF, h1]
  · simp [stepVal, gradF, h2, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
      ← sub_eq_add_neg]
  · simp [stepVal, gradF, h3, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, ← sub_eq_add_neg]

end G1d2

open G1d2 in
theorem canonUnique_holds : canonUnique := by
  intro q m c hq hc k ℓ hkl F a hF ha hη h cyc hG F1 F2 h1 h2 r1 r2
  have q0 : q ≠ 0 := by
    intro e
    have h5 := hq.1
    rw [e, show toC (0 : Z2) = 0 by apply Complex.ext <;> simp [toC], norm_zero] at h5
    norm_num at h5
  have half : ∀ F', IsMinE q m c k F' → Half (etaOf q k ℓ F' a) := fun F' hF' => by
    have e : energy q F' = energy q F := le_antisymm (hF'.2 F hF.1) (hF.2 F' hF'.1)
    have hE : etaEnergy := etaEnergy_of torusBasics_holds
    refine (hE q m c hq k ℓ hkl F' a hF'.1 ha).2.1 ?_
    rw [e]
    exact (hE q m c hq k ℓ hkl F a hF.1 ha).2.2 hη
  set D : Fin 2 → Z2 → ℝ := fun i x => F2 i x - F1 i x with hD
  obtain ⟨fin, -, -, -, stream⟩ := torusBasics_holds q q0
  have Dper : Periodic q D := fun i x z => by
    simp only [hD, h2.1.per i x z, h1.1.per i x z]
  have Ddiv : ∀ x, divg D x = 0 := fun x => by
    have a1 := h1.1.sol x
    have a2 := h2.1.sol x
    unfold divg at a1 a2 ⊢
    rw [Fin.sum_univ_two] at a1 a2 ⊢
    simp only [hD]
    linarith
  have Dmean : mean q D = 0 := by
    have split : mean q D = mean q F2 - mean q F1 := by
      unfold mean
      rw [finsum_mem_eq_finite_toFinset_sum _ fin, finsum_mem_eq_finite_toFinset_sum _ fin,
        finsum_mem_eq_finite_toFinset_sum _ fin, ← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hD]
      push_cast
      ring
    rw [split, h1.1.mean_zero, h2.1.mean_zero, sub_zero]
  obtain ⟨H, Hper, hH⟩ := stream D Dper Ddiv Dmean
  have diff : ∀ (x : Z2) (d : Fin 4), H (x + step d) - H x = stepVal (dualRot D) x d := fun x d => by
    rw [← stepVal_grad, hH]
  -- the stream is constant on the grid
  have edge : ∀ (j : Fin 2) (n : ℕ) (z : Z2),
      H ((cyc j).x n + mulG q z) = H ((cyc j).x (n + 1) + mulG q z) := fun j n z => by
    have e := diff ((cyc j).x n) ((cyc j).d n)
    rw [← (cyc j).next, hD, dual_sub', hG.fixed F2 h2, hG.fixed F1 h1, sub_self] at e
    rw [Hper, Hper]
    linarith
  set v0 := (cyc 0).x 0 with hv0
  have mem0 : v0 ∈ onGrid q cyc := ⟨0, 0, 0, by
    rw [show mulG q 0 = 0 by funext i; fin_cases i <;> simp [mulG], add_zero]⟩
  have onC : ∀ v ∈ onGrid q cyc, H v = H v0 := by
    intro v hv
    have conn := (cycleGrid_holds q q0 h cyc hG.cross).1 v0 mem0 v hv
    clear hv
    induction conn with
    | refl => rfl
    | tail _ st ih =>
      obtain ⟨j, n, z, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := st
      · rw [e2, ← edge, ← e1, ih]
      · rw [e1, edge, ← e2, ih]
  -- it is monotone along the arrows of either field
  have down : ∀ f g, DStep (dualRot (etaOf q k ℓ F1 a)) f g → H g ≤ H f := by
    rintro f g ⟨d, rfl, pos⟩
    have e := diff f d
    rw [hD, dual_sub q k ℓ F1 F2 a] at e
    have b1 := half_step (half_dual (half F1 h1)) f d
    have b2 := half_step (half_dual (half F2 h2)) f d
    rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;> linarith
  have up : ∀ f g, DStep (dualRot (etaOf q k ℓ F2 a)) f g → H f ≤ H g := by
    rintro f g ⟨d, rfl, pos⟩
    have e := diff f d
    rw [hD, dual_sub q k ℓ F1 F2 a] at e
    have b1 := half_step (half_dual (half F1 h1)) f d
    have b2 := half_step (half_dual (half F2 h2)) f d
    rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;> linarith
  have const : ∀ f, H f = H v0 := by
    intro f
    obtain ⟨v, hv, p1⟩ := r1 f
    obtain ⟨w, hw, p2⟩ := r2 f
    have l1 : H v ≤ H f := by
      clear hv
      induction p1 with
      | refl => exact le_rfl
      | tail _ st ih => exact (down _ _ st).trans ih
    have l2 : H f ≤ H w := by
      clear hw
      induction p2 with
      | refl => exact le_rfl
      | tail _ st ih => exact ih.trans (up _ _ st)
    rw [onC v hv] at l1
    rw [onC w hw] at l2
    exact le_antisymm l2 l1
  have zero : ∀ i f, dualRot D i f = 0 := fun i f => by
    rw [← hH]
    show H (f + unitStep i) - H f = 0
    rw [const, const f, sub_self]
  funext i x
  have e : D i x = 0 := by
    fin_cases i
    · have z := zero 1 (x - unitStep 1)
      simpa [dualRot] using z
    · have z := zero 0 (x - unitStep 0)
      simpa [dualRot] using z
  simp only [hD] at e
  show F1 i x = F2 i x
  linarith

end FinalRotors

#print axioms FinalRotors.canonUnique_holds
