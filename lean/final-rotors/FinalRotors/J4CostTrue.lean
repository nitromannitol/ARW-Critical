/-
Symmetry in final rotors, the phase correction and `j4_costRef`: for the true
system, and for a third reference, the two edges that start at `y` cost at most twice the loss at `y`.
In both cases the loss is half the sum of the costs of the four edges at `y`, and each cost is nonnegative.
-/
import FinalRotors.J4
import FinalRotors.J1c
import FinalRotors.J1d

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace J4CostTrue

private lemma int_cost (a : ℤ) (s t : ℝ) (hs : s = 1 / 2 ∨ s = -(1 / 2)) (ht : t = 1 / 2 ∨ t = -(1 / 2)) :
    0 ≤ (a : ℝ) * ((a : ℝ) - (s - t)) := by
  have h1 : (0 : ℤ) ≤ a * (a - 1) := by
    rcases le_or_gt a 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have h2 : (0 : ℤ) ≤ a * (a + 1) := by
    rcases lt_or_ge a 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg h (by omega)
  have h1' : (0 : ℝ) ≤ (a : ℝ) * ((a : ℝ) - 1) := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ (a : ℝ) * ((a : ℝ) + 1) := by exact_mod_cast h2
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num <;>
    nlinarith [mul_self_nonneg (a : ℝ)]

private lemma stepVal_add {F G H : Fin 2 → Z2 → ℝ} (h : ∀ i x, F i x = G i x + H i x) (x : Z2) (d : Fin 4) :
    stepVal F x d = stepVal G x d + stepVal H x d := by
  unfold stepVal; split_ifs <;> rw [h] <;> ring

private lemma eta_split {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k ℓ : Z2) (i : Fin 2) (x : Z2) :
    etaRef T k ℓ i x = T.E ζ k i x + T.al ζ ℓ i x := by
  have h : (toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)
      = (ζ - toC k) / (starRingEnd ℂ) (toC q) + (toC ℓ + hhalf - ζ) / (starRingEnd ℂ) (toC q) := by
    rw [← add_div]; congr 1; ring
  simp only [etaRef, TorusFields.E, TorusFields.al]
  rw [h, constField_add]; ring

/-- If `L` is minus the sum over the four directions of `a (h - η - a) / 2`, with `a` the value of `A k`, and
the four edges at `y` have nonnegative cost, then the two edges that start at `y` cost at most `2 L`. -/
private lemma four {q m : Z2} (T : TorusFields q m) (A : Z2 → Fin 2 → Z2 → ℤ) (h : Fin 2 → Z2 → ℝ)
    (k ℓ y : Z2) (hn : ∀ d : Fin 4, 0 ≤ j4cost T A h k ℓ (edgeOf y d)) (L : ℝ)
    (hL : L = -∑ d : Fin 4, (flowZ (A k) y d : ℝ) *
      ((stepVal h y d - stepVal (etaRef T k ℓ) y d - (flowZ (A k) y d : ℝ)) / 2)) :
    0 ≤ L ∧ ∑ i : Fin 2, j4cost T A h k ℓ (y, i) ≤ 2 * L := by
  have key : ∀ d : Fin 4, (flowZ (A k) y d : ℝ) *
      ((stepVal h y d - stepVal (etaRef T k ℓ) y d - (flowZ (A k) y d : ℝ)) / 2)
      = -(j4cost T A h k ℓ (edgeOf y d)) / 2 := by
    intro d
    fin_cases d <;> simp only [flowZ, stepVal, edgeOf, j4cost, Fin.reduceFinMk, Fin.reduceEq, reduceIte] <;>
      push_cast <;> ring
  have h0 : edgeOf y 0 = (y, 0) := by simp [edgeOf]
  have h1 : edgeOf y 1 = (y, 1) := by simp [edgeOf]
  have n0 := hn 0
  have n1 := hn 1
  have n2 := hn 2
  have n3 := hn 3
  rw [Finset.sum_congr rfl fun d _ => key d, Fin.sum_univ_four, h0, h1] at hL
  rw [h0] at n0
  rw [h1] at n1
  rw [Fin.sum_univ_two]
  constructor <;> linarith

end J4CostTrue

open J4CostTrue

theorem j4_costTrue_holds : j4_costTrue := by
  intro q m T hq0 lam θ B X hX y hy hN k ℓ hc
  have hbox : ∀ v ∈ Set.Icc y y, v ∈ B ∧ ∀ d, v + step d ∈ B := by
    intro v hv
    rw [Set.Icc_self, Set.mem_singleton_iff] at hv
    subst hv
    exact ⟨hy, hN⟩
  have hflow := (j1_true_holds q m T hq0 lam θ B X hX y y hbox k).2.1 y (Set.left_mem_Icc.2 le_rfl)
  have edge : ∀ i x, x ∈ B → x + unitStep i ∈ B → 0 ≤ j4cost T (ATrue T X lam θ) X.η k ℓ (x, i) := by
    intro i x hx hx'
    unfold j4cost
    exact int_cost _ _ _ (hX.half i x hx hx') (T.half k ℓ hc i x)
  have back : ∀ i : Fin 2, y - unitStep i ∈ B →
      0 ≤ j4cost T (ATrue T X lam θ) X.η k ℓ (y - unitStep i, i) :=
    fun i h => edge i _ h (by rwa [sub_add_cancel])
  refine four T (ATrue T X lam θ) X.η k ℓ y (fun d => ?_) _ ?_
  · have hd := hN d
    fin_cases d
    · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, step0_eq] at hd
      exact edge 0 y hy hd
    · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, step1_eq] at hd
      exact edge 1 y hy hd
    · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, step2_eq, ← sub_eq_add_neg] at hd
      exact back 0 hd
    · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, step3_eq, ← sub_eq_add_neg] at hd
      exact back 1 hd
  · unfold lossF
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hflow d, stepVal_add (eta_split T (zetaAt T lam θ y) k ℓ) y d]
    unfold Eref
    ring

theorem j4_costRef_holds : j4_costRef := by
  intro q m T hq0 ζ y k ℓ k2 ℓ2 hc hc2
  have hA : ∀ d, (flowZ (ARef T k k2) y d : ℝ) = stepVal (T.E ζ k2) y d - stepVal (T.E ζ k) y d := by
    intro d
    have h := stepVal_add (F := T.E ζ k2) (G := T.E ζ k) (H := fun i x => (ARef T k k2 i x : ℝ))
      (fun i x => by rw [(j1_ref_holds q m T hq0 k k2).1 ζ i x]; ring) y d
    rw [cast_flowZ]; linarith
  refine four T (fun k => ARef T k k2) (etaRef T k2 ℓ2) k ℓ y (fun d => ?_) _ ?_
  · unfold j4cost
    exact int_cost _ _ _ (T.half k2 ℓ2 hc2 _ _) (T.half k ℓ hc _ _)
  · unfold pairF
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hA d, stepVal_add (eta_split T ζ k2 ℓ2) y d, stepVal_add (eta_split T ζ k ℓ) y d]
    ring

end FinalRotors

#print axioms FinalRotors.j4_costTrue_holds
#print axioms FinalRotors.j4_costRef_holds
