/-
Symmetry in final rotors: the cost of a closed medial walk is the number of its switches with
`η = -1/2` minus a quarter of its turning.
-/
import FinalRotors.F

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace F4a

private lemma step_ne : ∀ d : Fin 4, step d ≠ 0 := by decide

private lemma step_opp : ∀ d : Fin 4, step (d + 2) = -step d := by decide

private lemma mpos_eq (x y : Z2) (d e : Fin 4) (h : mpos x d = mpos y e) :
    (x = y ∧ d = e) ∨ (y = x + step d ∧ e = d + 2) := by
  have h' : 2 • x + step d = 2 • y + step e := congrArg Subtype.val h
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at h0 h1
  have key : (d = e ∧ x 0 = y 0 ∧ x 1 = y 1) ∨ (e = d + 2 ∧ y 0 = x 0 + step d 0 ∧ y 1 = x 1 + step d 1) := by
    clear h h'
    revert h0 h1
    fin_cases d <;> fin_cases e <;> simp [step] <;> omega
  rcases key with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · refine Or.inl ⟨?_, a⟩
    funext i; fin_cases i <;> assumption
  · refine Or.inr ⟨?_, a⟩
    funext i; fin_cases i
    exacts [b, c]

private lemma rev (F : Fin 2 → Z2 → ℝ) (v : Z2) (d : Fin 4) : stepVal F (v + step d) (d + 2) = -stepVal F v d := by
  have u0 : unitStep 0 = step 0 := by decide
  have u1 : unitStep 1 = step 1 := by decide
  have s2 : step 2 = -step 0 := by decide
  have s3 : step 3 = -step 1 := by decide
  fin_cases d <;> simp [stepVal, u0, u1, s2, s3, sub_eq_add_neg]

private lemma grad (P : Z2 → ℝ) (F : Fin 2 → Z2 → ℝ) (h : ∀ i x, F i x = P (x + unitStep i) - P x) (x : Z2)
    (d : Fin 4) : stepVal F x d = P (x + step d) - P x := by
  have u0 : unitStep 0 = step 0 := by decide
  have u1 : unitStep 1 = step 1 := by decide
  have s2 : step 2 = -step 0 := by decide
  have s3 : step 3 = -step 1 := by decide
  fin_cases d <;> simp [stepVal, h, u0, u1, s2, s3, sub_eq_add_neg, add_comm]

private lemma turn_left : ∀ d : Fin 4, turn d (d - 1 + 2) = 1 := by decide

private lemma turn_right : ∀ d : Fin 4, turn d (d - 1) = -1 := by decide

end F4a

open F4a in
/-- The cost formula for a closed medial walk. -/
theorem medialFormula_holds : medialFormula := by
  intro q m T k ℓ _ hcomp h w
  obtain ⟨P, hPper, hP⟩ := T.al0_grad ℓ
  set σ : ℂ := (toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q) with hσ
  have mBdef : ∀ x d, mB T k ℓ x d = stepVal (T.E0 k) x d + (σ * (starRingEnd ℂ) (toC (step d))).re := fun _ _ => rfl
  have const : ∀ x d, stepVal (constField σ) x d = (σ * (starRingEnd ℂ) (toC (step d))).re := by
    intro x d
    fin_cases d <;> simp [stepVal, constField, step, toC, Complex.mul_re]
  have eta : ∀ x d, stepVal (etaK T k ℓ) x d = mB T k ℓ x d + (P (x + step d) - P x) := by
    intro x d
    have h1 : stepVal (etaK T k ℓ) x d
        = stepVal (T.E0 k) x d + stepVal (T.al0 ℓ) x d + stepVal (constField σ) x d := by
      unfold stepVal etaK
      rw [← hσ]
      split_ifs <;> ring
    rw [h1, grad P _ hP, const, mBdef]; ring
  have half : ∀ x d, stepVal (etaK T k ℓ) x d = 1 / 2 ∨ stepVal (etaK T k ℓ) x d = -(1 / 2) := by
    intro x d
    have H : ∀ i y, etaK T k ℓ i y = 1 / 2 ∨ etaK T k ℓ i y = -(1 / 2) := T.half k ℓ hcomp
    have N : ∀ i y, -etaK T k ℓ i y = 1 / 2 ∨ -etaK T k ℓ i y = -(1 / 2) := by
      intro i y
      rcases H i y with h' | h'
      · exact Or.inr (by rw [h'])
      · exact Or.inl (by rw [h', neg_neg])
    unfold stepVal
    split_ifs
    exacts [H _ _, H _ _, N _ _, N _ _]
  have mBrev : ∀ x d, mB T k ℓ (x + step d) (d + 2) = -mB T k ℓ x d := by
    intro x d
    have h1 : (σ * (starRingEnd ℂ) (toC (step (d + 2)))).re = -(σ * (starRingEnd ℂ) (toC (step d))).re := by
      have h2 : toC (step (d + 2)) = -toC (step d) := by
        rw [step_opp]; apply Complex.ext <;> simp [toC]
      rw [h2, map_neg, mul_neg, Complex.neg_re]
    rw [mBdef, mBdef, rev, h1]; ring
  have mBper : ∀ x z d, mB T k ℓ (x + mulG q z) d = mB T k ℓ x d := by
    intro x z d
    have hFp : ∀ i j, T.E0 k i (x + mulG q z - unitStep j) = T.E0 k i (x - unitStep j) := by
      intro i j; rw [add_sub_right_comm]; exact T.E0_per _ _ _ _
    have h1 : stepVal (T.E0 k) (x + mulG q z) d = stepVal (T.E0 k) x d := by
      unfold stepVal
      rw [T.E0_per, T.E0_per, hFp, hFp]
    rw [mBdef, mBdef, h1]
  set μ : ℕ → ℝ := fun n => mB T k ℓ (w.x n) (w.d n) with hμ
  set neg : ℕ → Prop := fun n =>
    w.x (n + 1) ≠ w.x n ∧ stepVal (etaK T k ℓ) (w.x n) (w.d n - 1) = -(1 / 2) with hneg
  classical
  have each : ∀ n, acost T k ℓ (w.x n) (w.d n)
      = -((turn (w.d n) (w.d (n + 1)) : ℤ) : ℝ) / 4 + (μ n - μ (n + 1)) / 2 + (P (w.x (n + 1)) - P (w.x n))
        + (if neg n then 1 else 0) := by
    intro n
    have hcost : acost T k ℓ (w.x n) (w.d n) = 1 / 4 + (μ n - mB T k ℓ (w.x n) (w.d n - 1)) / 2 := rfl
    rcases mpos_eq _ _ _ _ (w.next n).symm with ⟨hx, hd⟩ | ⟨hx, hd⟩
    · have h1 : μ (n + 1) = mB T k ℓ (w.x n) (w.d n - 1) := by simp only [hμ, ← hx, ← hd]
      have h2 : ¬neg n := fun h' => h'.1 hx.symm
      rw [if_neg h2, hcost, h1, ← hd, turn_right, ← hx]
      push_cast; ring
    · have h1 : μ (n + 1) = -mB T k ℓ (w.x n) (w.d n - 1) := by
        simp only [hμ, hx, hd]; exact mBrev _ _
      have h2 : w.x (n + 1) ≠ w.x n := by
        rw [hx]; simpa using step_ne (w.d n - 1)
      have h3 := eta (w.x n) (w.d n - 1)
      rw [← hx] at h3
      rw [hcost, h1, hd, turn_left]
      rcases half (w.x n) (w.d n - 1) with h4 | h4
      · have h5 : ¬neg n := fun h' => by
          have := h'.2
          rw [h4] at this
          norm_num at this
        rw [if_neg h5]
        push_cast; linarith
      · rw [if_pos (show neg n from ⟨h2, h4⟩)]
        push_cast; linarith
  have xlen : w.x w.len = w.x 0 + mulG q h := by simpa using w.winding 0
  have dlen : w.d w.len = w.d 0 := by simpa using w.dper 0
  have t1 : ∑ n ∈ Finset.range w.len, (μ n - μ (n + 1)) = 0 := by
    have h1 : μ w.len = μ 0 := by simp only [hμ, xlen, dlen]; exact mBper _ _ _
    rw [Finset.sum_range_sub', h1, sub_self]
  have t2 : ∑ n ∈ Finset.range w.len, (P (w.x (n + 1)) - P (w.x n)) = 0 := by
    rw [Finset.sum_range_sub (fun n => P (w.x n)), xlen, hPper, sub_self]
  have t3 : ∑ n ∈ Finset.range w.len, (if neg n then (1 : ℝ) else 0) = w.negCount (etaK T k ℓ) := by
    rw [Finset.sum_boole]
    have e : {n | n < w.len ∧ w.x (n + 1) ≠ w.x n ∧ stepVal (etaK T k ℓ) (w.x n) (w.d n - 1) = -(1 / 2)}
        = ↑((Finset.range w.len).filter neg) := by
      ext n; simp [hneg]
    rw [MWalk.negCount, e, Set.ncard_coe_finset]
  have t4 : ∑ n ∈ Finset.range w.len, -((turn (w.d n) (w.d (n + 1)) : ℤ) : ℝ) / 4 = -(w.turning : ℝ) / 4 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, MWalk.turning, Int.cast_sum]
  unfold MWalk.cost
  simp only [each, Finset.sum_add_distrib]
  rw [t4, ← Finset.sum_div, t1, t2, t3]
  ring

#print axioms medialFormula_holds

end FinalRotors
