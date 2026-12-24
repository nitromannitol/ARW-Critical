/-
`LineGreen` (l.131-132): the Green function of the walk on an interval, by the explicit formula.
The formula is a right inverse of `1 - P`; no transience is needed. The entries of `P` are computed
as in the proof of the least solutions on the line of the hyperuniformity project.
-/
import PairedD1.Chain.LineTransient
import PairedD1.Pile.Statements
import ArwStacks.BitLawsStationary

open MeasureTheory ArwStacks ArwDensity ArwHyper
open scoped Matrix

namespace ArwPaired

namespace LineGreenProof

lemma lineZ_p (m : ℕ) (i : Fin m) (a : Bool) : (((lineZ m).p i a).toReal) = 1 / 2 := by
  change ((coin (1 / 2)) a).toReal = 1 / 2
  have h : min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹ := BitLaws.half_le
  cases a
  · change (1 - min (ENNReal.ofReal (1 / 2)) 1).toReal = 1 / 2
    rw [h, ENNReal.one_sub_inv_two]; simp
  · change (min (ENNReal.ofReal (1 / 2)) 1).toReal = 1 / 2
    rw [h]; simp

/-- `P` on a function that vanishes at the two sinks `-1` and `m`. -/
lemma mulVec_line (m : ℕ) (f : ℝ → ℝ) (h0 : f (-1) = 0) (hm : f m = 0) (i : Fin m) :
    ((lineZ m).P *ᵥ fun j : Fin m => f j.1) i = (f (i.1 + 1) + f ((i.1 : ℝ) - 1)) / 2 := by
  have hi := i.2
  have h1 : (∑ j : Fin m, (if j.1 = i.1 + 1 then (1 / 2 : ℝ) else 0) * f j.1)
      = f (i.1 + 1) / 2 := by
    have := LineAux.sum_ite_val (m := m) (fun k => f k / 2) (i.1 + 1)
    simp only [ite_mul, zero_mul, one_div_mul_eq_div]
    rw [this]
    split
    · push_cast; ring
    · have h : i.1 + 1 = m := by omega
      have : (i.1 : ℝ) + 1 = m := by exact_mod_cast h
      rw [this, hm, zero_div]
  have h2 : (∑ j : Fin m, (if j.1 + 1 = i.1 then (1 / 2 : ℝ) else 0) * f j.1)
      = f ((i.1 : ℝ) - 1) / 2 := by
    by_cases h : i.1 = 0
    · simp [h, h0]
    · have e : ∀ j : Fin m, (j.1 + 1 = i.1) = (j.1 = i.1 - 1) := fun j => propext (by omega)
      simp only [e, ite_mul, zero_mul, one_div_mul_eq_div]
      rw [LineAux.sum_ite_val (m := m) (fun k => f k / 2) (i.1 - 1), ite_eq_left (by omega),
        Nat.cast_sub (by omega), Nat.cast_one]
  simp only [Matrix.mulVec, dotProduct, LineAux.lineZ_P, add_mul, Finset.sum_add_distrib]
  rw [h1, h2]
  ring

/-- `(x + 1) (n - x)`, the expected number of visits in all from `x`. -/
def total (n : ℕ) (x : ℝ) : ℝ := (x + 1) * (n - x)

lemma one_sub_P_total (n : ℕ) (i : Fin n) :
    ((1 - (lineZ n).P) *ᵥ fun j : Fin n => total n j.1) i = 1 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    mulVec_line n (total n) (by simp [total]) (by simp [total])]
  unfold total
  ring

noncomputable def kern (n : ℕ) (x y : ℝ) : ℝ := 2 * (min x y + 1) * (n - max x y) / (n + 1)

noncomputable def kmat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => kern n i.1 j.1

lemma one_sub_P_kmat (n : ℕ) : (1 - (lineZ n).P) * kmat n = 1 := by
  ext i j
  have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
  have hjn : (j.1 : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hP : ((lineZ n).P * kmat n) i j
      = (kern n (i.1 + 1) j.1 + kern n ((i.1 : ℝ) - 1) j.1) / 2 := by
    refine mulVec_line n (fun x => kern n x j.1) ?_ ?_ i
    · unfold kern
      rw [min_eq_left (by linarith : (-1 : ℝ) ≤ j.1)]
      simp
    · unfold kern
      rw [max_eq_left (by linarith : (j.1 : ℝ) ≤ n)]
      simp
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, hP, Matrix.one_apply]
  change kern n i.1 j.1 - _ = _
  unfold kern
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · have h' : (i.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast h
    rw [ite_eq_right (fun e => h.ne (congrArg Fin.val e)),
      min_eq_left (by linarith : (i.1 : ℝ) ≤ j.1), max_eq_right (by linarith : (i.1 : ℝ) ≤ j.1),
      min_eq_left h', max_eq_right h',
      min_eq_left (by linarith : (i.1 : ℝ) - 1 ≤ j.1),
      max_eq_right (by linarith : (i.1 : ℝ) - 1 ≤ j.1)]
    ring
  · have e : i = j := Fin.ext h
    subst e
    rw [ite_eq_left rfl, min_self, max_self,
      min_eq_right (by linarith : (i.1 : ℝ) ≤ i.1 + 1),
      max_eq_left (by linarith : (i.1 : ℝ) ≤ i.1 + 1),
      min_eq_left (by linarith : (i.1 : ℝ) - 1 ≤ i.1),
      max_eq_right (by linarith : (i.1 : ℝ) - 1 ≤ i.1)]
    field_simp
    ring
  · have h' : (j.1 : ℝ) + 1 ≤ i.1 := by exact_mod_cast h
    rw [ite_eq_right (fun e => h.ne' (congrArg Fin.val e)),
      min_eq_right (by linarith : (j.1 : ℝ) ≤ i.1), max_eq_left (by linarith : (j.1 : ℝ) ≤ i.1),
      min_eq_right (by linarith : (j.1 : ℝ) ≤ i.1 + 1),
      max_eq_left (by linarith : (j.1 : ℝ) ≤ i.1 + 1),
      min_eq_right (by linarith : (j.1 : ℝ) ≤ i.1 - 1),
      max_eq_left (by linarith : (j.1 : ℝ) ≤ i.1 - 1)]
    ring

lemma green_eq (n : ℕ) : (lineZ n).green = kmat n :=
  Matrix.inv_eq_right_inv (one_sub_P_kmat n)

end LineGreenProof

open LineGreenProof in
theorem LineGreen_holds : LineGreen := by
  intro n
  have hval : ∀ i j : Fin n, (lineZ n).green i j
      = 2 * (((min i.1 j.1 : ℕ) : ℝ) + 1) * ((n : ℝ) - ((max i.1 j.1 : ℕ) : ℝ)) / ((n : ℝ) + 1) := by
    intro i j
    rw [green_eq]
    change kern n i.1 j.1 = _
    unfold kern
    rw [Nat.cast_min, Nat.cast_max]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨hval, fun i => ?_, fun i j => ⟨?_, ?_, ?_⟩⟩
  · have hleft : kmat n * (1 - (lineZ n).P) = 1 := mul_eq_one_comm.1 (one_sub_P_kmat n)
    have h1 : (1 - (lineZ n).P) *ᵥ (fun j : Fin n => total n j.1) = fun _ => 1 :=
      funext (one_sub_P_total n)
    have h2 : kmat n *ᵥ (fun _ => (1 : ℝ)) = fun j : Fin n => total n j.1 := by
      rw [← h1, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
    have h3 := congrFun h2 i
    simp only [Matrix.mulVec, dotProduct, mul_one] at h3
    rw [green_eq]
    exact h3
  · rw [hval]
    have h : ((max i.1 j.1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (max_lt i.2 j.2).le
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hn.le
  · rw [hval, hval, min_self, max_self]
    have hj : (j.1 : ℝ) ≤ n := by exact_mod_cast j.2.le
    have h1 : ((min i.1 j.1 : ℕ) : ℝ) ≤ j.1 := by exact_mod_cast min_le_right _ _
    have h2 : (j.1 : ℝ) ≤ ((max i.1 j.1 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have h3 : ((max i.1 j.1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (max_lt i.2 j.2).le
    refine div_le_div_of_nonneg_right ?_ hn.le
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  · rw [hval, min_self, max_self, div_le_iff₀ hn]
    have hj : (j.1 : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
    nlinarith [sq_nonneg ((j.1 : ℝ) + 1 - ((n : ℝ) - j.1))]

end ArwPaired

#print axioms ArwPaired.LineGreen_holds
