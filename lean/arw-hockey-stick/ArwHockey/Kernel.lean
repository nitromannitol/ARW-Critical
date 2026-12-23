import ArwHockey.StepSupport

/-!
One step of the driven chain as a transition kernel: linearity in the law, and the kernel from a
single stable configuration is a probability.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity
open scoped Topology NNReal

namespace ArwHockey

variable {d : ℕ} {lam : ℝ} {V : Finset (Site d)}

/-- The step is linear: it is the average of the steps from the single configurations. -/
lemma driven_eq_sum (p : (V → Bool) → ℝ) (y : V → Bool) :
    driven d lam V p y = ∑ x, p x * driven d lam V (Pi.single x 1) y := by
  have h : ∀ x, driven d lam V (Pi.single x 1) y =
      (∑ i : V, lawFrom (grid d lam V) (addParticle (ofPattern x) i) y) / (V.card : ℝ) :=
    fun x => by simp only [driven, addAt_single]
  simp only [h]
  simp only [driven, addAt_eq, mul_div_assoc', Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]

lemma step_nonneg (hd : 1 ≤ d) (hlam : 0 < lam) (x y : V → Bool) :
    0 ≤ driven d lam V (Pi.single x 1) y := by
  have hN := gridAdmissible d hd lam hlam V
  simp only [driven, addAt_single]
  exact div_nonneg (Finset.sum_nonneg fun i _ => lawFrom_nonneg hN _ _) (Nat.cast_nonneg _)

lemma sum_step (hd : 1 ≤ d) (hlam : 0 < lam) (hV : V.Nonempty) (x : V → Bool) :
    ∑ y, driven d lam V (Pi.single x 1) y = 1 := by
  have hN := gridAdmissible d hd lam hlam V
  have hc : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.card_pos.ne'
  simp only [driven, addAt_single]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [sum_lawFrom hN]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one, div_self hc]

lemma chain_zero : chain d lam V 0 = Pi.single (fun _ => false) 1 := rfl

lemma chain_succ (k : ℕ) (y : V → Bool) :
    chain d lam V (k + 1) y =
      ∑ x, chain d lam V k x * driven d lam V (Pi.single x 1) y := by
  have h : chain d lam V (k + 1) = driven d lam V (chain d lam V k) := by
    unfold chain
    rw [Function.iterate_succ_apply']
  rw [h, driven_eq_sum]

end ArwHockey
