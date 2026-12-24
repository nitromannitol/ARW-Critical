/-
The fair walk on an interval, killed at both ends, is transient: `(x + 1) (m - x)` drops by one in
mean at every step.
-/
import PairedD1.Pile.Statements

open Filter MeasureTheory ArwStacks
open scoped Topology ENNReal Matrix

namespace ArwPaired

namespace LineAux

open ArwHyper

/-! ### The walk on an interval leaves it -/

/-- `(x + 1) (m - x)` -/
def lyap (m : ℕ) (x : ℝ) : ℝ := (x + 1) * (m - x)

lemma coin_half (b : Bool) : ((coin (1 / 2)) b).toReal = 1 / 2 := by
  have h : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h1 : min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹ := by
    rw [h]; exact min_eq_left (ENNReal.inv_le_one.2 one_le_two)
  cases b <;> simp [coin, ENNReal.one_sub_inv_two]

lemma lineZ_P (m : ℕ) (i j : Fin m) :
    (lineZ m).P i j = (if j.1 = i.1 + 1 then 1 / 2 else 0)
      + (if j.1 + 1 = i.1 then 1 / 2 else 0) := by
  have ht : ((lineZ m).head i true = some j) ↔ j.1 = i.1 + 1 := by
    simp only [lineZ, Bool.cond_true]
    split
    · rw [Option.some_inj, Fin.ext_iff]; exact eq_comm
    · have := j.2
      simp only [reduceCtorEq, false_iff]; omega
  have hf : ((lineZ m).head i false = some j) ↔ j.1 + 1 = i.1 := by
    simp only [lineZ, Bool.cond_false]
    split
    · simp only [reduceCtorEq, false_iff]; omega
    · rw [Option.some_inj, Fin.ext_iff]; simp only []; omega
  have hp : ∀ a, (((lineZ m).p i a).toReal) = 1 / 2 := coin_half
  simp only [Net.P, Matrix.of_apply, Fintype.sum_bool, ht, hf, hp]

lemma sum_ite_val {m : ℕ} (g : ℕ → ℝ) (n : ℕ) :
    (∑ j : Fin m, if j.1 = n then g j.1 else 0) = if n < m then g n else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k = n then g k else 0) m]
  simp [Finset.sum_ite_eq', Finset.mem_range]

lemma lineZ_mulVec_lyap (m : ℕ) (i : Fin m) :
    ((lineZ m).P *ᵥ fun j : Fin m => lyap m j.1) i = lyap m i.1 - 1 := by
  have hi := i.2
  have h1 : (∑ j : Fin m, (if j.1 = i.1 + 1 then (1 / 2 : ℝ) else 0) * lyap m j.1)
      = lyap m (i.1 + 1) / 2 := by
    have := sum_ite_val (m := m) (fun k => lyap m k / 2) (i.1 + 1)
    simp only [ite_mul, zero_mul, one_div_mul_eq_div]
    rw [this]
    split
    · push_cast; ring
    · have hm : i.1 + 1 = m := by omega
      have : (i.1 : ℝ) + 1 = m := by exact_mod_cast hm
      simp [lyap, this]
  have h2 : (∑ j : Fin m, (if j.1 + 1 = i.1 then (1 / 2 : ℝ) else 0) * lyap m j.1)
      = lyap m ((i.1 : ℝ) - 1) / 2 := by
    by_cases h0 : i.1 = 0
    · simp [h0, lyap]
    · have h : ∀ j : Fin m, (j.1 + 1 = i.1) = (j.1 = i.1 - 1) := fun j => propext (by omega)
      simp only [h, ite_mul, zero_mul, one_div_mul_eq_div]
      rw [sum_ite_val (m := m) (fun k => lyap m k / 2) (i.1 - 1), ite_eq_left (by omega),
        Nat.cast_sub (by omega), Nat.cast_one]
  simp only [Matrix.mulVec, dotProduct, lineZ_P, add_mul, Finset.sum_add_distrib]
  rw [h1, h2]
  unfold lyap
  ring

lemma transient_lineZ (m : ℕ) : (lineZ m).Transient := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (by
    have := i.2; omega) : 1 ≤ m)
  set P := (lineZ m).P with hP
  set f : Fin m → ℝ := fun j => lyap m j.1 with hf
  set M : ℝ := (m : ℝ) ^ 2 with hM
  have hM1 : 1 ≤ M := by nlinarith
  have hf1 : ∀ k : Fin m, 1 ≤ f k ∧ f k ≤ M := by
    intro k
    have h1 : (k.1 : ℝ) + 1 ≤ m := by exact_mod_cast k.2
    have h2 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
    simp only [hf, lyap, hM]
    constructor <;> nlinarith
  have hP0 : ∀ a b, 0 ≤ P a b := by
    intro a b
    rw [hP, lineZ_P]
    split_ifs <;> norm_num
  have hPn : ∀ (n : ℕ) a b, 0 ≤ (P ^ n) a b := by
    intro n
    induction n with
    | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih a k) (hP0 k b)
  set r : ℝ := 1 - 1 / M with hr
  have hr0 : 0 ≤ r := by
    rw [hr, sub_nonneg, div_le_one (by linarith)]; exact hM1
  have hr1 : r < 1 := by
    have : (0 : ℝ) < 1 / M := by positivity
    linarith
  have hstep : ∀ k, (P *ᵥ f) k ≤ r * f k := by
    intro k
    rw [hP, lineZ_mulVec_lyap]
    have h : f k / M ≤ 1 := by
      rw [div_le_one (by linarith)]; exact (hf1 k).2
    have : r * f k = f k - f k / M := by rw [hr]; ring
    rw [this]
    simp only [hf] at h ⊢
    linarith
  have hpow : ∀ (n : ℕ) k, ((P ^ n) *ᵥ f) k ≤ r ^ n * f k := by
    intro n
    induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      have h1 : ((P ^ n) *ᵥ (P *ᵥ f)) k ≤ ((P ^ n) *ᵥ (r • f)) k :=
        by
          change ∑ l, (P ^ n) k l * (P *ᵥ f) l ≤ ∑ l, (P ^ n) k l * (r * f l)
          exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hstep l) (hPn n k l)
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
      refine h1.trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih k) hr0
  have hle : ∀ n : ℕ, (P ^ n) i j ≤ r ^ n * M := by
    intro n
    have h1 : (P ^ n) i j * f j ≤ ((P ^ n) *ᵥ f) i :=
      Finset.single_le_sum (f := fun l => (P ^ n) i l * f l)
        (fun l _ => mul_nonneg (hPn n i l) (by linarith [(hf1 l).1])) (Finset.mem_univ j)
    calc (P ^ n) i j ≤ (P ^ n) i j * f j := le_mul_of_one_le_right (hPn n i j) (hf1 j).1
      _ ≤ r ^ n * f i := h1.trans (hpow n i)
      _ ≤ r ^ n * M := mul_le_mul_of_nonneg_left (hf1 i).2 (pow_nonneg hr0 n)
  have h0 : Tendsto (fun n : ℕ => r ^ n * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n => hPn n i j) hle

end LineAux

end ArwPaired
