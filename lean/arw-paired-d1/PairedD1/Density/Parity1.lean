/-
Lemma l:parU (l.288-298): Fourier inversion over the sign vectors, with the product formula of
`ParSign` and the cases of `ParCases`.
-/
import PairedD1.Density.Statements
import PairedD1.Density.ParSign
import PairedD1.Density.ParCases
import ArwDensity.OdoVMeas

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped ENNReal Classical Matrix

namespace ArwPaired

open ParLine

namespace Parity

/-- A segment: `I - P` is invertible. -/
lemma det_ne (m : ℕ) (Q : Finset (Site 1)) (lo : ℤ)
    (hQ : ∀ x : Site 1, x ∈ Q ↔ lo ≤ x 0 ∧ x 0 < lo + m) : (1 - walk 1 Q).det ≠ 0 := by
  intro h0
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu
  have out : ∀ k : ℤ, ¬ (lo ≤ k ∧ k < lo + m) → ext Q u 0 k = 0 := by
    intro k hk
    have : lsite k ∉ Q := fun h => hk ((hQ _).1 h)
    simp [ext, this]
  have hlap : ∀ i : Q, ParLine.lap (ext Q u 0) ((i : Site 1) 0) = 0 := by
    intro i
    rw [ParLine.lap, ext_self, ← walk_mulVec, ← congrFun hu i, sub_self]
  apply hu0
  funext i
  have h := seg m Q lo hQ (ext Q u 0) (out _ (by omega)) (out _ (by omega))
    (fun j => (hlap j).ge) i
  simp only [hlap, Finset.sum_const_zero, mul_zero, ext_self] at h
  exact le_antisymm h.2 h.1

/-- The decay of the product (l.293-294). -/
lemma decay (m : ℕ) (Q : Finset (Site 1)) (lo : ℤ)
    (hQ : ∀ x : Site 1, x ∈ Q ↔ lo ≤ x 0 ∧ x 0 < lo + m) (σ v : Q → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (heq : ParEq Q σ v) (h : Site 1 → ℕ) (b : ℝ)
    (hb : ∀ j : Q, b ≤ meanVisits 1 Q h j) :
    |∏ i : Q, v i ^ h i| ≤ Real.exp (-(b / 2 * ∑ i, parVar Q v i)) := by
  set w : Q → ℝ := fun i => 1 - v i ^ 2 with hw
  set a : Q → ℝ := fun i => parVar Q v i with ha
  have han : ∀ i, 0 ≤ a i := fun i => by
    simp only [ha]; rw [parVar_eq]; positivity
  have hW : ∀ k : ℤ, ext Q w 0 k = 1 - ext Q v 1 k ^ 2 := fun k => by
    unfold ext; split_ifs <;> simp [hw]
  have hsolve : (1 - walk 1 Q) *ᵥ w = a := by
    funext i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, walk_mulVec]
    have e := lap_eq Q σ v hσ heq i
    rw [ParLine.lap, ← hW, ← hW, ← hW, ext_self] at e
    exact e
  have hdet := isUnit_iff_ne_zero.2 (det_ne m Q lo hQ)
  have hG : greenMat 1 Q *ᵥ a = w := by
    rw [← hsolve, greenMat, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  have hsymm : (greenMat 1 Q)ᵀ = greenMat 1 Q := by
    have : (walk 1 Q)ᵀ = walk 1 Q := by
      ext i j
      have : Adj (j : Site 1) (i : Site 1) ↔ Adj (i : Site 1) (j : Site 1) := by
        unfold Adj
        rw [Finset.sum_congr rfl fun k _ => show ((j : Site 1) k - (i : Site 1) k).natAbs
          = ((i : Site 1) k - (j : Site 1) k).natAbs by omega]
      simp [walk, this]
    rw [greenMat, Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one, this]
  have hsum : b * ∑ i, a i ≤ ∑ i : Q, (h i : ℝ) * w i := by
    have e : (fun i : Q => (h i : ℝ)) ⬝ᵥ w = (greenMat 1 Q *ᵥ fun i : Q => (h i : ℝ)) ⬝ᵥ a := by
      rw [← hG, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
    change b * ∑ i, a i ≤ (fun i : Q => (h i : ℝ)) ⬝ᵥ w
    rw [e, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (han i)
  have one : ∀ i : Q, |v i| ≤ Real.exp (-(w i / 2)) := by
    intro i
    have h1 := Real.add_one_le_exp (-(w i))
    have h2 : Real.exp (-(w i)) = Real.exp (-(w i / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : |v i| ^ 2 ≤ Real.exp (-(w i / 2)) ^ 2 := by
      rw [sq_abs, ← h2]
      simp only [hw] at h1 ⊢
      linarith
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (Real.exp_nonneg _) two_ne_zero).1 h3
  calc |∏ i : Q, v i ^ h i| = ∏ i : Q, |v i| ^ h i := by
        rw [Finset.abs_prod]; simp only [abs_pow]
    _ ≤ ∏ i : Q, Real.exp (-(w i / 2)) ^ h i :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
          pow_le_pow_left₀ (abs_nonneg _) (one i) _
    _ = Real.exp (-((∑ i : Q, (h i : ℝ) * w i) / 2)) := by
        rw [Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(b / 2 * ∑ i, a i)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        linarith

lemma walk_meas (Q : Finset (Site 1)) (h : Site 1 → ℕ) (x : Site 1) :
    Measurable fun a : Site 1 → ℕ → Fin 1 × Bool => (walkOdo 1 Q h a x).toNat := by
  have hst : Measurable fun a : Site 1 → ℕ → Fin 1 × Bool =>
      ((h, fun y k => some (a y k)) : Stacks 1) :=
    measurable_const.prodMk (Measurable.of_eval fun y => Measurable.of_eval fun k =>
      (measurable_of_finite fun p : Fin 1 × Bool => (some p : Instr 1)).comp
        ((measurable_pi_apply k).comp (measurable_pi_apply y)))
  exact (measurable_of_countable fun n : ℕ∞ => n.toNat).comp ((odoVMeas_holds 1 Q x).comp hst)

end Parity

open Parity

theorem Parity1_holds : Parity1 := by
  obtain ⟨c, hc, hcases⟩ := ParCases_holds
  refine ⟨c, hc, fun m hm Q hseg h b hb0 hb β => ?_⟩
  obtain ⟨T, hT2, hT⟩ := hcases m hm Q hseg
  obtain ⟨z, hz⟩ := hseg
  have hQ : ∀ x : Site 1, x ∈ Q ↔ z 0 ≤ x 0 ∧ x 0 < z 0 + m := fun x => hz ▸ mem_seg m z x
  have hcard : Q.card = m := by
    rw [hz, ArwDensity.shift, Finset.card_map, cube, Fintype.card_piFinset]
    simp
  set σ : (Q → Bool) → Q → ℝ := fun τ i => if τ i then -1 else 1 with hσdef
  have hσ : ∀ τ i, σ τ i = 1 ∨ σ τ i = -1 := fun τ i => by
    simp only [hσdef]; split <;> simp
  have hσinj : Function.Injective σ := by
    intro τ τ' e
    funext i
    have := congrFun e i
    simp only [hσdef] at this
    cases h1 : τ i <;> cases h2 : τ' i <;> simp [h1, h2] at this ⊢ <;> norm_num at this
  choose v hv1 heq hint using fun τ => ParSign_holds Q (σ τ) (hσ τ)
  set E : Set (Site 1 → ℕ → Fin 1 × Bool) :=
    {a | ∀ j : Q, (walkOdo 1 Q h a j).toNat % 2 = (β j).toNat} with hE
  set F : (Q → Bool) → (Site 1 → ℕ → Fin 1 × Bool) → ℝ :=
    fun τ a => ∏ i : Q, σ τ i ^ (walkOdo 1 Q h a i).toNat with hF
  have hEm : MeasurableSet E := by
    have : E = ⋂ j : Q, (fun a => (walkOdo 1 Q h a j).toNat) ⁻¹' {n | n % 2 = (β j).toNat} := by
      ext a; simp [hE]
    rw [this]
    exact MeasurableSet.iInter fun j => walk_meas Q h j (MeasurableSet.of_discrete)
  have hFint : ∀ τ, Integrable (F τ) (arrowMeasure 1) := by
    intro τ
    refine Integrable.of_bound (Finset.measurable_prod _ fun i _ =>
      (measurable_of_countable fun n : ℕ => σ τ i ^ n).comp
        (walk_meas Q h i)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, hF, Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    rcases hσ τ i with h | h <;> simp [h]
  set s : (Q → Bool) → ℝ := fun τ => ∏ i : Q, σ τ i ^ (β i).toNat with hs
  have hs1 : ∀ τ, |s τ| = 1 := by
    intro τ
    simp only [hs, Finset.abs_prod, abs_pow]
    refine Finset.prod_eq_one fun i _ => ?_
    rcases hσ τ i with h | h <;> simp [h]
  -- the indicator of the parities as an average over the sign vectors
  have hind : ∀ a, ∑ τ, s τ * F τ a = 2 ^ m * E.indicator (fun _ => (1 : ℝ)) a := by
    intro a
    set n : Q → ℕ := fun i => (β i).toNat + (walkOdo 1 Q h a i).toNat with hn
    have h1 : ∑ τ, s τ * F τ a = ∏ i : Q, ∑ t : Bool, (if t then (-1 : ℝ) else 1) ^ n i := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [hs, hF, ← Finset.prod_mul_distrib, ← pow_add]
      rfl
    have h2 : ∀ i : Q, (∑ t : Bool, (if t then (-1 : ℝ) else 1) ^ n i)
        = if (walkOdo 1 Q h a i).toNat % 2 = (β i).toNat then 2 else 0 := by
      intro i
      have hβ : (β i).toNat < 2 := by cases β i <;> decide
      have hpar : Even (n i) ↔ (walkOdo 1 Q h a i).toNat % 2 = (β i).toNat := by
        rw [Nat.even_iff]; simp only [hn]; omega
      rw [Fintype.sum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false, one_pow, neg_one_pow_eq_ite, hpar]
      split_ifs <;> norm_num
    rw [h1, Finset.prod_congr rfl fun i _ => h2 i]
    by_cases ha : a ∈ E
    · rw [Set.indicator_of_mem ha, mul_one,
        Finset.prod_congr rfl fun i _ => ite_eq_left (ha i), Finset.prod_const,
        Finset.card_univ, Fintype.card_coe, hcard]
    · rw [Set.indicator_of_notMem ha, mul_zero]
      obtain ⟨i, hi⟩ : ∃ i : Q, (walkOdo 1 Q h a i).toNat % 2 ≠ (β i).toNat := by
        by_contra hc'
        push Not at hc'
        exact ha hc'
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hreal : 2 ^ m * (arrowMeasure 1).real E = ∑ τ, s τ * ∏ i : Q, v τ i ^ h i := by
    have h1 : ∫ a, ∑ τ, s τ * F τ a ∂arrowMeasure 1 = 2 ^ m * (arrowMeasure 1).real E := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hind), integral_const_mul]
      congr 1
      exact integral_indicator_one hEm
    rw [← h1, integral_finsetSum _ fun τ _ => (hFint τ).const_mul _]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_const_mul]
    exact congrArg _ (hint τ h)
  set e := Real.exp (-c * b / (2 * (m : ℝ))) with he
  have hterm : ∀ τ, s τ * ∏ i : Q, v τ i ^ h i ≤ (if σ τ ∈ T then 1 else 0) + e := by
    intro τ
    have h0 : s τ * ∏ i : Q, v τ i ^ h i ≤ |∏ i : Q, v τ i ^ h i| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hs1, one_mul]
    refine h0.trans ?_
    split_ifs with hmem
    · have : |∏ i : Q, v τ i ^ h i| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hv1 τ i)
      have h2 : 0 < e := Real.exp_pos _
      linarith
    · rw [zero_add]
      refine (decay m Q (z 0) hQ (σ τ) (v τ) (hσ τ) (heq τ) h b hb).trans (Real.exp_le_exp.2 ?_)
      have h1 := hT (σ τ) (v τ) (hσ τ) (hv1 τ) (heq τ) hmem
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ b / 2)
      have h3 : -c * b / (2 * (m : ℝ)) = -(b / 2 * (c / m)) := by
        have : (m : ℝ) ≠ 0 := by
          have : 0 < m := hm
          positivity
        field_simp
      rw [h3]
      exact neg_le_neg h2
  have htwo : (∑ τ : Q → Bool, if σ τ ∈ T then (1 : ℝ) else 0) ≤ 2 := by
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun τ => σ τ ∈ T).card ≤ T.card :=
      Finset.card_le_card_of_injOn σ (fun τ hτ => (Finset.mem_filter.1 hτ).2) hσinj.injOn
    exact_mod_cast this.trans hT2
  have hbound : ∑ τ, s τ * ∏ i : Q, v τ i ^ h i ≤ 2 + 2 ^ m * e := by
    refine (Finset.sum_le_sum fun τ _ => hterm τ).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, hcard, nsmul_eq_mul]
    push_cast
    linarith
  change arrowMeasure 1 E ≤ _
  rw [← ofReal_measureReal (measure_ne_top _ _), hcard]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm, hreal]
  exact hbound

end ArwPaired

#print axioms ArwPaired.Parity1_holds
