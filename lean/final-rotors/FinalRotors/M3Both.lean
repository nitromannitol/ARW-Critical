/-
The first cost estimate: the bound for the two tails. The product of the two tail sums is paid by the ordinary
loss between two references, using references only.
-/
import FinalRotors.M3

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

namespace M3Both

section Pay

variable {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (x : Z2)

theorem pairF_edge_nonneg (hr : refInt) (hq : q ≠ 0) {k ℓ k' ℓ' : Z2} (h : Compatible k ℓ)
    (h' : Compatible k' ℓ') (d : Fin 4) :
    0 ≤ -((stepVal (T.E ζ k) x d - stepVal (T.E ζ k') x d) *
      ((stepVal (T.al ζ ℓ) x d - stepVal (T.al ζ ℓ') x d) / 2)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hr q m hq T ζ x d k ℓ k' ℓ' h h'
  rw [ha, hb]
  have hab' := abs_le.1 hab
  have hz : a * b ≤ 0 := by
    rcases lt_trichotomy a 0 with h1 | h1 | h1
    · exact mul_nonpos_of_nonpos_of_nonneg h1.le (by omega)
    · simp [h1]
    · exact mul_nonpos_of_nonneg_of_nonpos h1.le (by omega)
  have hz' : (a : ℝ) * b ≤ 0 := by exact_mod_cast hz
  linarith

theorem pairF_ge_edge (hr : refInt) (hq : q ≠ 0) {k ℓ k' ℓ' : Z2} (h : Compatible k ℓ)
    (h' : Compatible k' ℓ') (d : Fin 4) :
    -((stepVal (T.E ζ k) x d - stepVal (T.E ζ k') x d) *
      ((stepVal (T.al ζ ℓ) x d - stepVal (T.al ζ ℓ') x d) / 2)) ≤ pairF T ζ x k ℓ k' ℓ' := by
  unfold pairF
  rw [← Finset.sum_neg_distrib]
  exact Finset.single_le_sum (f := fun d => -((stepVal (T.E ζ k) x d - stepVal (T.E ζ k') x d) *
      ((stepVal (T.al ζ ℓ) x d - stepVal (T.al ζ ℓ') x d) / 2)))
    (fun d _ => pairF_edge_nonneg T ζ x hr hq h h' d) (Finset.mem_univ d)

theorem pairF_nonneg (hr : refInt) (hq : q ≠ 0) {k ℓ k' ℓ' : Z2} (h : Compatible k ℓ)
    (h' : Compatible k' ℓ') : 0 ≤ pairF T ζ x k ℓ k' ℓ' :=
  (pairF_edge_nonneg T ζ x hr hq h h' 0).trans (pairF_ge_edge T ζ x hr hq h h' 0)

/-- Two references that differ in both fields on one edge cost at least one half. -/
theorem half_le_pairF (hr : refInt) (hq : q ≠ 0) {k ℓ k' ℓ' : Z2} (h : Compatible k ℓ)
    (h' : Compatible k' ℓ') (d : Fin 4) (hE : stepVal (T.E ζ k) x d ≠ stepVal (T.E ζ k') x d)
    (hal : stepVal (T.al ζ ℓ) x d ≠ stepVal (T.al ζ ℓ') x d) : 1 / 2 ≤ pairF T ζ x k ℓ k' ℓ' := by
  refine le_trans ?_ (pairF_ge_edge T ζ x hr hq h h' d)
  obtain ⟨a, b, ha, hb, hab⟩ := hr q m hq T ζ x d k ℓ k' ℓ' h h'
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hE (sub_eq_zero.1 (by simpa using ha))
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hal (sub_eq_zero.1 (by simpa using hb))
  rw [ha, hb]
  have hab' := abs_le.1 hab
  have hz : a * b ≤ -1 := by
    rcases lt_or_gt_of_ne ha0 with h1 | h1
    · have h2 : 1 ≤ b := by omega
      nlinarith
    · have h2 : b ≤ -1 := by omega
      nlinarith
  have hz' : (a : ℝ) * b ≤ -1 := by exact_mod_cast hz
  linarith

end Pay

theorem comp_self (k : Z2) : Compatible k k := fun _ => Or.inl (sub_self _)

theorem comp_up (k : Z2) (j : Fin 2) : Compatible (k + unitStep j) k := by
  intro i
  by_cases h : i = j
  · right
    simp [unitStep, h]
  · left
    simp [unitStep, h]

/-- A unit step of the label changes the current of a reference by at most one. -/
theorem step_E_le (hr : refInt) {q m : Z2} (hq : q ≠ 0) (T : TorusFields q m) (ζ : ℂ) (x : Z2) (d : Fin 4)
    (k : Z2) (j : Fin 2) :
    |stepVal (T.E ζ (k + unitStep j)) x d - stepVal (T.E ζ k) x d| ≤ 1 := by
  obtain ⟨a, b, ha, hb, hab⟩ := hr q m hq T ζ x d _ _ _ _ (comp_up k j) (comp_self k)
  have hb0 : b = 0 := by
    have : (b : ℝ) = 0 := by rw [← hb, sub_self]
    exact_mod_cast this
  rw [hb0, add_zero] at hab
  rw [ha]
  exact_mod_cast hab

theorem step_al_le (hr : refInt) {q m : Z2} (hq : q ≠ 0) (T : TorusFields q m) (ζ : ℂ) (x : Z2) (d : Fin 4)
    (ℓ : Z2) (j : Fin 2) :
    |stepVal (T.al ζ (ℓ + unitStep j)) x d - stepVal (T.al ζ ℓ) x d| ≤ 1 := by
  obtain ⟨a, b, ha, hb, hab⟩ := hr q m hq T ζ x d _ _ _ _ (comp_self (ℓ + unitStep j)) (comp_up ℓ j)
  have ha0 : a = 0 := by
    have : (a : ℝ) = 0 := by rw [← ha, sub_self]
    exact_mod_cast this
  rw [ha0, zero_add] at hab
  rw [hb]
  exact_mod_cast hab

/-- The two references used for a summand of `B_E`. -/
def refA (j s : Fin 2) (k : Z2) : Ref :=
  if s = 0 then ⟨(k, k), comp_self k⟩ else ⟨(k + unitStep j, k), comp_up k j⟩

/-- The two references used for a summand of `B_P`. -/
def refB (j s : Fin 2) (ℓ : Z2) : Ref :=
  if s = 0 then ⟨(ℓ + unitStep j, ℓ), comp_up ℓ j⟩
  else ⟨(ℓ + unitStep j, ℓ + unitStep j), comp_self _⟩

theorem refA_snd (j s : Fin 2) (k : Z2) : (refA j s k).1.2 = k := by
  unfold refA
  split <;> rfl

theorem refB_fst (j s : Fin 2) (ℓ : Z2) : (refB j s ℓ).1.1 = ℓ + unitStep j := by
  unfold refB
  split <;> rfl

theorem refA_inj (j s : Fin 2) : Function.Injective (refA j s) := by
  intro a b h
  have := congrArg (fun r : Ref => r.1.2) h
  simpa only [refA_snd] using this

theorem refB_inj (j s : Fin 2) : Function.Injective (refB j s) := by
  intro a b h
  have := congrArg (fun r : Ref => r.1.1) h
  simp only [refB_fst] at this
  exact add_right_cancel this

theorem Wtail_near {ζ t t' : ℂ} (h : |t'.re - t.re| + |t'.im - t.im| ≤ 1) :
    Wtail (1 / 32) ζ t ≤ Real.exp (1 / 32) * Wtail (1 / 32) ζ t' := by
  unfold Wtail
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := abs_sub_le t'.re t.re ζ.re
  have h2 := abs_sub_le t'.im t.im ζ.im
  linarith

theorem Wtail_A (ζ : ℂ) (j s : Fin 2) (k : Z2) :
    Wtail (1 / 32) ζ (toC k) ≤ Real.exp (1 / 32) * Wtail (1 / 32) ζ (toC (refA j s k).1.1) := by
  apply Wtail_near
  unfold refA
  split
  · simp
  · fin_cases j <;> simp [toC, unitStep]

theorem Wtail_B (ζ : ℂ) (j s : Fin 2) (ℓ : Z2) :
    Wtail (1 / 32) ζ (toC ℓ + hhalf) ≤ Real.exp (1 / 32) * Wtail (1 / 32) ζ (toC (refB j s ℓ).1.1) := by
  apply Wtail_near
  rw [refB_fst]
  fin_cases j <;> simp [toC, unitStep, hhalf] <;> norm_num

theorem ofReal_tsum_le {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∑' a, f a) ≤ ∑' a, ENNReal.ofReal (f a) := by
  by_cases h : Summable f
  · rw [ENNReal.ofReal_tsum_of_nonneg hf h]
  · simp [tsum_eq_zero_of_not_summable h]

/-- The summand of the second part of the cost average lemma. -/
noncomputable def refCost {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (x : Z2) (ab : Ref × Ref) : ℝ≥0∞ :=
  ENNReal.ofReal (Wtail (1 / 32) ζ (toC ab.1.1.1) * Wtail (1 / 32) ζ (toC ab.2.1.1)
    * pairF T ζ x ab.1.1.1 ab.1.1.2 ab.2.1.1 ab.2.1.2)

/-- One summand of `B_E` times one summand of `B_P` is paid by the four pairs of references. -/
theorem term_le (hr : refInt) {q m : Z2} (hq : q ≠ 0) (T : TorusFields q m) (ζ : ℂ) (x : Z2) (d : Fin 4)
    (k ℓ : Z2) (j j' : Fin 2) :
    ENNReal.ofReal (termBE T ζ x d (k, j)) * ENNReal.ofReal (termBP T ζ x d (ℓ, j'))
      ≤ ENNReal.ofReal (2 * Real.exp (1 / 16))
        * ∑ s : Fin 2, ∑ t : Fin 2, refCost T ζ x (refA j s k, refB j' t ℓ) := by
  have hW : ∀ γ ζ t, 0 ≤ Wtail γ ζ t := fun _ _ _ => (Real.exp_pos _).le
  have hBE : 0 ≤ termBE T ζ x d (k, j) := mul_nonneg (hW _ _ _) (abs_nonneg _)
  rw [← ENNReal.ofReal_mul hBE]
  by_cases h0 : stepVal (T.E ζ (k + unitStep j)) x d - stepVal (T.E ζ k) x d = 0
  · simp [termBE, h0]
  by_cases h1 : stepVal (T.al ζ (ℓ + unitStep j')) x d - stepVal (T.al ζ ℓ) x d = 0
  · simp [termBP, h1]
  have hE1 := step_E_le hr hq T ζ x d k j
  have hal1 := step_al_le hr hq T ζ x d ℓ j'
  -- choose on each side the reference that differs from the other side
  obtain ⟨s, hs⟩ : ∃ s : Fin 2, stepVal (T.E ζ (refA j s k).1.1) x d
      ≠ stepVal (T.E ζ (ℓ + unitStep j')) x d := by
    by_contra h
    push Not at h
    have e0 := h 0
    have e1 := h 1
    simp only [refA, if_true, one_ne_zero, if_false] at e0 e1
    exact h0 (by rw [e0, e1, sub_self])
  obtain ⟨t, ht⟩ : ∃ t : Fin 2, stepVal (T.al ζ k) x d
      ≠ stepVal (T.al ζ (refB j' t ℓ).1.2) x d := by
    by_contra h
    push Not at h
    have e0 := h 0
    have e1 := h 1
    simp only [refB, if_true, one_ne_zero, if_false] at e0 e1
    exact h1 (by rw [← e0, ← e1, sub_self])
  have hpay : 1 / 2 ≤ pairF T ζ x (refA j s k).1.1 (refA j s k).1.2 (refB j' t ℓ).1.1
      (refB j' t ℓ).1.2 := by
    refine half_le_pairF T ζ x hr hq (refA j s k).2 (refB j' t ℓ).2 d ?_ ?_
    · rwa [refB_fst]
    · rwa [refA_snd]
  refine le_trans ?_ (mul_le_mul_right (le_trans
    (Finset.single_le_sum (f := fun t => refCost T ζ x (refA j s k, refB j' t ℓ))
      (fun _ _ => zero_le) (Finset.mem_univ t))
    (Finset.single_le_sum (f := fun s => ∑ t : Fin 2, refCost T ζ x (refA j s k, refB j' t ℓ))
      (fun _ _ => zero_le) (Finset.mem_univ s))) _)
  unfold refCost
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hA := Wtail_A ζ j s k
  have hB := Wtail_B ζ j' t ℓ
  have he : Real.exp (1 / 16) = Real.exp (1 / 32) * Real.exp (1 / 32) := by
    rw [← Real.exp_add]
    norm_num
  set P := pairF T ζ x (refA j s k).1.1 (refA j s k).1.2 (refB j' t ℓ).1.1 (refB j' t ℓ).1.2
    with hP
  set WA := Wtail (1 / 32) ζ (toC (refA j s k).1.1)
  set WB := Wtail (1 / 32) ζ (toC (refB j' t ℓ).1.1)
  have hWA : 0 ≤ WA := hW _ _ _
  have hWB : 0 ≤ WB := hW _ _ _
  calc termBE T ζ x d (k, j) * termBP T ζ x d (ℓ, j')
      ≤ (Wtail (1 / 32) ζ (toC k) * 1) * (Wtail (1 / 32) ζ (toC ℓ + hhalf) * 1) := by
        unfold termBE termBP
        exact mul_le_mul (mul_le_mul_of_nonneg_left hE1 (hW _ _ _))
          (mul_le_mul_of_nonneg_left hal1 (hW _ _ _)) (mul_nonneg (hW _ _ _) (abs_nonneg _))
          (mul_nonneg (hW _ _ _) zero_le_one)
    _ ≤ (Real.exp (1 / 32) * WA) * (Real.exp (1 / 32) * WB) := by
        rw [mul_one, mul_one]
        exact mul_le_mul hA hB (hW _ _ _) (mul_nonneg (Real.exp_pos _).le hWA)
    _ = Real.exp (1 / 16) * (WA * WB) := by
        rw [he]
        ring
    _ ≤ Real.exp (1 / 16) * (WA * WB * (2 * P)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact le_mul_of_one_le_right (mul_nonneg hWA hWB) (by linarith)
    _ = 2 * Real.exp (1 / 16) * (WA * WB * P) := by ring

/-- The bound for the two tails at one half-edge. -/
theorem edge_le (hr : refInt) {q m : Z2} (hq : q ≠ 0) (T : TorusFields q m) (ζ : ℂ) (x : Z2) (d : Fin 4) :
    ENNReal.ofReal (sumBE T ζ x d * sumBP T ζ x d)
      ≤ ENNReal.ofReal (2 * Real.exp (1 / 16)) * (16 * ∑' ab : Ref × Ref, refCost T ζ x ab) := by
  have hW : ∀ γ ζ t, 0 ≤ Wtail γ ζ t := fun _ _ _ => (Real.exp_pos _).le
  have hBE : ∀ kj, 0 ≤ termBE T ζ x d kj := fun _ => mul_nonneg (hW _ _ _) (abs_nonneg _)
  have hBP : ∀ lj, 0 ≤ termBP T ζ x d lj := fun _ => mul_nonneg (hW _ _ _) (abs_nonneg _)
  set C := ENNReal.ofReal (2 * Real.exp (1 / 16))
  set G := ∑' ab : Ref × Ref, refCost T ζ x ab with hG
  have hsplit : ∀ f : Z2 × Fin 2 → ℝ≥0∞, ∑' kj, f kj = ∑ j : Fin 2, ∑' k, f (k, j) := by
    intro f
    rw [ENNReal.tsum_prod', ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact tsum_congr fun k => tsum_fintype _
  have hinj : ∀ j j' s t : Fin 2, ∑' k : Z2, ∑' ℓ : Z2, refCost T ζ x (refA j s k, refB j' t ℓ) ≤ G := by
    intro j j' s t
    rw [← ENNReal.tsum_prod' (f := fun p : Z2 × Z2 => refCost T ζ x (refA j s p.1, refB j' t p.2))]
    exact ENNReal.tsum_comp_le_tsum_of_injective
      (Function.Injective.prodMap (refA_inj j s) (refB_inj j' t)) (refCost T ζ x)
  have hjj : ∀ j j' : Fin 2,
      ∑' k : Z2, ∑' ℓ : Z2, ENNReal.ofReal (termBE T ζ x d (k, j)) * ENNReal.ofReal (termBP T ζ x d (ℓ, j'))
        ≤ C * (4 * G) := by
    intro j j'
    refine le_trans (ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun ℓ =>
      term_le hr hq T ζ x d k ℓ j j') ?_
    simp_rw [ENNReal.tsum_mul_left]
    refine mul_le_mul_right ?_ C
    simp_rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine le_trans (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hinj j j' s t) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc]
    norm_num
  rw [ENNReal.ofReal_mul (show 0 ≤ sumBE T ζ x d from tsum_nonneg hBE)]
  refine le_trans (mul_le_mul' (ofReal_tsum_le hBE) (ofReal_tsum_le hBP)) ?_
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [hsplit]
  simp_rw [hsplit (fun lj => _ * ENNReal.ofReal (termBP T ζ x d lj)),
    Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine le_trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => hjj j j') ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  apply le_of_eq
  ring

end M3Both

open M3Both in
theorem m3_both_holds : m3_both := by
  intro hA hr c0 Cu hc0
  obtain ⟨K, σ₀, hσ₀, h⟩ := hA c0 Cu 0 hc0 le_rfl
  refine ⟨128 * Real.exp (1 / 16) * max K 0, σ₀, hσ₀, fun σ hσ hσ' => ?_⟩
  obtain ⟨Q₀, hQ⟩ := h σ hσ hσ'
  refine ⟨max Q₀ 1, fun one lam q m hAp hQq T R hU θ c L hL Ω hΩ => ?_⟩
  have hq : q ≠ 0 := by
    rintro rfl
    have h0 : toC (0 : Z2) = 0 := by
      apply Complex.ext <;> simp [toC]
    have := le_trans (le_max_right _ _) hQq
    rw [h0, norm_zero] at this
    linarith
  have hsecond := (hQ one lam q m hAp (le_trans (le_max_left _ _) hQq) T R hU θ c L hL).2.1
  set n : ℝ := ((boxAt c L).ncard : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hN : 0 ≤ NN q := Complex.normSq_nonneg _
  have hK : 0 ≤ max K 0 := le_max_right _ _
  set G : Z2 → ℝ≥0∞ := fun x => ∑' ab : Ref × Ref, refCost T (zetaAt T lam θ x) x ab with hG
  have hbox : ∑ x ∈ Ω, G x ≤ ENNReal.ofReal (max K 0 * n / NN q) := by
    rw [← Finset.tsum_subtype Ω G]
    refine le_trans (ENNReal.tsum_mono_subtype G hΩ) (le_trans hsecond ?_)
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0) hN
  have hnonneg : ∀ x d, 0 ≤ sumBE T (zetaAt T lam θ x) x d * sumBP T (zetaAt T lam θ x) x d :=
    fun x d => mul_nonneg
      (tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  have hrhs : 0 ≤ 128 * Real.exp (1 / 16) * max K 0 * n / NN q :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) hK) hn0) hN
  apply (ENNReal.ofReal_le_ofReal_iff hrhs).1
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun d _ => hnonneg x d]
  have hx : ∀ x, ENNReal.ofReal (∑ d : Fin 4, sumBE T (zetaAt T lam θ x) x d * sumBP T (zetaAt T lam θ x) x d)
      ≤ ENNReal.ofReal (128 * Real.exp (1 / 16)) * G x := by
    intro x
    rw [ENNReal.ofReal_sum_of_nonneg fun d _ => hnonneg x d]
    refine le_trans (Finset.sum_le_sum fun d _ => edge_le hr hq T (zetaAt T lam θ x) x d) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hC : ENNReal.ofReal (128 * Real.exp (1 / 16)) = 64 * ENNReal.ofReal (2 * Real.exp (1 / 16)) := by
      rw [show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [hC]
    apply le_of_eq
    simp only [hG]
    push_cast
    ring
  refine le_trans (Finset.sum_le_sum fun x _ => hx x) ?_
  rw [← Finset.mul_sum]
  refine le_trans (mul_le_mul_right hbox _) ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  ring

#print axioms FinalRotors.m3_both_holds

end FinalRotors
