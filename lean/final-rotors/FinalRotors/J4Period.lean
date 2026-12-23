import FinalRotors.J4
import FinalRotors.G1a0

/-!
# Losses between two references over one period

Over one period only the means of the two fields survive; the losses are periodic and do not see the phase.
-/

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace J4Period

/-- The step `d` of an edge field is linear in the field and reads a constant field as a scalar product. -/
theorem stepVal_add_const (F : Fin 2 → Z2 → ℝ) (c : ℂ) (x : Z2) (d : Fin 4) :
    stepVal (fun i y => F i y + constField c i y) x d
      = stepVal F x d + (c * (starRingEnd ℂ) (toC (step d))).re := by
  fin_cases d <;> simp [stepVal, constField, step, toC, Complex.mul_re] <;> ring

theorem stepVal_E {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k x : Z2) (d : Fin 4) :
    stepVal (T.E ζ k) x d = stepVal (T.E0 k) x d
      + ((ζ - toC k) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (step d))).re :=
  stepVal_add_const _ _ _ _

theorem stepVal_al {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (ℓ x : Z2) (d : Fin 4) :
    stepVal (T.al ζ ℓ) x d = stepVal (T.al0 ℓ) x d
      + ((toC ℓ + hhalf - ζ) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (step d))).re :=
  stepVal_add_const _ _ _ _

/-- The mean of `E_{k'} - E_k`. -/
noncomputable def cEk (q k k' : Z2) : ℂ := (toC k' - toC k) / (starRingEnd ℂ) (toC q)

/-- The field `E_k - E_{k'}`; the phase cancels. -/
noncomputable def dEk {q m : Z2} (T : TorusFields q m) (k k' : Z2) : Fin 2 → Z2 → ℝ :=
  fun i y => (T.E0 k i y - T.E0 k' i y) + constField (cEk q k k') i y

theorem stepVal_dEk {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k k' x : Z2) (d : Fin 4) :
    stepVal (T.E ζ k) x d - stepVal (T.E ζ k') x d = stepVal (dEk T k k') x d := by
  have h : stepVal (dEk T k k') x d = (stepVal (T.E0 k) x d - stepVal (T.E0 k') x d)
      + (cEk q k k' * (starRingEnd ℂ) (toC (step d))).re := by
    unfold dEk
    rw [stepVal_add_const]
    congr 1
    unfold stepVal
    split_ifs <;> ring
  have e : cEk q k k' = (ζ - toC k) / (starRingEnd ℂ) (toC q) - (ζ - toC k') / (starRingEnd ℂ) (toC q) := by
    unfold cEk
    ring
  rw [h, stepVal_E, stepVal_E, e, sub_mul, Complex.sub_re]
  ring

theorem dEk_per {q m : Z2} (T : TorusFields q m) (k k' : Z2) : Periodic q (dEk T k k') := fun i x z => by
  simp only [dEk, T.E0_per k i x z, T.E0_per k' i x z, constField]

theorem stepVal_periodic {q : Z2} {F : Fin 2 → Z2 → ℝ} (h : Periodic q F) (x z : Z2) (d : Fin 4) :
    stepVal F (x + mulG q z) d = stepVal F x d := by
  have s : ∀ j : Fin 2, x + mulG q z - unitStep j = x - unitStep j + mulG q z := fun j => by abel
  unfold stepVal
  rw [h, h, s, s, h, h]

theorem dEk_div {q m : Z2} (T : TorusFields q m) (k k' x : Z2) : divg (dEk T k k') x = 0 := by
  have h := T.E0_div k x
  have h' := T.E0_div k' x
  unfold divg at h h' ⊢
  rw [Fin.sum_univ_two] at h h' ⊢
  simp only [dEk, constField]
  linarith

/-! ### Sums over one period -/

section Sums

variable {q : Z2} (hq : q ≠ 0) {S : Finset Z2} (hS : ∀ x, x ∈ S ↔ x ∈ fund q)
include hq hS

theorem sum_fund (g : Z2 → ℝ) : ∑ᶠ x ∈ fund q, g x = ∑ x ∈ S, g x := by
  have e : fund q = (S : Set Z2) := Set.ext fun x => (hS x).symm
  rw [e, finsum_mem_coe_finset]

theorem sum_shiftS (g : Z2 → ℝ) (hg : ∀ x z, g (x + mulG q z) = g x) (y : Z2) :
    ∑ x ∈ S, g (x + y) = ∑ x ∈ S, g x := by
  have h := G1a0.sum_shift hq g hg y
  rwa [sum_fund hq hS, sum_fund hq hS] at h

/-- A periodic field without divergence is orthogonal to the gradients of periodic functions. -/
theorem sum_grad_zero (D : Fin 2 → Z2 → ℝ) (hD : Periodic q D) (hdiv : ∀ x, divg D x = 0)
    (P : Z2 → ℝ) (hP : ∀ x z, P (x + mulG q z) = P x) :
    ∑ x ∈ S, ∑ i : Fin 2, D i x * (P (x + unitStep i) - P x) = 0 := by
  have h : ∀ i : Fin 2, ∑ x ∈ S, D i x * P (x + unitStep i) = ∑ x ∈ S, D i (x - unitStep i) * P x := by
    intro i
    have h := sum_shiftS hq hS (fun x => D i (x - unitStep i) * P x) (fun x z => by
      rw [show x + mulG q z - unitStep i = x - unitStep i + mulG q z by abel, hD, hP]) (unitStep i)
    simpa only [add_sub_cancel_right] using h
  have h0 : ∑ x ∈ S, divg D x * P x = 0 := Finset.sum_eq_zero fun x _ => by rw [hdiv, zero_mul]
  unfold divg at h0
  simp only [Fin.sum_univ_two, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_mul, add_mul]
    at h0 ⊢
  linear_combination h 0 + h 1 - h0

end Sums

theorem ne_zero_of_norm {q : Z2} (h : 0 < ‖toC q‖) : q ≠ 0 := by
  rintro rfl
  have : toC 0 = 0 := by apply Complex.ext <;> simp [toC]
  rw [this, norm_zero] at h
  exact lt_irrefl _ h

theorem sum_dEk {q m : Z2} (T : TorusFields q m) (hq : q ≠ 0) {S : Finset Z2}
    (hS : ∀ x, x ∈ S ↔ x ∈ fund q) (k k' : Z2) (i : Fin 2) :
    ∑ x ∈ S, dEk T k k' i x = NN q * constField (cEk q k k') i 0 := by
  have hNN : (NN q : ℂ) ≠ 0 := by
    rw [G1a0.NN_eq]
    exact_mod_cast (G1a0.nq_pos hq).ne'
  have h0 : ∀ (j : Fin 2) (l : Z2), ∑ x ∈ S, T.E0 l j x = 0 := by
    intro j l
    have h := T.E0_mean l
    have e : fund q = (S : Set Z2) := Set.ext fun x => (hS x).symm
    unfold mean at h
    rw [div_eq_zero_iff, or_iff_left hNN, e, finsum_mem_coe_finset] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    fin_cases j
    · exact hre
    · exact him
  have hcard : (S.card : ℝ) = NN q := by
    have e : fund q = (S : Set Z2) := Set.ext fun x => (hS x).symm
    rw [← G1a0.fund_ncard hq, e, Set.ncard_coe_finset]
  unfold dEk
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h0, h0, sub_zero, zero_add, ← hcard]
  exact (Finset.sum_const _).trans (nsmul_eq_mul _ _)

/-- The product of the two means, times the area of a period. -/
theorem mean_product {q : Z2} (hq : q ≠ 0) (k ℓ k' ℓ' : Z2) :
    NN q * (constField ((toC ℓ - toC ℓ') / (starRingEnd ℂ) (toC q)) 0 0 * constField (cEk q k k') 0 0
        + constField ((toC ℓ - toC ℓ') / (starRingEnd ℂ) (toC q)) 1 0 * constField (cEk q k k') 1 0)
      = -(((k 0 - k' 0) * (ℓ 0 - ℓ' 0) + (k 1 - k' 1) * (ℓ 1 - ℓ' 1) : ℤ) : ℝ) := by
  have hNN : NN q ≠ 0 := by
    rw [G1a0.NN_eq]
    exact_mod_cast (G1a0.nq_pos hq).ne'
  have hqc : toC q ≠ 0 := fun h => hNN (by unfold NN; rw [h, map_zero])
  have hqb : (starRingEnd ℂ) (toC q) ≠ 0 := (map_ne_zero _).2 hqc
  set b := (toC ℓ - toC ℓ') / (starRingEnd ℂ) (toC q) with hb
  set c := cEk q k k' with hc
  have h : (NN q : ℂ) * (c * (starRingEnd ℂ) b) = (toC k' - toC k) * (starRingEnd ℂ) (toC ℓ - toC ℓ') := by
    have hNq : (NN q : ℂ) = toC q * (starRingEnd ℂ) (toC q) := by
      rw [Complex.mul_conj]
      rfl
    rw [hNq, hc, hb, cEk, map_div₀, Complex.conj_conj]
    field_simp
  have hre := congrArg Complex.re h
  rw [Complex.re_ofReal_mul] at hre
  have e : constField b 0 0 * constField c 0 0 + constField b 1 0 * constField c 1 0
      = (c * (starRingEnd ℂ) b).re := by
    simp [constField, Complex.mul_re]
    ring
  rw [e, hre]
  simp [toC, Complex.mul_re]
  ring

end J4Period

open J4Period in
theorem j4_periodCost_holds : j4_periodCost := by
  intro q m T h0 ζ k ℓ k' ℓ' _ _
  have hq := ne_zero_of_norm h0
  set S := (G1a0.fund_finite hq).toFinset with hSdef
  have hS : ∀ x, x ∈ S ↔ x ∈ fund q := fun x => (G1a0.fund_finite hq).mem_toFinset
  obtain ⟨P, hPper, hPg⟩ := T.al0_grad ℓ
  obtain ⟨P', hPper', hPg'⟩ := T.al0_grad ℓ'
  set b := (toC ℓ - toC ℓ') / (starRingEnd ℂ) (toC q) with hb
  set D := dEk T k k' with hD
  set A : Fin 2 → Z2 → ℝ := fun i y => (T.al0 ℓ i y - T.al0 ℓ' i y) + constField b i y with hA
  have hDper : Periodic q D := dEk_per T k k'
  have hPP : ∀ x z, P (x + mulG q z) - P' (x + mulG q z) = P x - P' x := fun x z => by
    rw [hPper, hPper']
  have hAg : ∀ i y, A i y = ((P (y + unitStep i) - P' (y + unitStep i)) - (P y - P' y)) + constField b i 0 := by
    intro i y
    simp only [hA, hPg, hPg', constField]
    ring
  have hAper : Periodic q A := by
    intro i x z
    have s : x + mulG q z + unitStep i = x + unitStep i + mulG q z := by abel
    rw [hAg, hAg, s, hPP, hPP]
  have hstep : ∀ x d, stepVal (T.al ζ ℓ) x d - stepVal (T.al ζ ℓ') x d = stepVal A x d := by
    intro x d
    have h : stepVal A x d = (stepVal (T.al0 ℓ) x d - stepVal (T.al0 ℓ') x d)
        + (b * (starRingEnd ℂ) (toC (step d))).re := by
      rw [hA, stepVal_add_const]
      congr 1
      unfold stepVal
      split_ifs <;> ring
    have e : b = (toC ℓ + hhalf - ζ) / (starRingEnd ℂ) (toC q)
        - (toC ℓ' + hhalf - ζ) / (starRingEnd ℂ) (toC q) := by
      rw [hb]
      ring
    rw [h, stepVal_al, stepVal_al, e, sub_mul, Complex.sub_re]
    ring
  have hpair : ∀ x, pairF T ζ x k ℓ k' ℓ' = -((D 0 x * A 0 x + D 1 x * A 1 x
      + D 0 (x - unitStep 0) * A 0 (x - unitStep 0) + D 1 (x - unitStep 1) * A 1 (x - unitStep 1)) / 2) := by
    intro x
    unfold pairF
    simp only [stepVal_dEk, hstep, ← hD, Fin.sum_univ_four]
    have v0 : ∀ F : Fin 2 → Z2 → ℝ, stepVal F x 0 = F 0 x := fun F => rfl
    have v1 : ∀ F : Fin 2 → Z2 → ℝ, stepVal F x 1 = F 1 x := fun F => rfl
    have v2 : ∀ F : Fin 2 → Z2 → ℝ, stepVal F x 2 = -F 0 (x - unitStep 0) := fun F => rfl
    have v3 : ∀ F : Fin 2 → Z2 → ℝ, stepVal F x 3 = -F 1 (x - unitStep 1) := fun F => rfl
    simp only [v0, v1, v2, v3]
    ring
  have hback : ∀ i : Fin 2, ∑ x ∈ S, D i (x - unitStep i) * A i (x - unitStep i) = ∑ x ∈ S, D i x * A i x := by
    intro i
    have h := sum_shiftS hq hS (fun x => D i x * A i x) (fun x z => by rw [hDper, hAper]) (-unitStep i)
    simpa only [← sub_eq_add_neg] using h
  have hmain : ∑ x ∈ S, (D 0 x * A 0 x + D 1 x * A 1 x)
      = NN q * (constField b 0 0 * constField (cEk q k k') 0 0
        + constField b 1 0 * constField (cEk q k k') 1 0) := by
    have hg := sum_grad_zero hq hS D hDper (dEk_div T k k') (fun y => P y - P' y) hPP
    have e : ∀ x, D 0 x * A 0 x + D 1 x * A 1 x
        = (∑ i : Fin 2, D i x * ((P (x + unitStep i) - P' (x + unitStep i)) - (P x - P' x)))
          + (constField b 0 0 * D 0 x + constField b 1 0 * D 1 x) := by
      intro x
      rw [Fin.sum_univ_two, hAg, hAg]
      ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, hg, zero_add, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hD, sum_dEk T hq hS, sum_dEk T hq hS]
    ring
  have htot : ∑ x ∈ S, pairF T ζ x k ℓ k' ℓ' = -∑ x ∈ S, (D 0 x * A 0 x + D 1 x * A 1 x) := by
    rw [Finset.sum_congr rfl fun x _ => hpair x, Finset.sum_neg_distrib, ← Finset.sum_div]
    simp only [Finset.sum_add_distrib]
    rw [hback, hback]
    ring
  rw [sum_fund hq hS, htot, hmain, hb, mean_product hq, neg_neg]

/-! ### The stack test -/

namespace J4Period

/-- The periodic part of the step to the midpoint. -/
noncomputable def gS {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (k ℓ x : Z2) (d : Fin 4) : ℝ :=
  halfStep T (R.Ta k ℓ x) k ℓ x d

theorem gS_per {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (k ℓ x z : Z2) (d : Fin 4) :
    gS T R k ℓ (x + mulG q z) d = gS T R k ℓ x d := by
  unfold gS halfStep
  rw [R.Ta_per, stepVal_periodic (T.E0_per k)]

theorem pdir_sub {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (ζ : ℂ) (k ℓ x : Z2) (d : Fin 4) :
    pdir d (R.Ta k ℓ x) - stepVal (T.E ζ k) x d / 2
      = gS T R k ℓ x d
        + ((toC ℓ + hhalf - ζ) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (step d))).re / 2 := by
  have e : (toC ℓ + hhalf - ζ) / (starRingEnd ℂ) (toC q)
      = (toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q) - (ζ - toC k) / (starRingEnd ℂ) (toC q) := by
    ring
  rw [stepVal_E, gS, halfStep, e, sub_mul, Complex.sub_re]
  ring

/-- The loss of the stack test, written with periodic data only. -/
theorem pairS_eq {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (ζ : ℂ) (x k ℓ k' ℓ' : Z2) :
    pairS T R ζ x k ℓ k' ℓ' = -∑ d : Fin 4, stepVal (dEk T k k') x d *
      ((gS T R k ℓ x d - gS T R k' ℓ' x d)
        + ((toC ℓ - toC ℓ') / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (step d))).re / 2) := by
  unfold pairS
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [stepVal_dEk, pdir_sub, pdir_sub]
  have e : (toC ℓ - toC ℓ') / (starRingEnd ℂ) (toC q) = (toC ℓ + hhalf - ζ) / (starRingEnd ℂ) (toC q)
      - (toC ℓ' + hhalf - ζ) / (starRingEnd ℂ) (toC q) := by
    ring
  rw [e, sub_mul, Complex.sub_re]
  ring

end J4Period

open J4Period in
theorem j4_torStack_holds : j4_torStack := by
  intro q m T R h0 ζ k ℓ k' ℓ' hc hc'
  have hq := ne_zero_of_norm h0
  set S := (G1a0.fund_finite hq).toFinset with hSdef
  have hS : ∀ x, x ∈ S ↔ x ∈ fund q := fun x => (G1a0.fund_finite hq).mem_toFinset
  set b := (toC ℓ - toC ℓ') / (starRingEnd ℂ) (toC q) with hb
  set D := dEk T k k' with hD
  have hDper : Periodic q D := dEk_per T k k'
  set g : Z2 → Fin 4 → ℝ := fun x d => gS T R k ℓ x d - gS T R k' ℓ' x d with hg
  set W : Z2 → ℝ := fun x => R.V k ℓ x - R.V k' ℓ' x with hW
  have hgper : ∀ x z d, g (x + mulG q z) d = g x d := fun x z d => by simp only [hg, gS_per]
  have hWper : ∀ x z, W (x + mulG q z) = W x := fun x z => by simp only [hW, R.V_per]
  have hgrad : ∀ x d, g x d - g (x + step d) (d + 2) = W (x + step d) - W x := by
    intro x d
    have h1 := R.grad k ℓ hc x d
    have h2 := R.grad k' ℓ' hc' x d
    simp only [hg, hW, gS]
    linarith
  have s0 : ∀ x : Z2, x + step 0 = x + unitStep 0 := fun x => by rw [step_unit0]
  have s1 : ∀ x : Z2, x + step 1 = x + unitStep 1 := fun x => by rw [step_unit1]
  -- the two half edges of one edge
  have pair : ∀ (i : Fin 2) (d d' : Fin 4), (∀ x : Z2, x + step d = x + unitStep i) → d + 2 = d' →
      (∀ x, stepVal D (x + unitStep i) d' = -D i x) →
      ∑ x ∈ S, (D i x * g x d + stepVal D x d' * g x d') = ∑ x ∈ S, D i x * (W (x + unitStep i) - W x) := by
    intro i d d' hs hd hanti
    have h := sum_shiftS hq hS (fun x => stepVal D x d' * g x d') (fun x z => by
      rw [stepVal_periodic hDper, hgper]) (unitStep i)
    rw [Finset.sum_add_distrib, ← h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e := hgrad x d
    rw [hs, hd] at e
    rw [hanti, ← e]
    ring
  have v2 : ∀ (F : Fin 2 → Z2 → ℝ) x, stepVal F x 2 = -F 0 (x - unitStep 0) := fun F x => rfl
  have v3 : ∀ (F : Fin 2 → Z2 → ℝ) x, stepVal F x 3 = -F 1 (x - unitStep 1) := fun F x => rfl
  have p0 := pair 0 0 2 s0 (by decide) (fun x => by rw [v2, add_sub_cancel_right])
  have p1 := pair 1 1 3 s1 (by decide) (fun x => by rw [v3, add_sub_cancel_right])
  have hgz : ∑ x ∈ S, ∑ d : Fin 4, stepVal D x d * g x d = 0 := by
    have hz := sum_grad_zero hq hS D hDper (dEk_div T k k') W hWper
    have e : ∀ x, ∑ d : Fin 4, stepVal D x d * g x d
        = (D 0 x * g x 0 + stepVal D x 2 * g x 2) + (D 1 x * g x 1 + stepVal D x 3 * g x 3) := by
      intro x
      have v0 : stepVal D x 0 = D 0 x := rfl
      have v1 : stepVal D x 1 = D 1 x := rfl
      rw [Fin.sum_univ_four, v0, v1]
      ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, p0, p1, ← Finset.sum_add_distrib]
    simpa only [Fin.sum_univ_two] using hz
  have hback : ∀ i : Fin 2, ∑ x ∈ S, D i (x - unitStep i) = ∑ x ∈ S, D i x := by
    intro i
    have h := sum_shiftS hq hS (D i) (fun x z => hDper i x z) (-unitStep i)
    simpa only [← sub_eq_add_neg] using h
  have hbz : ∑ x ∈ S, ∑ d : Fin 4, stepVal D x d * ((b * (starRingEnd ℂ) (toC (step d))).re / 2)
      = NN q * (constField b 0 0 * constField (cEk q k k') 0 0
        + constField b 1 0 * constField (cEk q k k') 1 0) := by
    have e : ∀ x, ∑ d : Fin 4, stepVal D x d * ((b * (starRingEnd ℂ) (toC (step d))).re / 2)
        = constField b 0 0 / 2 * (D 0 x + D 0 (x - unitStep 0))
          + constField b 1 0 / 2 * (D 1 x + D 1 (x - unitStep 1)) := by
      intro x
      have v0 : stepVal D x 0 = D 0 x := rfl
      have v1 : stepVal D x 1 = D 1 x := rfl
      have b0 : (b * (starRingEnd ℂ) (toC (step 0))).re = constField b 0 0 := by
        simp [step, toC, constField]
      have b1 : (b * (starRingEnd ℂ) (toC (step 1))).re = constField b 1 0 := by
        simp [step, toC, constField, Complex.mul_re]
      have b2 : (b * (starRingEnd ℂ) (toC (step 2))).re = -constField b 0 0 := by
        simp [step, toC, constField, Complex.mul_re]
      have b3 : (b * (starRingEnd ℂ) (toC (step 3))).re = -constField b 1 0 := by
        simp [step, toC, constField, Complex.mul_re]
      rw [Fin.sum_univ_four, v0, v1, v2, v3, b0, b1, b2, b3]
      ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib, hback, hback, hD, sum_dEk T hq hS, sum_dEk T hq hS]
    ring
  have htot : ∑ x ∈ S, pairS T R ζ x k ℓ k' ℓ'
      = -(∑ x ∈ S, ∑ d : Fin 4, stepVal D x d * g x d
        + ∑ x ∈ S, ∑ d : Fin 4, stepVal D x d * ((b * (starRingEnd ℂ) (toC (step d))).re / 2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pairS_eq, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun d _ => mul_add _ _ _
  rw [sum_fund hq hS, htot, hgz, hbz, zero_add, hb, mean_product hq, neg_neg]

/-! ### Periodicity and independence of the phase -/

open J4Period in
theorem j4_periodic_holds : j4_periodic := by
  intro q m T R ζ ζ' x z k ℓ k' ℓ'
  constructor
  · have h : ∀ (ξ : ℂ) (y : Z2), pairF T ξ y k ℓ k' ℓ' = -∑ d : Fin 4, stepVal (dEk T k k') y d *
        ((stepVal (T.al0 ℓ) y d - stepVal (T.al0 ℓ') y d
          + ((toC ℓ - toC ℓ') / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (step d))).re) / 2) := by
      intro ξ y
      unfold pairF
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [stepVal_dEk, stepVal_al, stepVal_al]
      have e : (toC ℓ - toC ℓ') / (starRingEnd ℂ) (toC q) = (toC ℓ + hhalf - ξ) / (starRingEnd ℂ) (toC q)
          - (toC ℓ' + hhalf - ξ) / (starRingEnd ℂ) (toC q) := by
        ring
      rw [e, sub_mul, Complex.sub_re]
      ring
    have hal : ∀ (l : Z2) (d : Fin 4), stepVal (T.al0 l) (x + mulG q z) d = stepVal (T.al0 l) x d := by
      intro l d
      obtain ⟨P, hPper, hPg⟩ := T.al0_grad l
      refine stepVal_periodic (fun i y w => ?_) x z d
      rw [hPg, hPg, show y + mulG q w + unitStep i = y + unitStep i + mulG q w by abel, hPper, hPper]
    rw [h, h]
    simp only [stepVal_periodic (dEk_per T k k'), hal]
  · rw [pairS_eq, pairS_eq]
    simp only [stepVal_periodic (dEk_per T k k'), gS_per]

end FinalRotors

#print axioms FinalRotors.j4_periodCost_holds
#print axioms FinalRotors.j4_torStack_holds
#print axioms FinalRotors.j4_periodic_holds
