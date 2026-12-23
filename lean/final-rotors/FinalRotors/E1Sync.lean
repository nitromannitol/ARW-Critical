/-
The phase of each site: how the two reference fields change under a translation, their classes, the
divergence and the potential, the integer differences from a true system, and the corrected values at a vertex.

The one computation is `ζ_x / q̄ = c / q̄ + θ + W x`.
-/
import FinalRotors.E1

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

namespace E1Sync

theorem toC_add (a b : Z2) : toC (a + b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC]

theorem toC_ne {q : Z2} (hq : q ≠ 0) : toC q ≠ 0 := by
  intro h
  apply hq
  funext i
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp [toC] at h0 h1
  fin_cases i <;> assumption

theorem conj_ne {q : Z2} (hq : q ≠ 0) : (starRingEnd ℂ) (toC q) ≠ 0 := by
  simpa using toC_ne hq

theorem cf_add (a b : ℂ) (i : Fin 2) (x : Z2) : constField (a + b) i x = constField a i x + constField b i x := by
  unfold constField
  split_ifs <;> simp

theorem cf_sub (a b : ℂ) (i : Fin 2) (x : Z2) : constField (a - b) i x = constField a i x - constField b i x := by
  unfold constField
  split_ifs <;> simp

variable {q m : Z2} (T : TorusFields q m) (lam θ : ℂ)

theorem zeta_add (hq : q ≠ 0) (x z : Z2) :
    zetaAt T lam θ (x + z) = zetaAt T lam θ x + (starRingEnd ℂ) (toC q) * Wsl lam q m z := by
  have h0 := toC_ne hq
  have h1 := conj_ne hq
  unfold zetaAt Mmap mu Wsl
  rw [toC_add]
  simp only [map_div₀, map_add]
  field_simp
  ring

theorem E_add (hq : q ≠ 0) (k : Z2) (i : Fin 2) (x z y : Z2) :
    T.E (zetaAt T lam θ (x + z)) k i y = T.E (zetaAt T lam θ x) k i y + constField (Wsl lam q m z) i y := by
  have h1 := conj_ne hq
  unfold TorusFields.E
  have e : (zetaAt T lam θ (x + z) - toC k) / (starRingEnd ℂ) (toC q)
      = (zetaAt T lam θ x - toC k) / (starRingEnd ℂ) (toC q) + Wsl lam q m z := by
    rw [zeta_add T lam θ hq]
    field_simp
    ring
  rw [e, cf_add]
  ring

theorem al_add (hq : q ≠ 0) (ℓ : Z2) (i : Fin 2) (x z y : Z2) :
    T.al (zetaAt T lam θ (x + z)) ℓ i y = T.al (zetaAt T lam θ x) ℓ i y - constField (Wsl lam q m z) i y := by
  have h1 := conj_ne hq
  unfold TorusFields.al
  have e : (toC ℓ + hhalf - zetaAt T lam θ (x + z)) / (starRingEnd ℂ) (toC q)
      = (toC ℓ + hhalf - zetaAt T lam θ x) / (starRingEnd ℂ) (toC q) - Wsl lam q m z := by
    rw [zeta_add T lam θ hq]
    field_simp
    ring
  rw [e, cf_sub]
  ring

end E1Sync

open E1Sync

theorem e1_sync_holds : e1_sync := by
  intro q m T hq lam θ x z
  exact ⟨zeta_add T lam θ hq x z, fun k i => E_add T lam θ hq k i x z _, fun ℓ i => al_add T lam θ hq ℓ i x z _⟩

namespace E1Sync

variable {q m : Z2} (T : TorusFields q m) (lam θ : ℂ)

theorem E_phase (hq : q ≠ 0) (k x : Z2) :
    (zetaAt T lam θ x - toC k) / (starRingEnd ℂ) (toC q)
      = (θ + lam * (starRingEnd ℂ) (toC x)) - (L0 q m x + (toC k - T.c) / (starRingEnd ℂ) (toC q)) := by
  have h0 := toC_ne hq
  have h1 := conj_ne hq
  unfold zetaAt Mmap mu L0
  simp only [map_div₀]
  field_simp
  ring

theorem sync_class (hq : q ≠ 0) (k x : Z2) :
    (∃ n : ℤ, syncE T lam θ k 0 x - (θ + lam * (starRingEnd ℂ) (toC x)).re = n) ∧
      ∃ n : ℤ, syncE T lam θ k 1 x - (θ + lam * (starRingEnd ℂ) (toC x)).im = n := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := T.E0_class k x
  constructor
  · refine ⟨a, ?_⟩
    rw [← ha]
    simp only [syncE, TorusFields.E, constField, if_pos, E_phase T lam θ hq, Complex.sub_re]
    ring
  · refine ⟨b, ?_⟩
    rw [← hb]
    simp only [syncE, TorusFields.E, constField, one_ne_zero, if_false, E_phase T lam θ hq, Complex.sub_im]
    ring

theorem sync_divg (hq : q ≠ 0) (k x : Z2) : divg (syncE T lam θ k) x = 0 := by
  have h : ∀ i : Fin 2, syncE T lam θ k i (x - unitStep i)
      = T.E (zetaAt T lam θ x) k i (x - unitStep i) - constField (Wsl lam q m (unitStep i)) i x := by
    intro i
    have h := E_add T lam θ hq k i (x - unitStep i) (unitStep i) (x - unitStep i)
    rw [sub_add_cancel] at h
    unfold syncE
    rw [h]
    exact (add_sub_cancel_right _ _).symm
  have h0 := T.E0_div k x
  simp only [divg, Fin.sum_univ_two] at h0 ⊢
  rw [h 0, h 1]
  have hw : constField (Wsl lam q m (unitStep 0)) 0 x + constField (Wsl lam q m (unitStep 1)) 1 x = 0 := by
    have e0 : toC (unitStep 0) = 1 := by apply Complex.ext <;> simp [toC, unitStep]
    have e1 : toC (unitStep 1) = I := by apply Complex.ext <;> simp [toC, unitStep]
    simp [constField, Wsl, e0, e1]
  simp only [syncE, TorusFields.E, constField, if_pos, one_ne_zero, if_false] at hw ⊢
  linarith

theorem al_phase (hq : q ≠ 0) (ℓ x : Z2) :
    (toC ℓ + hhalf - zetaAt T lam θ x) / (starRingEnd ℂ) (toC q)
      = ((toC ℓ + hhalf - T.c) / (starRingEnd ℂ) (toC q) - θ) - Wsl lam q m x := by
  have h0 := toC_ne hq
  have h1 := conj_ne hq
  unfold zetaAt Mmap mu Wsl
  simp only [map_div₀]
  field_simp
  ring

theorem sync_grad (hq : q ≠ 0) (ℓ : Z2) :
    ∃ g : Z2 → ℝ, ∀ i x, syncAl T lam θ ℓ i x = g (x + unitStep i) - g x := by
  obtain ⟨P, _, hP⟩ := T.al0_grad ℓ
  set C : ℂ := (toC ℓ + hhalf - T.c) / (starRingEnd ℂ) (toC q) - θ with hC
  set w : ℂ := lam - toC m / (starRingEnd ℂ) (toC q) with hw
  refine ⟨fun x => P x + (C.re * x 0 + C.im * x 1 - w.re * ((x 0 : ℝ) * ((x 0 : ℝ) - 1) / 2)
    - w.im * (x 0 : ℝ) * (x 1 : ℝ) + w.re * ((x 1 : ℝ) * ((x 1 : ℝ) - 1) / 2)), fun i x => ?_⟩
  unfold syncAl TorusFields.al
  rw [al_phase T lam θ hq, ← hC, hP]
  unfold Wsl
  rw [← hw]
  fin_cases i <;> simp [constField, toC, unitStep] <;> ring

theorem sync_sum (k ℓ : Z2) (i : Fin 2) (x : Z2) :
    syncE T lam θ k i x + syncAl T lam θ ℓ i x = etaRef T k ℓ i x := by
  have e : (toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)
      = (zetaAt T lam θ x - toC k) / (starRingEnd ℂ) (toC q)
        + (toC ℓ + hhalf - zetaAt T lam θ x) / (starRingEnd ℂ) (toC q) := by
    rw [← add_div]
    congr 1
    ring
  unfold syncE syncAl TorusFields.E TorusFields.al etaRef
  rw [e, cf_add]
  ring

end E1Sync

theorem e1_fields_holds : e1_fields := by
  intro q m T hq lam θ k ℓ
  exact ⟨sync_class T lam θ hq k, sync_divg T lam θ hq k, sync_grad T lam θ hq ℓ,
    fun i x => sync_sum T lam θ k ℓ i x⟩

namespace E1Sync

variable {q m : Z2} (T : TorusFields q m) (lam θ : ℂ)

theorem al_class (hq : q ≠ 0) (ℓ x : Z2) :
    (∃ n : ℤ, syncAl T lam θ ℓ 0 x - (hhalf - (θ + lam * (starRingEnd ℂ) (toC x))).re = n) ∧
      ∃ n : ℤ, syncAl T lam θ ℓ 1 x - (hhalf - (θ + lam * (starRingEnd ℂ) (toC x))).im = n := by
  have h0 := toC_ne hq
  have h1 := conj_ne hq
  have e : (toC ℓ + hhalf - zetaAt T lam θ x) / (starRingEnd ℂ) (toC q)
      = (hhalf - (θ + lam * (starRingEnd ℂ) (toC x)))
        - (hhalf - L0 q m x + (T.c - toC ℓ - hhalf) / (starRingEnd ℂ) (toC q)) := by
    unfold zetaAt Mmap mu L0
    simp only [map_div₀]
    field_simp
    ring
  obtain ⟨⟨a, ha⟩, b, hb⟩ := T.al0_class ℓ x
  constructor
  · refine ⟨a, ?_⟩
    rw [← ha]
    unfold syncAl TorusFields.al
    rw [e]
    simp only [constField, if_pos, Complex.sub_re]
    ring
  · refine ⟨b, ?_⟩
    rw [← hb]
    unfold syncAl TorusFields.al
    rw [e]
    simp only [constField, one_ne_zero, if_false, Complex.sub_im]
    ring

end E1Sync

theorem e1_true_holds : e1_true := by
  intro q m T hq lam θ B X hX i x hx
  have hre : hhalf.re = 1 / 2 := by simp [hhalf]
  have him : hhalf.im = 1 / 2 := by simp [hhalf]
  refine ⟨fun k => ?_, fun hxi ℓ => ?_⟩
  · obtain ⟨⟨a, ha⟩, b, hb⟩ := hX.frac x hx
    obtain ⟨⟨c, hc⟩, d, hd⟩ := sync_class T lam θ hq k x
    fin_cases i
    · refine ⟨a - c, ?_⟩
      change X.E 0 x - syncE T lam θ k 0 x = ((a - c : ℤ) : ℝ)
      push_cast
      linarith
    · refine ⟨b - d, ?_⟩
      change X.E 1 x - syncE T lam θ k 1 x = ((b - d : ℤ) : ℝ)
      push_cast
      linarith
  · obtain ⟨⟨a, ha⟩, b, hb⟩ := hX.frac x hx
    obtain ⟨⟨c, hc⟩, d, hd⟩ := al_class T lam θ hq ℓ x
    rw [Complex.sub_re, hre] at hc
    rw [Complex.sub_im, him] at hd
    have hη : ∃ e : ℤ, X.η i x - 1 / 2 = e := by
      rcases hX.half i x hx hxi with h | h
      · exact ⟨0, by rw [h]; norm_num⟩
      · exact ⟨-1, by rw [h]; norm_num⟩
    obtain ⟨e, he⟩ := hη
    fin_cases i
    · change X.η 0 x - 1 / 2 = (e : ℝ) at he
      refine ⟨e - a - c, ?_⟩
      change X.η 0 x - X.E 0 x - syncAl T lam θ ℓ 0 x = ((e - a - c : ℤ) : ℝ)
      push_cast
      linarith
    · change X.η 1 x - 1 / 2 = (e : ℝ) at he
      refine ⟨e - b - d, ?_⟩
      change X.η 1 x - X.E 1 x - syncAl T lam θ ℓ 1 x = ((e - b - d : ℤ) : ℝ)
      push_cast
      linarith

namespace E1Sync

variable {q m : Z2} (T : TorusFields q m) (lam θ : ℂ)

theorem sum_stepVal (F : Fin 2 → Z2 → ℝ) (x : Z2) : ∑ d : Fin 4, stepVal F x d = divg F x := by
  simp only [divg, Fin.sum_univ_two, Fin.sum_univ_four, stepVal]
  simp only [Fin.reduceEq, if_true, if_false]
  ring

theorem toC_step (d : Fin 4) : toC (step d) = ![1, I, -1, -I] d := by
  fin_cases d <;> apply Complex.ext <;> simp [toC, step]

theorem abs_corr (hq : q ≠ 0) (d : Fin 4) : |corr lam q m d| ≤ epsOf lam q m / NN q := by
  have h0 := toC_ne hq
  have h1 := conj_ne hq
  have e : epsOf lam q m / NN q = ‖lam - toC m / (starRingEnd ℂ) (toC q)‖ := by
    have h : mu lam q m = (starRingEnd ℂ) (toC q)
        * ((starRingEnd ℂ) (toC q) * (lam - toC m / (starRingEnd ℂ) (toC q))) := by
      unfold mu
      field_simp
    unfold epsOf NN
    rw [h, norm_mul, norm_mul, Complex.norm_conj, Complex.normSq_eq_norm_sq]
    have : ‖toC q‖ ≠ 0 := norm_ne_zero_iff.2 h0
    field_simp
  rw [e]
  unfold corr
  split_ifs
  · refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    have hs : ‖toC (step d)‖ = 1 := by
      rw [toC_step]
      fin_cases d <;> simp
    rw [norm_mul, norm_mul, Complex.norm_conj, hs, mul_one, mul_one]
  · rw [abs_zero]
    exact norm_nonneg _

theorem E_corr (hq : q ≠ 0) (x k : Z2) (d : Fin 4) :
    Eref T lam (zetaAt T lam θ x) x k d = stepVal (syncE T lam θ k) x d := by
  have h : ∀ i : Fin 2, syncE T lam θ k i (x - unitStep i)
      = T.E (zetaAt T lam θ x) k i (x - unitStep i) - constField (Wsl lam q m (unitStep i)) i x := by
    intro i
    have h := E_add T lam θ hq k i (x - unitStep i) (unitStep i) (x - unitStep i)
    rw [sub_add_cancel] at h
    unfold syncE
    rw [h]
    exact (add_sub_cancel_right _ _).symm
  have e0 : toC (unitStep 0) = 1 := by apply Complex.ext <;> simp [toC, unitStep]
  have e1 : toC (unitStep 1) = I := by apply Complex.ext <;> simp [toC, unitStep]
  have s2 : toC (step 2) = -1 := by rw [toC_step]; rfl
  have s3 : toC (step 3) = -I := by rw [toC_step]; rfl
  unfold Eref
  fin_cases d
  · simp [stepVal, corr, syncE]
  · simp [stepVal, corr, syncE]
  · simp only [Fin.reduceFinMk, stepVal, corr, Fin.reduceEq, or_false, if_true, if_false]
    rw [h 0, s2]
    simp [constField, Wsl, e0]
    ring
  · simp only [Fin.reduceFinMk, stepVal, corr, Fin.reduceEq, or_true, if_true, if_false]
    rw [h 1, s3]
    simp [constField, Wsl, e1]
    ring

theorem al_corr (hq : q ≠ 0) (x ℓ : Z2) (d : Fin 4) :
    stepVal (T.al (zetaAt T lam θ x) ℓ) x d - corr lam q m d = stepVal (syncAl T lam θ ℓ) x d := by
  have h : ∀ i : Fin 2, syncAl T lam θ ℓ i (x - unitStep i)
      = T.al (zetaAt T lam θ x) ℓ i (x - unitStep i) + constField (Wsl lam q m (unitStep i)) i x := by
    intro i
    have h := al_add T lam θ hq ℓ i (x - unitStep i) (unitStep i) (x - unitStep i)
    rw [sub_add_cancel] at h
    unfold syncAl
    rw [h]
    exact (sub_add_cancel _ _).symm
  have e0 : toC (unitStep 0) = 1 := by apply Complex.ext <;> simp [toC, unitStep]
  have e1 : toC (unitStep 1) = I := by apply Complex.ext <;> simp [toC, unitStep]
  have s2 : toC (step 2) = -1 := by rw [toC_step]; rfl
  have s3 : toC (step 3) = -I := by rw [toC_step]; rfl
  fin_cases d
  · simp [stepVal, corr, syncAl]
  · simp [stepVal, corr, syncAl]
  · simp only [Fin.reduceFinMk, stepVal, corr, Fin.reduceEq, or_false, if_true, if_false]
    rw [h 0, s2]
    simp [constField, Wsl, e0]
    ring
  · simp only [Fin.reduceFinMk, stepVal, corr, Fin.reduceEq, or_true, if_true, if_false]
    rw [h 1, s3]
    simp [constField, Wsl, e1]
    ring

theorem E_divg (k x : Z2) (ζ : ℂ) : divg (T.E ζ k) x = 0 := by
  have h0 := T.E0_div k x
  simp only [divg, Fin.sum_univ_two] at h0 ⊢
  simp only [TorusFields.E, constField]
  linarith

end E1Sync

theorem e1_corr_holds : e1_corr := by
  intro q m T hq lam θ x k ℓ
  refine ⟨E_corr T lam θ hq x k, al_corr T lam θ hq x ℓ, abs_corr lam hq, ?_, fun ζ' => ?_⟩
  · simp only [E_corr T lam θ hq]
    rw [sum_stepVal, sync_divg T lam θ hq]
  · rw [sum_stepVal, E_divg]

end FinalRotors

#print axioms FinalRotors.e1_sync_holds
#print axioms FinalRotors.e1_fields_holds
#print axioms FinalRotors.e1_true_holds
#print axioms FinalRotors.e1_corr_holds
