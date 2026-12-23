/-
Symmetry in final rotors: each of the two true fields, with an
orientation, is a system on a comparison region.
-/
import FinalRotors.H2
import FinalRotors.S2
import FinalRotors.X1d

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

namespace H2Sys

/-- `P₀` in the coordinates about `r z`. -/
private theorem P0_form (r : ℝ) (z : ℂ) :
    ∃ c p q : ℝ, ∀ x : Z2, P0 r z x = c + p * ((x 0 : ℝ) - (r * z).re) + q * ((x 1 : ℝ) - (r * z).im)
      + (((x 0 : ℝ) - (r * z).re) ^ 2 + ((x 1 : ℝ) - (r * z).im) ^ 2) / 4
      + ((z ^ 2)⁻¹.re * (((x 0 : ℝ) - (r * z).re) ^ 2 - ((x 1 : ℝ) - (r * z).im) ^ 2)
          - 2 * (z ^ 2)⁻¹.im * ((x 0 : ℝ) - (r * z).re) * ((x 1 : ℝ) - (r * z).im)) / 4 := by
  unfold P0
  generalize (starRingEnd ℂ) (r * (z - z / (‖z‖ ^ 2 : ℝ)) / 2) = C
  generalize radial r (r * z) = c
  refine ⟨c, C.re, -C.im, fun x => ?_⟩
  have h1 : (toC x - r * z).re = (x 0 : ℝ) - (r * z).re := by simp [toC]
  have h2 : (toC x - r * z).im = (x 1 : ℝ) - (r * z).im := by simp [toC]
  have h3 : ((toC x - r * z) ^ 2 / z ^ 2).re
      = (z ^ 2)⁻¹.re * ((toC x - r * z).re ^ 2 - (toC x - r * z).im ^ 2)
        - 2 * (z ^ 2)⁻¹.im * (toC x - r * z).re * (toC x - r * z).im := by
    rw [div_eq_mul_inv, Complex.mul_re, pow_two (toC x - r * z), Complex.mul_re, Complex.mul_im]
    ring
  rw [h3, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re C, h1, h2]
  ring

/-- The two differences of `P₀` are affine, with the Hessian of the text. -/
private theorem P0_diff (r : ℝ) (z : ℂ) (x : Z2) :
    P0 r z (x + unitStep 0) - P0 r z x = P0 r z (unitStep 0) - P0 r z 0
        + (x 0 : ℝ) / 2 + ((z ^ 2)⁻¹.re * x 0 - (z ^ 2)⁻¹.im * x 1) / 2 ∧
    P0 r z (x + unitStep 1) - P0 r z x = P0 r z (unitStep 1) - P0 r z 0
        + (x 1 : ℝ) / 2 - ((z ^ 2)⁻¹.re * x 1 + (z ^ 2)⁻¹.im * x 0) / 2 := by
  obtain ⟨c, p, q, h⟩ := P0_form r z
  constructor
  · rw [h (x + unitStep 0), h x, h (unitStep 0), h 0]
    simp [unitStep]
    ring
  · rw [h (x + unitStep 1), h x, h (unitStep 1), h 0]
    simp [unitStep]
    ring

private theorem lap_P0 (r : ℝ) (z : ℂ) (x : Z2) : lap (P0 r z) x = 1 := by
  obtain ⟨c, p, q, h⟩ := P0_form r z
  have s0 : ∀ d : Fin 4, ((x + step d) 0 : ℝ) = x 0 + (![1, 0, -1, 0] : Fin 4 → ℝ) d := fun d => by
    fin_cases d <;> simp [step]
  have s1 : ∀ d : Fin 4, ((x + step d) 1 : ℝ) = x 1 + (![0, 1, 0, -1] : Fin 4 → ℝ) d := fun d => by
    fin_cases d <;> simp [step]
  unfold lap
  simp only [Fin.sum_univ_four, h, s0, s1]
  simp
  ring

/-- A field which differs from another one by a gradient does so along every step. -/
private theorem stepVal_grad (F G : Fin 2 → Z2 → ℝ) (φ : Z2 → ℝ)
    (h : ∀ i y, F i y = G i y + (φ (y + unitStep i) - φ y)) (x : Z2) (d : Fin 4) :
    stepVal F x d = stepVal G x d + (φ (x + step d) - φ x) := by
  have u0 : step 0 = unitStep 0 := by decide
  have u1 : step 1 = unitStep 1 := by decide
  have s2 : step 2 = -unitStep 0 := by decide
  have s3 : step 3 = -unitStep 1 := by decide
  fin_cases d <;> simp [stepVal, h, u0, u1, s2, s3, ← sub_eq_add_neg] <;> ring

private theorem pp_eq_pdir (w : Z2 → ℤ) (d : Fin 4) (y : Z2) : pp w d y = pdir d (topDir (w y)) := by
  unfold pp pdir
  rw [mod_kap]
  push_cast
  ring

private theorem div_P0 (r : ℝ) (z m0 : ℂ) (w : Z2 → ℤ) (x : Z2) :
    divg (Efld w r z m0) x = divg (fun i y => (cur w i y : ℝ)) x + lap (P0 r z) x := by
  have l : lap (P0 r z) x = ∑ i : Fin 2, ((P0 r z (x + unitStep i) - P0 r z x)
      - (P0 r z x - P0 r z (x - unitStep i))) := by
    have u0 : step 0 = unitStep 0 := by decide
    have u1 : step 1 = unitStep 1 := by decide
    have s2 : step 2 = -unitStep 0 := by decide
    have s3 : step 3 = -unitStep 1 := by decide
    simp only [lap, Fin.sum_univ_four, Fin.sum_univ_two, u0, u1, s2, s3, ← sub_eq_add_neg]
    ring
  rw [l]
  unfold divg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Efld, constField, sub_add_cancel]
  ring

theorem trueSysSystem_holds : trueSysSystem := by
  intro n A u hagg r z m0 _ B hB w hw η hη
  set W : Z2 → ℤ := fun y => (w y : ℤ) with hW
  -- on the region both lists have inflow one
  have hinfl : ∀ x ∈ B, inflow W x = 1 := by
    intro x hx
    obtain ⟨hx0, hux, -, hxA⟩ := hB.1 x hx
    rcases hw with hw | hw
    · rw [hW, hw, AggregateInflow_holds n A u hagg x, if_neg hx0, sub_zero,
        Set.indicator_of_mem (used_mem hagg x hux)]
    · rw [hW, hw, inflow_rotCount_holds n A u hagg x, if_neg hx0, sub_zero, Set.indicator_of_mem hxA]
  have hc : ∀ (i : Fin 2) (y : Z2), constField (1 / 2 - I / 2) i y = (![1 / 2, -1 / 2] : Fin 2 → ℝ) i := by
    intro i y
    fin_cases i <;> simp [constField]
    all_goals norm_num
  -- `E` is the error field minus a gradient
  set φ : Z2 → ℝ := fun y => P0 r z y - (w y : ℝ) / 4 - (m0.re * y 0 + m0.im * y 1) with hφdef
  have hφ : ∀ i y, Efld W r z m0 i y = errField W i y + (φ (y + unitStep i) - φ y) := by
    intro i y
    have hm : constField m0 i y = (m0.re * (y + unitStep i) 0 + m0.im * (y + unitStep i) 1)
        - (m0.re * y 0 + m0.im * y 1) := by
      fin_cases i <;> simp [constField, unitStep] <;> ring
    simp only [Efld, errField, hc, hm, hφdef, hW, Int.cast_natCast]
    ring
  refine ⟨?_, ?_, fun i x hx hxi => hη.1 i x hx hxi, ?_, ?_, hη.2.2.1, hη.2.2.2⟩
  · intro x hx _
    show divg (Efld W r z m0) x = 0
    rw [div_P0, (StackField_holds W).1 x, hinfl x hx, lap_P0]
    norm_num
  · intro x _
    have hlam : lamOf z = ((1 / 2 : ℝ) : ℂ) * ((starRingEnd ℂ) ((z ^ 2)⁻¹) - 1) := by
      have e : ((starRingEnd ℂ) z)⁻¹ ^ 2 = (starRingEnd ℂ) ((z ^ 2)⁻¹) := by
        rw [map_inv₀, map_pow, inv_pow]
      unfold lamOf
      rw [e]
      push_cast
      ring
    have hre : (lamOf z * (starRingEnd ℂ) (toC x)).re
        = (((z ^ 2)⁻¹.re - 1) * x 0 - (z ^ 2)⁻¹.im * x 1) / 2 := by
      rw [hlam]
      generalize (z ^ 2)⁻¹ = k
      simp [Complex.mul_re, Complex.mul_im, toC]
      ring
    have him : (lamOf z * (starRingEnd ℂ) (toC x)).im
        = (-((z ^ 2)⁻¹.im * x 0) - ((z ^ 2)⁻¹.re - 1) * x 1) / 2 := by
      rw [hlam]
      generalize (z ^ 2)⁻¹ = k
      simp [Complex.mul_re, Complex.mul_im, toC]
      ring
    have u0 : step 0 = unitStep 0 := by decide
    have u1 : step 1 = unitStep 1 := by decide
    have t0 : (theta0 r z - m0).re = P0 r z (unitStep 0) - P0 r z 0 - 1 / 2 - m0.re := by
      simp [theta0, u0]
    have t1 : (theta0 r z - m0).im = P0 r z (unitStep 1) - P0 r z 0 + 1 / 2 - m0.im := by
      simp [theta0, u1]
    have m00 : constField m0 0 x = m0.re := by simp [constField]
    have m01 : constField m0 1 x = m0.im := by simp [constField]
    obtain ⟨d0, d1⟩ := P0_diff r z x
    refine ⟨⟨cur W 0 x + x 0, ?_⟩, ⟨cur W 1 x, ?_⟩⟩
    · show Efld W r z m0 0 x - (theta0 r z - m0 + lamOf z * (starRingEnd ℂ) (toC x)).re = _
      rw [Complex.add_re, t0, hre]
      simp only [Efld, hc, m00, d0, Matrix.cons_val_zero]
      push_cast
      ring
    · show Efld W r z m0 1 x - (theta0 r z - m0 + lamOf z * (starRingEnd ℂ) (toC x)).im = _
      rw [Complex.add_im, t1, him]
      simp only [Efld, hc, m01, d1, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
  · obtain ⟨g, hg⟩ := hη.2.1
    refine ⟨fun y => -(g y + φ y), fun i x hx hxi => ?_⟩
    show η i x - Efld W r z m0 i x = -(g (x + unitStep i) + φ (x + unitStep i)) - -(g x + φ x)
    linarith [hg i x hx hxi, hφ i x]
  · refine ⟨fun y => -φ y, fun x d _ _ => ?_⟩
    have hr := X1a.stepVal_rev (Efld W r z m0) x d
    have hs := stepVal_grad _ _ φ hφ x d
    rw [X1d.stepVal_err, pp_eq_pdir, pp_eq_pdir] at hs
    show -φ x + (pdir d (topDir (W x)) - stepVal (Efld W r z m0) x d / 2)
      = -φ (x + step d) + (pdir (d + 2) (topDir (W (x + step d)))
          - stepVal (Efld W r z m0) (x + step d) (d + 2) / 2)
    rw [hr]
    linarith

end H2Sys

theorem trueSysSystem_holds : trueSysSystem := H2Sys.trueSysSystem_holds

end FinalRotors

#print axioms FinalRotors.trueSysSystem_holds
