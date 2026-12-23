import FinalRotors.E1Sync
import FinalRotors.F3

/-!
# The stack loss at a vertex is not negative

At a vertex of a system whose four neighbours lie in it, the differences between the true current and the
reference current are integers with zero sum, so the loss is a natural number.
-/

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

namespace K2Loss

private lemma fin4 : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
private lemma two_step : step 2 = -unitStep 0 := by decide
private lemma three_step : step 3 = -unitStep 1 := by decide

end K2Loss

theorem lossS_nonneg {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (X : Sys) (hq : q ≠ 0)
    (hcorr : e1_corr) (lam θ : ℂ) (B : Set Z2) (x : Z2) (hX : IsSystem B lam θ X) (hx : x ∈ B)
    (hnb : ∀ d, x + step d ∈ B) (k ℓ : Z2) : 0 ≤ lossS T R X lam (zetaAt T lam θ x) x k ℓ := by
  have hc := hcorr q m T hq lam θ x k ℓ
  dsimp only at hc
  obtain ⟨hE, -, -, hZ, -⟩ := hc
  have h2 : x - unitStep 0 ∈ B := by
    have := hnb 2
    rwa [K2Loss.two_step, ← sub_eq_add_neg] at this
  have h3 : x - unitStep 1 ∈ B := by
    have := hnb 3
    rwa [K2Loss.three_step, ← sub_eq_add_neg] at this
  have htrue := e1_true_holds q m T hq lam θ B X hX
  have hint : ∀ d, ∃ n : ℤ,
      stepVal X.E x d - Eref T lam (zetaAt T lam θ x) x k d = n := by
    intro d
    rw [hE d]
    obtain ⟨n0, a0⟩ := (htrue 0 x hx).1 k
    obtain ⟨n1, a1⟩ := (htrue 1 x hx).1 k
    obtain ⟨n2, a2⟩ := (htrue 0 _ h2).1 k
    obtain ⟨n3, a3⟩ := (htrue 1 _ h3).1 k
    rcases K2Loss.fin4 d with rfl | rfl | rfl | rfl
    · exact ⟨n0, a0⟩
    · exact ⟨n1, a1⟩
    · refine ⟨-n2, ?_⟩
      change -X.E 0 (x - unitStep 0) - -(syncE T lam θ k 0 (x - unitStep 0)) = ((-n2 : ℤ) : ℝ)
      push_cast; linarith
    · refine ⟨-n3, ?_⟩
      change -X.E 1 (x - unitStep 1) - -(syncE T lam θ k 1 (x - unitStep 1)) = ((-n3 : ℤ) : ℝ)
      push_cast; linarith
  have hsum : ∑ d : Fin 4, stepVal X.E x d = 0 := by
    have hdiv := hX.solenoidal x hx hnb
    unfold divg at hdiv
    rw [Fin.sum_univ_two] at hdiv
    rw [Fin.sum_univ_four]
    change X.E 0 x + X.E 1 x + -X.E 0 (x - unitStep 0) + -X.E 1 (x - unitStep 1) = 0
    linarith
  choose A hA using hint
  have hA0 : ∑ d, A d = 0 := by
    have : ((∑ d, A d : ℤ) : ℝ) = 0 := by
      push_cast
      simp only [← hA]
      rw [Finset.sum_sub_distrib, hsum, hZ, sub_zero]
    exact_mod_cast this
  obtain ⟨C, -, hv⟩ := lemVertex_holds
  obtain ⟨⟨n, hn⟩, -⟩ := hv (X.arrow x) (R.Ta k ℓ x) (fun d => stepVal X.E x d)
    (fun d => Eref T lam (zetaAt T lam θ x) x k d) A hA hA0
  have : lossS T R X lam (zetaAt T lam θ x) x k ℓ = n := hn
  rw [this]; positivity

#print axioms lossS_nonneg

end FinalRotors
