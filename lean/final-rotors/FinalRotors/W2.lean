/-
Symmetry in final rotors: `∑ (E - E_k°) w = 0` at a vertex without stack loss, hence `w`
is orthogonal to the difference of two reference currents.
-/
import FinalRotors.Interfaces
import FinalRotors.J1Aux

namespace FinalRotors

open AlignedRotor

namespace W2

/-- `w` is the difference of the two arrow terms plus a constant. -/
private lemma dep_pdir (d : Fin 4) (m n : ℤ) :
    (dep d n : ℝ) - dep d m = pdir d (topDir n) - pdir d (topDir m) + ((n : ℝ) - m) / 4 := by
  have key : ∀ d r : Fin 4, (((d - (![1, 0, 3, 2] : Fin 4 → Fin 4) r : Fin 4).val : ℕ) : ℤ)
      = ((![3, 0, 1, 2] : Fin 4 → ℤ) d + (r.val : ℤ)) % 4 := by decide
  have off : ∀ d : Fin 4, ∀ m : ℤ,
      4 * dep d m = m + (![3, 0, 1, 2] : Fin 4 → ℤ) d - ((d - topDir m : Fin 4).val : ℤ) := by
    intro d m
    have k := key d ⟨(m % 4).toNat, by omega⟩
    have e : (((m % 4).toNat : ℕ) : ℤ) = m % 4 := Int.toNat_of_nonneg (by omega)
    change (((d - topDir m : Fin 4).val : ℕ) : ℤ)
      = ((![3, 0, 1, 2] : Fin 4 → ℤ) d + (((m % 4).toNat : ℕ) : ℤ)) % 4 at k
    rw [e] at k
    rw [k]
    unfold dep
    generalize (![3, 0, 1, 2] : Fin 4 → ℤ) d = a
    omega
  have h1 := congrArg (fun z : ℤ => (z : ℝ)) (off d n)
  have h2 := congrArg (fun z : ℤ => (z : ℝ)) (off d m)
  push_cast at h1 h2
  unfold pdir
  linarith

private lemma sum_corr (lam : ℂ) (q m : Z2) : ∑ d : Fin 4, corr lam q m d = 0 := by
  have h2 : toC (step 2) = -1 := by
    have : step 2 = ![-1, 0] := by decide
    rw [this]; apply Complex.ext <;> simp [toC]
  have h3 : toC (step 3) = -Complex.I := by
    have : step 3 = ![0, -1] := by decide
    rw [this]; apply Complex.ext <;> simp [toC]
  have d : (0 : Fin 4) ≠ 2 ∧ (0 : Fin 4) ≠ 3 ∧ (1 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 3 := by decide
  simp [Fin.sum_univ_four, corr, d.1, d.2.1, d.2.2.1, d.2.2.2, h2, h3, mul_assoc]

end W2

open W2 in
/-- **The passage between windows** (`wPassage`). -/
theorem wPassage_holds : wPassage := by
  intro q m T R u v E η η' lam ζ y k ℓ k' ℓ' hdiv h1 h2 h3 h4
  have key : ∀ k ℓ : Z2, lossS T R ⟨E, η, fun x => topDir (u x)⟩ lam ζ y k ℓ = 0 →
      lossS T R ⟨E, η', fun x => topDir (v x)⟩ lam ζ y k ℓ = 0 →
      ∑ d : Fin 4, (stepVal E y d - Eref T lam ζ y k d) * (wOf u v y d : ℝ) = 0 := by
    intro k ℓ hu hv
    have htot : ∑ d : Fin 4, (stepVal E y d - Eref T lam ζ y k d) = 0 := by
      unfold Eref
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_stepVal, sum_stepVal, hdiv, divg_E, sum_corr]
      ring
    have e : ∀ d : Fin 4, (stepVal E y d - Eref T lam ζ y k d) * (wOf u v y d : ℝ)
        = (stepVal E y d - Eref T lam ζ y k d) *
              ((pdir d (topDir (v y)) - stepVal E y d / 2) - (pdir d (R.Ta k ℓ y) - Eref T lam ζ y k d / 2))
          - (stepVal E y d - Eref T lam ζ y k d) *
              ((pdir d (topDir (u y)) - stepVal E y d / 2) - (pdir d (R.Ta k ℓ y) - Eref T lam ζ y k d / 2))
          + (stepVal E y d - Eref T lam ζ y k d) * (((v y : ℝ) - u y) / 4) := by
      intro d
      unfold wOf
      push_cast
      rw [dep_pdir d (u y) (v y)]
      ring
    unfold lossS at hu hv
    rw [neg_eq_zero] at hu hv
    rw [Finset.sum_congr rfl fun d _ => e d, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, htot, hu, hv]
    ring
  have a := key k ℓ h1 h2
  have b := key k' ℓ' h3 h4
  have e : ∀ d : Fin 4, (stepVal (T.E ζ k') y d - stepVal (T.E ζ k) y d) * (wOf u v y d : ℝ)
      = (stepVal E y d - Eref T lam ζ y k d) * (wOf u v y d : ℝ)
        - (stepVal E y d - Eref T lam ζ y k' d) * (wOf u v y d : ℝ) := by
    intro d; unfold Eref; ring
  rw [Finset.sum_congr rfl fun d _ => e d, Finset.sum_sub_distrib, a, b, sub_zero]

end FinalRotors

#print axioms FinalRotors.wPassage_holds
