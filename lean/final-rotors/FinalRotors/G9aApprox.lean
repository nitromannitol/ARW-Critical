import FinalRotors.G9aShift

/-!
# Approximations with a small denominator, with common factors cancelled
-/

namespace FinalRotors

open AlignedRotor Complex G9aShift

/-- Common factors are cancelled. -/
theorem cancel_common (lam : ℂ) (B E : ℝ) (Q M : GaussianInt) (hQ : Q ≠ 0)
    (hB : ‖GaussianInt.toComplex Q‖ ≤ B)
    (happ : ‖lam * GaussianInt.toComplex Q - GaussianInt.toComplex M‖ ≤ E) :
    ∃ Q' M' : GaussianInt, Q' ≠ 0 ∧ ‖GaussianInt.toComplex Q'‖ ≤ B ∧
      ‖lam * GaussianInt.toComplex Q' - GaussianInt.toComplex M'‖ ≤ E ∧ IsCoprime M' Q' := by
  have hg0 : EuclideanDomain.gcd M Q ≠ 0 := fun h => hQ (EuclideanDomain.gcd_eq_zero_iff.1 h).2
  have hbez := EuclideanDomain.gcd_eq_gcd_ab M Q
  have hM : EuclideanDomain.gcd M Q * (M / EuclideanDomain.gcd M Q) = M :=
    EuclideanDomain.mul_div_cancel' hg0 (EuclideanDomain.gcd_dvd_left _ _)
  have hQm : EuclideanDomain.gcd M Q * (Q / EuclideanDomain.gcd M Q) = Q :=
    EuclideanDomain.mul_div_cancel' hg0 (EuclideanDomain.gcd_dvd_right _ _)
  generalize EuclideanDomain.gcdA M Q = x at hbez
  generalize EuclideanDomain.gcdB M Q = y at hbez
  generalize EuclideanDomain.gcd M Q = g at hg0 hbez hM hQm
  generalize M / g = M' at hM
  generalize Q / g = Q' at hQm
  have hcop : IsCoprime M' Q' := by
    refine ⟨x, y, mul_left_cancel₀ hg0 ?_⟩
    rw [mul_one]
    conv_rhs => rw [hbez, ← hM, ← hQm]
    ring
  have hg1 := one_le_norm hg0
  refine ⟨Q', M', fun h => hQ (by rw [← hQm, h, mul_zero]), ?_, ?_, hcop⟩
  · refine le_trans ?_ hB
    rw [← hQm, map_mul, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hg1
  · refine le_trans ?_ happ
    rw [← hQm, ← hM, map_mul, map_mul, show lam * (GaussianInt.toComplex g * GaussianInt.toComplex Q')
        - GaussianInt.toComplex g * GaussianInt.toComplex M'
        = GaussianInt.toComplex g * (lam * GaussianInt.toComplex Q' - GaussianInt.toComplex M') by
      ring, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hg1

theorem pigeonholeApprox_holds : pigeonholeApprox := by
  intro lam K hK
  obtain ⟨q, m, hq, hqK, happ⟩ := pigeonhole lam K hK
  have hbar : GaussianInt.toComplex (star q) = (starRingEnd ℂ) (GaussianInt.toComplex q) :=
    GaussianInt.toComplex_star q
  obtain ⟨Q', M', hQ'0, hB, happ', hcop⟩ := cancel_common lam (2 * K) (2 / K) (star q) m
    (star_ne_zero.2 hq) (by rwa [hbar, Complex.norm_conj]) (by rwa [hbar])
  have hq' : gi (ofG (star Q')) = star Q' := gi_ofG _
  have hconj : (starRingEnd ℂ) (toC (ofG (star Q'))) = GaussianInt.toComplex Q' := by
    rw [toC_eq, hq', GaussianInt.toComplex_star, Complex.conj_conj]
  have hnorm : ‖toC (ofG (star Q'))‖ = ‖GaussianInt.toComplex Q'‖ := by
    rw [← hconj, Complex.norm_conj]
  refine ⟨ofG (star Q'), ofG M', ?_, ?_, ?_, ?_⟩
  · rw [hnorm]
    exact lt_of_lt_of_le one_pos (one_le_norm hQ'0)
  · rwa [hnorm]
  · rwa [hconj, toC_eq (ofG M'), gi_ofG]
  · rw [gi_ofG, hq', star_star]
    exact hcop

end FinalRotors

#print axioms FinalRotors.pigeonholeApprox_holds
