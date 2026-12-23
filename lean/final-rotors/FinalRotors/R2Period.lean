/-
Symmetry in final rotors: good periods depend on `λ` only modulo the Gaussian integers (`r2_period`).
With `λ + g` for `λ` the periods stay, the numerators become `m + g q̄`, and `μ` does not change.
-/
import FinalRotors.R12

namespace FinalRotors

namespace R2Period

open AlignedRotor Complex

/-- The pair of `m + g q̄`. -/
def num (g q m : Z2) : Z2 := ![m 0 + (g 0 * q 0 + g 1 * q 1), m 1 + (g 1 * q 0 - g 0 * q 1)]

theorem toC_num (g q m : Z2) : toC (num g q m) = toC m + toC g * (starRingEnd ℂ) (toC q) := by
  apply Complex.ext <;> simp [num, toC] <;> ring

theorem gi_num (g q m : Z2) : gi (num g q m) = gi m + gi g * star (gi q) := by
  apply Zsqrtd.ext <;> simp [gi, num] <;> ring

theorem mu_num (lam : ℂ) (g q m : Z2) : mu (lam + toC g) q (num g q m) = mu lam q m := by
  unfold mu
  rw [toC_num]
  ring

theorem approx_add {one : Bool} {σ c0 : ℝ} {lam : ℂ} {q m : Z2} (h : Approx one σ c0 lam q m) (g : Z2) :
    Approx one σ c0 (lam + toC g) q (num g q m) := by
  obtain ⟨h5, hcop, h1, h2, hoff, v, ⟨t, ht⟩, hd⟩ := h
  refine ⟨h5, ?_, ?_, ?_, ?_, v, ⟨t + gi g * star (gi v), ?_⟩, hd⟩
  · rw [gi_num]
    exact hcop.add_mul_right_left (gi g)
  · unfold epsOf
    rw [mu_num]
    exact h1
  · unfold epsOf
    rw [mu_num]
    exact h2
  · unfold OffDiag epsOf at *
    rw [mu_num]
    exact hoff
  · rw [gi_num]
    linear_combination ht

theorem shift_add {C S : ℝ} {lam : ℂ} (h : Shift C S lam) (g : Z2) : Shift C S (lam + toC g) := by
  obtain ⟨y, g', h1, h2, h3, h4⟩ := h
  have e : toC (num g y g') - (lam + toC g) * (starRingEnd ℂ) (toC y)
      = toC g' - lam * (starRingEnd ℂ) (toC y) := by
    rw [toC_num]
    ring
  refine ⟨y, num g y g', h1, h2, ?_, ?_⟩
  · rw [e]
    exact h3
  · rw [e]
    exact h4

end R2Period

theorem r2_period_holds : r2_period := by
  rintro σ K0 c0 Cs r lam g ⟨q₁, m₁, q₂, m₂, h₁, h₂, ha, hb, hc, hs⟩
  exact ⟨q₁, R2Period.num g q₁ m₁, q₂, R2Period.num g q₂ m₂, R2Period.approx_add h₁ g,
    R2Period.approx_add h₂ g, ha, hb, hc, R2Period.shift_add hs g⟩

end FinalRotors

#print axioms FinalRotors.r2_period_holds
