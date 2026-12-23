/-
Symmetry in final rotors, `j4_costNat` and the payment inequality: an edge loss is a
nonnegative integer, and a change of the gradient on an edge is paid by the two losses.
-/
import FinalRotors.J4
import FinalRotors.J1e

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

theorem j4_costNat_holds : j4_costNat := by
  intro q m T A h k ℓ e hc hh
  have h0 : etaRef T k ℓ e.2 e.1 = 1 / 2 ∨ etaRef T k ℓ e.2 e.1 = -(1 / 2) :=
    T.half k ℓ hc e.2 e.1
  obtain ⟨d0, -, hd, -⟩ := j1_edge_holds (A k e.2 e.1) 0 (h e.2 e.1) _ _ (Or.inl rfl) hh h0 h0
    (by simp)
  exact ⟨d0, hd.symm⟩

theorem j4_pay_holds : j4_pay := by
  intro q m T A h ζ k ℓ hc j e hh hne
  have h0 : etaRef T k ℓ e.2 e.1 = 1 / 2 ∨ etaRef T k ℓ e.2 e.1 = -(1 / 2) :=
    T.half k ℓ hc e.2 e.1
  have h1 : etaRef T k (flipL k ℓ j) e.2 e.1 = 1 / 2 ∨ etaRef T k (flipL k ℓ j) e.2 e.1 = -(1 / 2) :=
    T.half k (flipL k ℓ j) (compatible_flipL hc j) e.2 e.1
  have hd : dAl T ζ k ℓ j e.2 e.1 = etaRef T k (flipL k ℓ j) e.2 e.1 - etaRef T k ℓ e.2 e.1 := by
    have hw : (toC (flipL k ℓ j) + hhalf - ζ) / (starRingEnd ℂ) (toC q)
        = (toC ℓ + hhalf - ζ) / (starRingEnd ℂ) (toC q)
          + ((toC (flipL k ℓ j) + hhalf - toC k) / (starRingEnd ℂ) (toC q)
            - (toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)) := by ring
    simp only [dAl, TorusFields.al, etaRef, constField]
    rw [hw]
    split_ifs <;> simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im] <;> ring
  have hne' : etaRef T k (flipL k ℓ j) e.2 e.1 ≠ etaRef T k ℓ e.2 e.1 := fun h' =>
    hne (by rw [hd, h', sub_self])
  have hsq : |(A k e.2 e.1 : ℝ)| ≤ (A k e.2 e.1 : ℝ) ^ 2 := by
    have : |A k e.2 e.1| ≤ (A k e.2 e.1) ^ 2 := by
      rcases eq_or_ne (A k e.2 e.1) 0 with ha | ha
      · simp [ha]
      · have h1' : 1 ≤ |A k e.2 e.1| := Int.one_le_abs ha
        nlinarith [sq_abs (A k e.2 e.1)]
    exact_mod_cast this
  have hp := le_abs_self (A k e.2 e.1 : ℝ)
  have hm := neg_abs_le (A k e.2 e.1 : ℝ)
  unfold j4cost
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h1.trans h0.symm) hne'
  · rcases hh with hh | hh <;> rw [hh, h0, h1] <;> nlinarith
  · rcases hh with hh | hh <;> rw [hh, h0, h1] <;> nlinarith
  · exact absurd (h1.trans h0.symm) hne'

end FinalRotors

#print axioms FinalRotors.j4_costNat_holds
#print axioms FinalRotors.j4_pay_holds
