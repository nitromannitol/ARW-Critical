-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
The two boxes of the proof of Lemma not-both at the scale `R = Lm` (l. 912).
-/
import DirectedSandpile.Defs
import DirectedSandpile.NotBothDefs

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

theorem notBoth_boxes (L m : ℕ) (hL : 0 < L) :
    (unitBox d).lattice ((L * m : ℕ) : ℝ) = cyl d (L * m) ∧
      (smallBox d L hL).lattice ((L * m : ℕ) : ℝ) = cyl d m ∧
      Box.Sub (smallBox d L hL) (unitBox d) := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have e1 : ((L * m : ℕ) : ℝ) ^ 2 * (-1) = ((-((L * m : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) := by
    push_cast; ring
  have e2 : ((L * m : ℕ) : ℝ) * (-1) = ((-((L * m : ℕ) : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  have e3 : ((L * m : ℕ) : ℝ) * 1 = ((((L * m : ℕ) : ℤ)) : ℝ) := by
    push_cast; ring
  have f1 : ((L * m : ℕ) : ℝ) ^ 2 * (-(1 / (L : ℝ) ^ 2)) = ((-(m : ℤ) ^ 2 : ℤ) : ℝ) := by
    push_cast; field_simp
  have f2 : ((L * m : ℕ) : ℝ) * (-(1 / (L : ℝ))) = ((-(m : ℤ) : ℤ) : ℝ) := by
    push_cast; field_simp
  have f3 : ((L * m : ℕ) : ℝ) * (1 / (L : ℝ)) = (((m : ℤ)) : ℝ) := by
    push_cast; field_simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [Box.lattice, unitBox, cyl]
    rw [e1, e2, e3, mul_zero, Int.floor_intCast, Int.floor_intCast, Int.floor_intCast,
      Int.floor_zero]
  · simp only [Box.lattice, smallBox, cyl]
    rw [f1, f2, f3, mul_zero, Int.floor_intCast, Int.floor_intCast, Int.floor_intCast,
      Int.floor_zero]
  · have h2 : 1 / (L : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hL1
    have h1 : 1 / (L : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hL1
    refine ⟨?_, le_refl _, fun _ => ⟨?_, ?_⟩⟩ <;> simp only [unitBox, smallBox] <;> linarith

end DirectedSandpile
