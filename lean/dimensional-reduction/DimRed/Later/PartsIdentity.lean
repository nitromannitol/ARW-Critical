module

public import DimRed.Later.Pieces

@[expose] public section

/-! Summation by parts for the five-point Laplacian on a square. -/

namespace DimRed.Later

open Finset

lemma green_line (f g : ℤ → ℝ) (B : ℕ) :
    ∑ s ∈ Icc (1 : ℤ) B, (g s * (f (s + 1) + f (s - 1)) - f s * (g (s + 1) + g (s - 1)))
      = g B * f (B + 1) - f B * g (B + 1) + f 0 * g 1 - g 0 * f 1 := by
  induction B with
  | zero => simp
  | succ B ih =>
    have h : Icc (1 : ℤ) ((B : ℤ) + 1) = insert ((B : ℤ) + 1) (Icc (1 : ℤ) B) := by
      ext x
      simp only [mem_insert, mem_Icc]
      omega
    push_cast
    rw [h, sum_insert (by simp), ih, show (B : ℤ) + 1 - 1 = B by ring]
    ring

theorem partsIdentity_holds : PartsIdentity := by
  intro B K e hK0 h0K hfar he0
  have hsplit : ∀ s z : ℤ, K s z * lap2 e s z = e s z * lap2 K s z
      + (K s z * (e (s + 1) z + e (s - 1) z) - e s z * (K (s + 1) z + K (s - 1) z))
      + (K s z * (e s (z + 1) + e s (z - 1)) - e s z * (K s (z + 1) + K s (z - 1))) := by
    intro s z
    simp only [lap2]
    ring
  simp only [hsplit, sum_add_distrib]
  have hfirst : ∑ s ∈ Icc (1 : ℤ) B, ∑ z ∈ Icc (1 : ℤ) B,
      (K s z * (e (s + 1) z + e (s - 1) z) - e s z * (K (s + 1) z + K (s - 1) z)) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun z _ => ?_
    rw [green_line (fun s => e s z) (fun s => K s z) B]
    simp only [hfar B z (Or.inl le_rfl), hfar (B + 1) z (Or.inl (by omega)), he0 z, h0K z]
    ring
  have hsecond : ∑ s ∈ Icc (1 : ℤ) B, ∑ z ∈ Icc (1 : ℤ) B,
      (K s z * (e s (z + 1) + e s (z - 1)) - e s z * (K s (z + 1) + K s (z - 1)))
      = ∑ s ∈ Icc (1 : ℤ) B, e s 0 * K s 1 := by
    refine sum_congr rfl fun s _ => ?_
    rw [green_line (fun z => e s z) (fun z => K s z) B]
    simp only [hfar s B (Or.inr le_rfl), hfar s (B + 1) (Or.inr (by omega)), hK0 s]
    ring
  rw [hfirst, hsecond, add_zero]

end DimRed.Later
