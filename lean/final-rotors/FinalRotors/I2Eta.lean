/-
Symmetry in final rotors, the initial bound, two facts of algebra: the sites of a square form a rectangle, so
the planar observation gives the field `η` on it; and each condition of a system restricts to a smaller set.
-/
import FinalRotors.I2

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

theorem i2_eta_holds : i2_eta := by
  rintro ⟨_, h⟩ u c L hL hu
  set p : Z2 := ![⌈c.re - L / 2⌉, ⌈c.im - L / 2⌉] with hp
  set q : Z2 := ![⌈c.re + L / 2⌉ - 1, ⌈c.im + L / 2⌉ - 1] with hq
  have le : ∀ a : ℝ, ⌈a - L / 2⌉ ≤ ⌈a + L / 2⌉ - 1 := by
    intro a
    have : ⌈a - L / 2⌉ + 1 ≤ ⌈a + L / 2⌉ := by
      rw [← Int.ceil_add_one]
      exact Int.ceil_le_ceil (by linarith)
    omega
  have pq : p ≤ q := by
    intro i
    fin_cases i
    · exact le c.re
    · exact le c.im
  have co : ∀ (a : ℝ) (n : ℤ),
      a - L / 2 ≤ (n : ℝ) ∧ (n : ℝ) < a + L / 2 ↔ ⌈a - L / 2⌉ ≤ n ∧ n ≤ ⌈a + L / 2⌉ - 1 := by
    intro a n
    rw [Int.ceil_le, Int.le_sub_one_iff, Int.lt_ceil]
  have box : boxAt c L = Set.Icc p q := by
    ext x
    have h0 := co c.re (x 0)
    have h1 := co c.im (x 1)
    simp only [boxAt, Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, hp, hq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · rintro ⟨a, b, c, d⟩
      exact ⟨⟨(h0.1 ⟨a, b⟩).1, (h1.1 ⟨c, d⟩).1⟩, (h0.1 ⟨a, b⟩).2, (h1.1 ⟨c, d⟩).2⟩
    · rintro ⟨⟨a, b⟩, c, d⟩
      exact ⟨(h0.2 ⟨a, c⟩).1, (h0.2 ⟨a, c⟩).2, (h1.2 ⟨b, d⟩).1, (h1.2 ⟨b, d⟩).2⟩
  rw [box] at hu ⊢
  obtain ⟨η, -, hη, -⟩ := h p q u pq hu
  exact ⟨η, hη⟩

theorem i2_mono_holds : i2_mono := by
  intro B B' lam θ X hB h
  have faces : ∀ f, f ∈ facesIn B' → f ∈ facesIn B := fun f hf =>
    ⟨hB hf.1, hB hf.2.1, hB hf.2.2.1, hB hf.2.2.2⟩
  obtain ⟨g, hg⟩ := h.al_grad
  obtain ⟨V, hV⟩ := h.rf_grad
  exact
    { solenoidal := fun x hx hn => h.solenoidal x (hB hx) fun d => hB (hn d)
      frac := fun x hx => h.frac x (hB hx)
      half := fun i x hx hx' => h.half i x (hB hx) (hB hx')
      al_grad := ⟨g, fun i x hx hx' => hg i x (hB hx) (hB hx')⟩
      rf_grad := ⟨V, fun x d hx hx' => hV x d (hB hx) (hB hx')⟩
      ccw := fun ⟨n, l, hl, hpos⟩ => h.ccw ⟨n, l, fun k => hB (hl k), hpos⟩
      cw := fun ⟨n, l, hl, hneg⟩ => h.cw ⟨n, l, fun k => faces _ (hl k), hneg⟩ }

end FinalRotors

#print axioms FinalRotors.i2_eta_holds
#print axioms FinalRotors.i2_mono_holds
