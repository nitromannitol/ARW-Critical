/-
The cone of Levine, Murugan, Peres and Ugurcan is the cone here with the coordinates exchanged.
-/
import ConeSandpile.Root

namespace ConeSandpile

namespace Swap

private lemma lap_swap (u : Site → ℝ) (z : Site) : lap (fun w => u w.swap) z = lap u z.swap := by
  simp only [lap, Prod.swap]
  ring

private lemma super_swap {s u : Site → ℝ} (h : Supersolution s u) :
    Supersolution (fun z => s z.swap) fun z => u z.swap :=
  ⟨fun z => h.1 z.swap, fun z => by
    rw [lap_swap]
    exact h.2 z.swap⟩

private lemma exists_swap (s : Site → ℝ) :
    (∃ u, Supersolution (fun z => s z.swap) u) ↔ ∃ u, Supersolution s u := by
  constructor
  · rintro ⟨u, hu⟩
    have h := super_swap hu
    simp only [Prod.swap_swap] at h
    exact ⟨_, h⟩
  · rintro ⟨u, hu⟩
    exact ⟨_, super_swap hu⟩

private lemma config_eq {b : ℝ} (hb : 0 < b) (m : ℝ) :
    paperConeConfig b m = fun z => coneConfig (1 / b) m z.swap := by
  funext z
  have h : (0 ≤ z.1 ∧ |(z.2 : ℝ)| ≤ b * z.1) ↔ 1 / b * |(z.2 : ℝ)| ≤ z.1 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hb, mul_comm (z.1 : ℝ)]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have h1 : 0 ≤ (z.1 : ℝ) := nonneg_of_mul_nonneg_right (le_trans (abs_nonneg _) h) hb
    exact_mod_cast h1
  simp only [paperConeConfig, coneConfig, Prod.fst_swap, Prod.snd_swap, h]

/-- The two forms of the condition on the slope. -/
private lemma condition {b m : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    (m ≤ 1 ∨ (1 < m ∧ m + Real.sqrt (m ^ 2 - 1) ≤ 1 / b)) ↔ 2 * m * b / (1 + b ^ 2) ≤ 1 := by
  set a := 1 / b with ha
  have ha1 : 1 ≤ a := by
    rw [ha, le_div_iff₀ hb]
    linarith
  have ha0 : 0 < a := by linarith
  have e : 2 * m * b / (1 + b ^ 2) = 2 * m * a / (a ^ 2 + 1) := by
    have : (1 : ℝ) + b ^ 2 ≠ 0 := by positivity
    rw [ha]
    field_simp
  rw [e, div_le_one (by positivity)]
  rcases le_or_gt m 1 with hm | hm
  · refine ⟨fun _ => ?_, fun _ => Or.inl hm⟩
    nlinarith [sq_nonneg (a - 1), mul_le_mul_of_nonneg_right hm ha0.le]
  have hs : Real.sqrt (m ^ 2 - 1) ^ 2 = m ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs0 := Real.sqrt_nonneg (m ^ 2 - 1)
  have hlow : 0 < a - m + Real.sqrt (m ^ 2 - 1) := by
    have h1 : m - 1 < Real.sqrt (m ^ 2 - 1) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      nlinarith
    linarith
  have hfac : a ^ 2 + 1 - 2 * m * a
      = (a - (m + Real.sqrt (m ^ 2 - 1))) * (a - m + Real.sqrt (m ^ 2 - 1)) := by
    linear_combination hs
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact absurd h (not_le.2 hm)
    · have := mul_nonneg (sub_nonneg.2 h) hlow.le
      linarith
  · intro h
    refine Or.inr ⟨hm, sub_nonneg.1 (nonneg_of_mul_nonneg_left (b := a - m
      + Real.sqrt (m ^ 2 - 1)) ?_ hlow)⟩
    linarith

end Swap

open Swap in
theorem swapPiece : SwapPiece := by
  intro hcrit hthm b m hb hb1 hm
  have h : Stabilizes (paperConeConfig b m) ↔ Stabilizes (coneConfig (1 / b) m) := by
    rw [hcrit, hcrit, config_eq hb]
    exact exists_swap _
  rw [h, hthm (1 / b) m (one_div_pos.2 hb) hm]
  exact condition hb hb1

end ConeSandpile
