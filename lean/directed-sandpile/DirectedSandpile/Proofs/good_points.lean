-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma good-points (l. 1223-1232): a choice of `κ`, then the three steps.
-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.contact_pos
import DirectedSandpile.Proofs.good_points_of_contact
import DirectedSandpile.Proofs.good_setup

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace DirectedSandpile

variable {d : ℕ}

theorem good_points (vbar v : ℝ × Rd d → ℝ) (hc1 : ContinuousOn vbar (Dom d))
    (hc2 : ContinuousOn v (Dom d)) (h1 : ∀ z ∈ Dom d, 0 ≤ vbar z) (h2 : ∀ z ∈ Dom d, 0 ≤ v z)
    (h0 : ∀ x : Rd d, x ≠ 0 → vbar (0, x) = 0)
    (hsupp : ∀ T0 : ℝ, 0 < T0 → ∃ r : ℝ, 0 < r ∧
      ∀ z ∈ Dom d, z.1 ≤ T0 → r ≤ ‖z.2‖ → vbar z = 0)
    (horig : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝[Dom d] (0 : ℝ × Rd d), vbar z - v z ≤ ε)
    (hex : ∃ z ∈ Dom d, v z < vbar z) : GoodPoints vbar v := by
  obtain ⟨R⟩ := good_setup vbar v hc1 hc2 h1 h2 h0 hsupp horig hex
  set D : ℝ := |R.T| + 2 * |R.r| + 1 with hD
  have hD0 : 0 < D := by
    have := abs_nonneg R.T
    have := abs_nonneg R.r
    rw [hD]; linarith
  set κ : ℝ := min (R.s / 2) (R.m / (8 * D)) with hκdef
  have hκ : 0 < κ :=
    lt_min (half_pos R.s_pos) (div_pos R.m_pos (by positivity))
  have hsmall : ∀ z ∈ Omg d R.T R.r 0, ∀ z' ∈ Omg d R.T R.r 0,
      κ ^ 2 * sqd z z' ≤ (R.m / 8) ^ 2 := by
    intro z hz z' hz'
    obtain ⟨ha, hb, hc⟩ := hz
    obtain ⟨ha', hb', hc'⟩ := hz'
    rw [sub_zero] at hb hb' hc hc'
    have ht : |z.1 - z'.1| ≤ |R.T| := by
      have := le_abs_self R.T
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hx : ‖z.2 - z'.2‖ ≤ 2 * |R.r| := by
      have := norm_sub_le z.2 z'.2
      have := le_abs_self R.r
      linarith
    have hsq : sqd z z' ≤ D ^ 2 := by
      have e1 : (z.1 - z'.1) ^ 2 ≤ |R.T| ^ 2 := by
        rw [← sq_abs (z.1 - z'.1)]
        exact pow_le_pow_left₀ (abs_nonneg _) ht 2
      have e2 : ‖z.2 - z'.2‖ ^ 2 ≤ (2 * |R.r|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      have := abs_nonneg R.T
      have := abs_nonneg R.r
      unfold sqd
      rw [hD]
      nlinarith
    have hs0 : 0 ≤ sqd z z' := by unfold sqd; positivity
    have hκD : κ ≤ R.m / (8 * D) := min_le_right _ _
    calc κ ^ 2 * sqd z z' ≤ (R.m / (8 * D)) ^ 2 * D ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ hκ.le hκD 2) hsq hs0 (sq_nonneg _)
      _ = (R.m / 8) ^ 2 := by field_simp
  exact good_points_of_contact vbar v R hc1 hc2 h2 κ hκ (min_le_left _ _) hsmall
    (contact_pos vbar v R hc1 hc2 κ hκ hsmall)

end DirectedSandpile
