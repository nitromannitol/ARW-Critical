/-
The number to which the density of the wired law concentrates is the fixation threshold: the mean
density is within δ + (1 + |ρ|) P(deviation larger than δ) of ρ, and the mean density on cubes tends
to the threshold.
-/
import Thermodynamic.Root
import ArwDensity.DensityConjectureFinal

open MeasureTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwThermodynamic

private lemma dens_close (d : ℕ) {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) (n : ℕ) (hn : 1 ≤ n)
    (ρ δ : ℝ) (hδ : 0 ≤ δ) :
    |meanDens d lam (cube d n) - ρ| ≤ δ + (1 + |ρ|) * cubeFluct d lam n ρ δ := by
  have fam := family_wired (d := d) (lam := lam) hd hlam
  have hcard : (cube d n).card = n ^ d := by
    simp [cube, Fintype.card_piFinset, Int.card_Ico]
  have hnd : (0 : ℝ) < (n : ℝ) ^ d := pow_pos (by exact_mod_cast hn) d
  set w := wired d lam (cube d n) with hw
  have hw0 : ∀ x, 0 ≤ w x := fam.nonneg _
  have hw1 : ∑ x, w x = 1 := fam.sum_one _
  have hocc : ∀ x : cube d n → Bool, (occ x : ℝ) / (n : ℝ) ^ d ≤ 1 := by
    intro x
    rw [div_le_one hnd]
    have : occ x ≤ n ^ d := by
      rw [← hcard, ← Fintype.card_coe]
      exact Finset.card_le_univ _
    exact_mod_cast this
  have e : meanDens d lam (cube d n) - ρ = ∑ x, w x * ((occ x : ℝ) / (n : ℝ) ^ d - ρ) := by
    simp only [meanDens, meanCount, ← hw, hcard, Nat.cast_pow, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hw1, one_mul, ← mul_div_assoc, ← Finset.sum_div]
  have each : ∀ x, |w x * ((occ x : ℝ) / (n : ℝ) ^ d - ρ)| ≤ δ * w x
      + (1 + |ρ|) * (if δ < |(occ x : ℝ) / (n : ℝ) ^ d - ρ| then w x else 0) := by
    intro x
    rw [abs_mul, abs_of_nonneg (hw0 x)]
    have hb : |(occ x : ℝ) / (n : ℝ) ^ d - ρ| ≤ 1 + |ρ| := by
      refine le_trans (abs_sub _ _) (add_le_add ?_ le_rfl)
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hnd.le)]
      exact hocc x
    split_ifs with h
    · have := mul_le_mul_of_nonneg_left hb (hw0 x)
      have := mul_nonneg hδ (hw0 x)
      linarith
    · have := mul_le_mul_of_nonneg_left (not_lt.1 h) (hw0 x)
      linarith
  rw [e]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun x _ => each x)
    (le_of_eq ?_))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, mul_one, cubeFluct,
    Finset.sum_filter]

theorem RhoIdent_holds : RhoIdent := by
  intro d lam hd hlam ρ h
  refine tendsto_nhds_unique ?_ (density_conjecture_holds d lam hd hlam).2.2.1
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hK : 0 < 1 + |ρ| := by positivity
  have hsmall : ∀ᶠ n in atTop, cubeFluct d lam n ρ (ε / 2) < ε / 2 / (1 + |ρ|) :=
    (h (ε / 2) (half_pos hε)).eventually_lt_const (div_pos (half_pos hε) hK)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hsmall.and (eventually_ge_atTop 1))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  have h3 : (1 + |ρ|) * cubeFluct d lam n ρ (ε / 2) < ε / 2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).1 h1
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (dens_close d hd hlam n h2 ρ (ε / 2) (half_pos hε).le) (by linarith)

end ArwThermodynamic
