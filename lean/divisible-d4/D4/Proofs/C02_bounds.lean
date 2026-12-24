/-
The two bounds for the charge (eq:qbounds) and its measurability in the demand.
-/
import D4.Pieces.Heat
import D4.Proofs.Shared.Green4

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem C02_bounds_holds (h1 : C01_charge) : C02_bounds := by
  intro Q
  have spec : ∀ H, IsCharge Q H (charge Q H) := fun H => (h1 Q H).2.1
  have range : ∀ H : Z4 → ℝ, ∀ x ∈ Q, 0 ≤ charge Q H x ∧ charge Q H x ≤ max (H x) 0 := by
    intro H x hx
    obtain ⟨h0, _, hc⟩ := (spec H).2 x hx
    refine ⟨h0, ?_⟩
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      exact le_max_right _ _
    have hg : greenOn Q (charge Q H) x = H x := by
      rcases mul_eq_zero.1 hc with h' | h'
      · exact absurd h' h.ne'
      · exact sub_eq_zero.1 h'
    have hdiag : greenM x x * charge Q H x ≤ greenOn Q (charge Q H) x :=
      Finset.single_le_sum (f := fun y => greenM x y * charge Q H y)
        (fun y hy => mul_nonneg (shared_green4_nonneg x y) ((spec H).2 y hy).1) hx
    refine le_trans ?_ (le_max_left _ _)
    rw [← hg]
    exact le_trans (le_mul_of_one_le_left h0 (shared_green4_diag x)) hdiag
  have lip : ∀ H H' : Z4 → ℝ, ∑ x ∈ Q, (charge Q H x - charge Q H' x) ^ 2 ≤
      4 * ∑ x ∈ Q, (H x - H' x) ^ 2 := by
    intro H H'
    set q := charge Q H with hq
    set q' := charge Q H' with hq'
    have hd : (∑ x ∈ Q, (q x - q' x) ^ 2) / 2 ≤
        ∑ x ∈ Q, (q x - q' x) * greenOn Q (fun x => q x - q' x) x := (h1 Q H).1 _
    have hg : ∀ x, greenOn Q (fun x => q x - q' x) x = greenOn Q q x - greenOn Q q' x := by
      intro x
      simp only [greenOn, mul_sub, Finset.sum_sub_distrib]
    have hle : ∑ x ∈ Q, (q x - q' x) * greenOn Q (fun x => q x - q' x) x ≤
        ∑ x ∈ Q, ((q x - q' x) ^ 2 / 4 + (H x - H' x) ^ 2) := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨h0, hH, hc⟩ := (spec H).2 x hx
      obtain ⟨h0', hH', hc'⟩ := (spec H').2 x hx
      rw [← hq] at h0 hH hc
      rw [← hq'] at h0' hH' hc'
      rw [hg]
      nlinarith [mul_nonneg h0 (sub_nonneg.2 hH'), mul_nonneg h0' (sub_nonneg.2 hH),
        sq_nonneg ((q x - q' x) / 2 - (H x - H' x))]
    rw [Finset.sum_add_distrib, ← Finset.sum_div] at hle
    linarith
  refine ⟨range, lip, Continuous.measurable (continuous_pi fun x => ?_)⟩
  by_cases hx : x ∈ Q
  swap
  · have : (fun H => charge Q H x) = fun _ => 0 := funext fun H => (spec H).1 x hx
    rw [this]
    exact continuous_const
  refine continuous_iff_continuousAt.2 fun H0 => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hb : ∀ H : Z4 → ℝ, ‖charge Q H x - charge Q H0 x‖ ≤
      Real.sqrt (4 * ∑ y ∈ Q, (H y - H0 y) ^ 2) := by
    intro H
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt (le_trans ?_ (lip H H0))
    exact Finset.single_le_sum (f := fun y => (charge Q H y - charge Q H0 y) ^ 2)
      (fun y _ => sq_nonneg _) hx
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  have hc : Continuous fun H : Z4 → ℝ => Real.sqrt (4 * ∑ y ∈ Q, (H y - H0 y) ^ 2) :=
    (continuous_const.mul (continuous_finsetSum _ fun y _ =>
      ((continuous_apply y).sub continuous_const).pow 2)).sqrt
  have h := hc.tendsto H0
  have e : Real.sqrt (4 * ∑ y ∈ Q, (H0 y - H0 y) ^ 2) = 0 := by simp
  rwa [e] at h

end D4
