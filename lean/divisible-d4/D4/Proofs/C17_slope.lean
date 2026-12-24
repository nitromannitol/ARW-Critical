-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
C17: the passage from the slope `a` to the slope `2` (l.1061-1064).  The maxima of
the paths with drift have no atom, so the payoff converges almost surely.
-/
import D4.Pieces.Charge
import D4.Proofs.Shared.Payoff

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The payoff at one site converges when the maximum does not touch the barrier. -/
private theorem C17_slope_site {Ω : Type} {Ψ : ℝ → Z4 → Ω → ℝ} {L z r : ℝ} (hL : 0 < L)
    (ω : Ω) (y : Z4) (hc : Continuous fun s => Ψ s y ω)
    (hω : (∀ s ∈ Set.Icc 0 L, Ψ s y ω - 2 * s ≤ r) →
      ∀ s ∈ Set.Icc 0 L, Ψ s y ω - 2 * s < r) :
    Tendsto (fun a => Rpay a L (z - r) z Ψ ω y) (𝓝 2)
      (𝓝 (Rpay 2 L (z - r) z Ψ ω y)) := by
  have hv : Tendsto (fun a => max (z - r + Ψ L y ω - a * L) 0) (𝓝 2)
      (𝓝 (max (z - r + Ψ L y ω - 2 * L) 0)) :=
    Continuous.tendsto (by fun_prop) 2
  by_cases hA : ∀ s ∈ Set.Icc 0 L, Ψ s y ω - 2 * s ≤ r
  · have hlt := hω hA
    obtain ⟨s0, hs0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hL.le)
      (f := fun s => Ψ s y ω - 2 * s)
      ((hc.sub (continuous_const.mul continuous_id)).continuousOn)
    have δpos : 0 < r - (Ψ s0 y ω - 2 * s0) := sub_pos.2 (hlt s0 hs0)
    have hev : ∀ᶠ a in 𝓝 (2 : ℝ), |a - 2| * L < r - (Ψ s0 y ω - 2 * s0) := by
      have : Tendsto (fun a : ℝ => |a - 2| * L) (𝓝 2) (𝓝 0) := by
        have h := Continuous.tendsto (f := fun a : ℝ => |a - 2| * L) (by fun_prop) 2
        simpa using h
      exact this.eventually (gt_mem_nhds δpos)
    have hev' : ∀ᶠ a in 𝓝 (2 : ℝ), ∀ s ∈ Set.Icc 0 L, z - r + Ψ s y ω - a * s ≤ z := by
      filter_upwards [hev] with a ha s hs
      have h1 : Ψ s y ω - 2 * s ≤ Ψ s0 y ω - 2 * s0 := hmax hs
      have h2 : (2 - a) * s ≤ |a - 2| * L :=
        calc (2 - a) * s ≤ |a - 2| * s := by
              refine mul_le_mul_of_nonneg_right ?_ hs.1
              rw [abs_sub_comm]
              exact le_abs_self _
          _ ≤ |a - 2| * L := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)
      linarith
    have h2 : ∀ s ∈ Set.Icc 0 L, z - r + Ψ s y ω - 2 * s ≤ z := fun s hs => by
      linarith [hA s hs]
    have e2 : Rpay 2 L (z - r) z Ψ ω y = max (z - r + Ψ L y ω - 2 * L) 0 := by
      unfold Rpay
      rw [ite_eq_left h2]
    rw [e2]
    refine hv.congr' ?_
    filter_upwards [hev'] with a ha
    unfold Rpay
    rw [ite_eq_left ha]
  · push Not at hA
    obtain ⟨s, hs, hlt⟩ := hA
    have hev : ∀ᶠ a in 𝓝 (2 : ℝ), r < Ψ s y ω - a * s :=
      (Continuous.tendsto (f := fun a => Ψ s y ω - a * s) (by fun_prop) 2).eventually
        (lt_mem_nhds hlt)
    have e2 : Rpay 2 L (z - r) z Ψ ω y = 0 := by
      unfold Rpay
      rw [ite_eq_right fun h => by linarith [h s hs]]
    rw [e2]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with a ha
    unfold Rpay
    rw [ite_eq_right fun h => by linarith [h s hs]]

theorem C17_slope_holds (h1 : P03_killed) (h2 : S08_variance) (h3 : C02_bounds) :
    C17_slope := by
  intro χ hχ L hL z r hr Ω _ P _ Ψ Fl H Q x hx
  obtain ⟨-, -, hV0, -, -, htau, -⟩ := h2 χ hχ
  obtain ⟨hτ0, hVτ⟩ := htau L hL.le
  have hτ : 0 < tau χ L := by
    refine lt_of_le_of_ne hτ0 fun h => ?_
    rw [← h, hV0] at hVτ
    linarith
  have hgood : ∀ᵐ ω ∂P, ∀ y ∈ Q, (∀ s ∈ Set.Icc 0 L, Ψ s y ω - 2 * s ≤ r) →
      ∀ s ∈ Set.Icc 0 L, Ψ s y ω - 2 * s < r := by
    rw [Filter.eventually_all_finset]
    intro y _
    have h0 := pathLaw_zero h2 hχ hτ H y (by rw [hVτ]; exact hL.le)
    have hna := pathLaw_noAtom h1 h2 hχ hτ H y le_rfl hL (by rw [zero_add, hVτ]) 2 r hr
    filter_upwards [h0, hna] with ω h0 hna
    simp only [Pi.zero_apply] at h0
    simp only [zero_add] at hna
    rw [h0] at hna
    simpa only [sub_zero] using hna
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun a => charge Q (Rpay a L (z - r) z Ψ ω) x) (𝓝 2)
      (𝓝 (charge Q (Rpay 2 L (z - r) z Ψ ω) x)) := by
    filter_upwards [hgood] with ω hω
    exact pathPay_charge_tendsto h3 Q _ _
      (fun y hy => C17_slope_site hL ω y (H.continuous y ω) (hω y hy)) hx
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω => |z - r| + |Ψ L x ω|) ?_ ?_ ?_ hlim
  · exact Eventually.of_forall fun a => (pathPay_charge_measurable h3 Q x
      (pathPay_Rpay_measurable H.measurable_h H.continuous hL.le a (z - r)
        z)).aestronglyMeasurable
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 2 by norm_num)] with a ha
    refine Eventually.of_forall fun ω => ?_
    have hb : 0 ≤ |z - r| + |Ψ L x ω| := by positivity
    refine (pathPay_charge_norm h3 Q _ x).trans (max_le ?_ hb)
    refine (pathPay_Rpay_bounds a L (z - r) z ω x).2.trans (max_le ?_ hb)
    have := mul_nonneg ha.le hL.le
    linarith [le_abs_self (z - r), le_abs_self (Ψ L x ω)]
  · exact (integrable_const _).add ((pathLaw_memLp H L x).integrable one_le_two).abs

end D4
