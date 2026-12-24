-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The total charge of a finite set, as a function of the scenery: it is measurable and
integrable for the barrier payoff of a lattice input, by the `ℓ¹` bound of eq:total
(l.920-938), which is taken as a hypothesis.
-/
import D4.Pieces.Heat
import D4.Proofs.Shared.LatticeLaw

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

/-- `C_Q(H ω)` is measurable in `ω` when every `H ω x` is. -/
theorem ChargeTotal_measurable (h3 : C03_total) (Q : Finset Z4) {H : Ω → Z4 → ℝ}
    (hH : ∀ x, Measurable fun ω => H ω x) : Measurable fun ω => total Q (H ω) := by
  classical
  obtain ⟨-, -, -, hlip⟩ := h3 Q
  obtain ⟨ext, hext⟩ : ∃ ext : (Q → ℝ) → Z4 → ℝ,
      ∀ (v : Q → ℝ) (x : Z4) (hx : x ∈ Q), ext v x = v ⟨x, hx⟩ :=
    ⟨fun v => Function.extend Subtype.val v 0, fun v x hx =>
      Subtype.val_injective.extend_apply v 0 ⟨x, hx⟩⟩
  have hcont : Continuous fun v : Q → ℝ => total Q (ext v) := by
    refine (LipschitzWith.of_dist_le_mul (K := (Q.card : ℝ≥0)) fun v w => ?_).continuous
    rw [Real.dist_eq]
    refine (hlip (ext v) (ext w)).trans ?_
    calc ∑ x ∈ Q, |ext v x - ext w x| ≤ ∑ _x ∈ Q, dist v w := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [hext v x hx, hext w x hx, ← Real.dist_eq]
          exact dist_le_pi_dist v w ⟨x, hx⟩
      _ = ((Q.card : ℝ≥0) : ℝ) * dist v w := by
          rw [Finset.sum_const, nsmul_eq_mul, NNReal.coe_natCast]
  have heq : (fun ω => total Q (H ω)) = fun ω => total Q (ext fun i : Q => H ω i) := by
    funext ω
    have h0 : ∑ x ∈ Q, |H ω x - ext (fun i : Q => H ω i) x| = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [hext _ x hx, sub_self, abs_zero]
    have h1 := (hlip (H ω) (ext fun i : Q => H ω i)).trans_eq h0
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  rw [heq]
  exact hcont.measurable.comp (measurable_pi_iff.2 fun i : Q => hH i)

/-- The total charge of the barrier payoff is integrable. -/
theorem ChargeTotal_integrable (h3 : C03_total) {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ)
    {N : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}
    (hh : IsLatticeInput χ N P h Fl) (b d : ℝ) (Q : Finset Z4) :
    Integrable (fun ω => total Q (payoff (Vsc χ N) b d h ω)) P := by
  classical
  have hn : 0 ≤ Vsc χ N := LatticeLaw_Vsc_nonneg hχ N
  have hmeas : Measurable fun ω => total Q (payoff (Vsc χ N) b d h ω) :=
    ChargeTotal_measurable h3 Q fun x =>
      LatticeLaw_measurable_payoff hn hh.measurable_h hh.continuous x measurable_const
  have hint : ∀ x, Integrable (h (Vsc χ N) x) P := fun x =>
    (hh.gaussian.hasGaussianLaw_eval (Sum.inl (Vsc χ N, x))).integrable
  have hbound : Integrable (fun ω => |total Q (fun _ => 0)| +
      ∑ x ∈ Q, (|h (Vsc χ N) x ω| + (|mlat (Vsc χ N)| + |d|))) P :=
    (integrable_const _).add
      (integrable_finsetSum _ fun x _ => (hint x).abs.add (integrable_const _))
  refine hbound.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  have h1 := (h3 Q).2.2.2 (payoff (Vsc χ N) b d h ω) (fun _ => 0)
  have h2 : ∑ x ∈ Q, |payoff (Vsc χ N) b d h ω x - 0| ≤
      ∑ x ∈ Q, (|h (Vsc χ N) x ω| + (|mlat (Vsc χ N)| + |d|)) := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [sub_zero]
    unfold payoff
    have k1 := le_abs_self (h (Vsc χ N) x ω)
    have k2 := neg_abs_le (mlat (Vsc χ N))
    have k3 := le_abs_self d
    have k4 := abs_nonneg (h (Vsc χ N) x ω)
    have k5 := abs_nonneg (mlat (Vsc χ N))
    have k6 := abs_nonneg d
    split
    · rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) (by linarith)
    · rw [abs_zero]
      linarith
  have h4 := abs_sub_abs_le_abs_sub (total Q (payoff (Vsc χ N) b d h ω))
    (total Q (fun _ => 0))
  linarith

end D4
