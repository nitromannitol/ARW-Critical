/-
The payoff `Rpay` of a path killed at a barrier, and the facts about the charge
which follow from C02.
-/
import D4.Proofs.Shared.PathLaw
import D4.Pieces.Heat

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem pathPay_charge_off (Q : Finset Z4) (H : Z4 → ℝ) {x : Z4} (hx : x ∉ Q) :
    charge Q H x = 0 := by
  unfold charge
  split_ifs with h
  · exact h.choose_spec.1 x hx
  · rfl

theorem pathPay_charge_bounds (h3 : C02_bounds) (Q : Finset Z4) (H : Z4 → ℝ) (x : Z4) :
    0 ≤ charge Q H x ∧ charge Q H x ≤ max (H x) 0 := by
  by_cases hx : x ∈ Q
  · exact (h3 Q).1 H x hx
  · rw [pathPay_charge_off Q H hx]
    exact ⟨le_rfl, le_max_right _ _⟩

theorem pathPay_charge_norm (h3 : C02_bounds) (Q : Finset Z4) (H : Z4 → ℝ) (x : Z4) :
    ‖charge Q H x‖ ≤ max (H x) 0 := by
  rw [Real.norm_of_nonneg (pathPay_charge_bounds h3 Q H x).1]
  exact (pathPay_charge_bounds h3 Q H x).2

theorem pathPay_charge_measurable (h3 : C02_bounds) (Q : Finset Z4) (x : Z4) {Ω : Type*}
    [MeasurableSpace Ω] {F : Ω → Z4 → ℝ} (hF : Measurable F) :
    Measurable fun ω => charge Q (F ω) x :=
  (measurable_pi_apply x).comp ((h3 Q).2.2.comp hF)

theorem pathPay_charge_tendsto (h3 : C02_bounds) {ι : Type*} {l : Filter ι} (Q : Finset Z4)
    (F : ι → Z4 → ℝ) (G : Z4 → ℝ) (h : ∀ y ∈ Q, Tendsto (fun i => F i y) l (𝓝 (G y)))
    {x : Z4} (hx : x ∈ Q) :
    Tendsto (fun i => charge Q (F i) x) l (𝓝 (charge Q G x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun i => Real.sqrt (4 * ∑ y ∈ Q, (F i y - G y) ^ 2)) (fun i => ?_) ?_
  · rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt (le_trans ?_ ((h3 Q).2.1 (F i) G))
    exact Finset.single_le_sum (f := fun y => (charge Q (F i) y - charge Q G y) ^ 2)
      (fun _ _ => sq_nonneg _) hx
  · have h1 : Tendsto (fun i => 4 * ∑ y ∈ Q, (F i y - G y) ^ 2) l (𝓝 0) := by
      have : Tendsto (fun i => ∑ y ∈ Q, (F i y - G y) ^ 2) l (𝓝 (∑ y ∈ Q, (0 : ℝ))) :=
        tendsto_finsetSum Q fun y hy => by
          simpa using ((h y hy).sub_const (G y)).pow 2
      rw [Finset.sum_const_zero] at this
      simpa using this.const_mul 4
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    rwa [Real.sqrt_zero] at this

section

variable {Ω : Type} {Ψ : ℝ → Z4 → Ω → ℝ}

theorem pathPay_Rpay_bounds (a L u z : ℝ) (ω : Ω) (y : Z4) :
    0 ≤ Rpay a L u z Ψ ω y ∧ Rpay a L u z Ψ ω y ≤ max (u + Ψ L y ω - a * L) 0 := by
  unfold Rpay
  split_ifs
  · exact ⟨le_max_right _ _, le_rfl⟩
  · exact ⟨le_rfl, le_max_right _ _⟩

theorem pathPay_Rpay_measurable [MeasurableSpace Ω] (hm : ∀ s x, Measurable (Ψ s x))
    (hc : ∀ x ω, Continuous fun s => Ψ s x ω) {L : ℝ} (hL : 0 ≤ L) (a u z : ℝ) :
    Measurable fun ω => Rpay a L u z Ψ ω := by
  refine Measurable.of_eval fun y => ?_
  unfold Rpay
  refine Measurable.ite ?_ (((measurable_const.add (hm L y)).sub_const _).max
    measurable_const) measurable_const
  have : {ω | ∀ s ∈ Set.Icc 0 L, u + Ψ s y ω - a * s ≤ z} =
      ⋂ n, {ω | u + Ψ (pathLaw_time L n) y ω - a * pathLaw_time L n ≤ z} := by
    ext ω
    have hcont : Continuous fun s => u + Ψ s y ω - a * s :=
      (continuous_const.add (hc y ω)).sub (continuous_const.mul continuous_id)
    rw [Set.mem_iInter]
    exact (pathLaw_forall_iff hL hcont z).symm
  rw [this]
  exact MeasurableSet.iInter fun n =>
    measurableSet_le ((measurable_const.add (hm _ y)).sub_const _) measurable_const

end

end D4
